"""Compare logical AID interfaces without conflating native and guest pointers."""

from __future__ import annotations

import json

from abi import describe, extension, target_info
from aidllvm import TARGETS
from floatlower import features as fp_features


def unique(fields):
    result = {}
    for key, value in fields:
        if key in result:
            raise ValueError(f'duplicate ABI key {key!r}')
        result[key] = value
    return result


def canonical(obj):
    # JSON null, Booleans and unsigned integer fields must remain distinct.
    return json.dumps(obj, sort_keys=True, allow_nan=False, separators=(',', ':'))


def projected(data):
    if (
        data['format'] != 'aid.module'
        or type(data['version']) is not int
        or data['version'] not in (1, 2, 3, 4, 5, 6, 7, 8)
    ):
        raise ValueError('unsupported AID ABI document')
    physical = data['target']
    target = physical['name']
    supported = data['supported_targets']
    if (
        target not in TARGETS
        or not isinstance(supported, list)
        or target not in supported
        or len(set(supported)) != len(supported)
        or not set(supported) <= set(TARGETS)
    ):
        raise ValueError('incompatible ABI target')
    profile = target_info(target)
    declarations = [*data['procedures'], *data.get('functions', [])]
    blocks = any('record' in p and 'count' in p for d in declarations for p in d['parameters'])
    buffers = any(p.get('kind') == 'buffer' for d in declarations for p in d['parameters'])
    grouped = bool(data.get('workspaces'))
    boolean = any(c.get('type') == 'bool' for c in data.get('constants', [])) or any(
        d['result']['type'] == 'bool' or any(a.get('type') == 'bool' for a in d['arguments'])
        for d in declarations
    )
    if boolean != (data['version'] == 8):
        raise ValueError('invalid ABI version for bool')
    if (not boolean and grouped != (data['version'] == 7)) or (
        not grouped and any(d.get('workspaces') for d in declarations)
    ):
        raise ValueError('invalid ABI version for workspaces')
    if not (grouped or boolean) and (buffers != (data['version'] == 6) or not buffers and blocks != (data['version'] == 5)):
        raise ValueError('invalid ABI version for record blocks')
    if data['version'] == 4 or ((blocks or buffers or grouped or boolean) and any(d.get('fp') for d in declarations)):
        neon = target == 'aarch64' and physical.get('features') == target_info(target, simd='neon')['features']
        features = fp_features(target, simd=neon)
        expected = features.split(',') if features else []
        if physical.get('fp_features') != expected:
            raise ValueError(f'invalid {target} FP profile')
    for key in ('triple', 'calling_convention', 'endian', 'pointer_bits', 'object_format'):
        if canonical(physical[key]) != canonical(profile[key]):
            raise ValueError(f'invalid {target} ABI {key}')

    def argument(arg):
        if arg['type'] == 'pointer':
            return arg
        fp = arg['type'] in ('f32', 'f64') and data['version'] >= 4
        if not fp and arg['type'] not in ('u32', 'u64', 'i32', 'i64', 'bool'):
            raise ValueError(f'invalid scalar type for {target}')
        width = 1 if arg['type'] == 'bool' else int(arg['type'][1:])
        if arg['extension'] != (None if fp else extension(width, target)):
            raise ValueError(f'invalid scalar extension for {target}')
        return {key: value for key, value in arg.items() if key != 'extension'}

    symbols = {}
    if not isinstance(data['procedures'], list):
        raise ValueError('invalid ABI procedure list')
    for proc in data['procedures']:
        name = proc['symbol']
        if not isinstance(name, str) or name in symbols or proc.get('internal'):
            raise ValueError('invalid exported ABI symbol')
        if not isinstance(proc['arguments'], list):
            raise ValueError('invalid ABI arguments')
        fields = {k: proc[k] for k in ('qualified','completion_order','group_atomic','fp','workspaces',
                                      'execution_profile') if k in proc}
        symbols[name] = dict(
            parameters=proc['parameters'],
            effects=proc['effects'],
            arguments=[argument(a) for a in proc['arguments']],
            result=argument(proc['result']),
            **fields,
        )
    return symbols, {k: data.get(k, []) for k in ('wires', 'records', 'domains', 'constants','workspaces')}


def compare(module, reference, *, simd=None):
    """Check declared effects and types. Contracts and generated code have separate proofs."""
    expected, types = projected(describe(module, simd=simd))
    try:
        actual, other = projected(json.loads(reference, object_pairs_hook=unique))
    except (TypeError, KeyError, IndexError, AttributeError) as error:
        raise ValueError('invalid logical interface document') from error
    if actual.keys() != expected.keys():
        raise ValueError('logical ABI mismatch in exported symbols')
    for symbol in expected:
        if canonical(actual[symbol]) != canonical(expected[symbol]):
            raise ValueError(f'logical ABI mismatch in {symbol}')
    for kind in types:
        if canonical(types[kind]) != canonical(other[kind]):
            raise ValueError(f'logical ABI mismatch in {kind}')
