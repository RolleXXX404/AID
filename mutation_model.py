"""Relational query over two independently checked procedures and common inputs.

The observable projection includes ordered memory events, final writable cells,
published fields, return code and endpoint dispositions. A SAT model must replay
in the independent source interpreter. Unsupported cases are inconclusive.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from collections import Counter
from hashlib import sha256
import json
import re

from flow import Branch, Checked, Compute, Finish, Jump, Store, Repeat, Step
from model import _invoke, run
from postcheck import Obligations, any_of, both, choose, word
import solver_bridge
from syntax import Node
import signedmath as sm
import floatmath as fm
import floatproof

MEMORY = {'read', 'store', 'write', 'release', 'cancel', 'retain', 'acquire'}
MAX_EVENTS = 512
MAX_HELPERS = 512
TAGS = tuple(sorted(MEMORY))


class Inconclusive(ValueError):
    pass


class WitnessMismatch(Inconclusive):
    """A concrete input failed to reproduce the pinned violation."""


class DifferentCallArguments(WitnessMismatch):
    """A new input reached the same failed requirement with other actuals."""
    def __init__(self, arguments):
        super().__init__('the invalid arguments did not replay')
        self.arguments=arguments


def default_word(ty):
    if ty.width == 1:
        return False
    d = ty.domain
    if not d or d.address or sm.signed(d) or fm.real(d):
        return 0
    return d.low if d.value_class else d.variants[0][1]


def boolean_word(value):
    if type(value) is bool:
        return value
    if value in ('true', 'false'):
        return value == 'true'
    raise Inconclusive('expected a boolean witness')


def arguments(proc, scalars, streams):
    """Use one FFI-valid representative for cursors not read by the body."""
    if sum(ty.cells for _, ty in proc.params if ty.buffer) > 1_048_576:
        raise Inconclusive('concrete buffer replay exceeds 1048576 words')
    def scalar(key,ty):
        value=scalars.get(key,default_word(ty))
        if ty.width == 1:
            return boolean_word(value)
        return value if fm.real(ty.domain) else int(value)

    args = []
    for token, ty in proc.params:
        name = token.s
        if ty.kind == 'int':
            args.append(scalar(name,ty))
        elif ty.kind == 'signal':
            args.append({'reads': list(map(int, streams.get(name, ())))})
        elif ty.block:
            args.append(
                [
                    {f.name.s: scalar(f'{name}[{i}].{f.name.s}', f) for f in ty.record.fields}
                    for i in range(ty.size)
                ]
            )
        else:
            fields = {}
            for index in range(ty.size):
                key = ty.field(index)
                label = f'{name}.{key}' if ty.record else f'{name}[{key}]'
                fields[key] = scalar(label,ty.element(index))
            row = fields if ty.record else list(fields.values())
            if ty.kind == 'view':
                args.append(row)
            else:
                cursor = 'tail' if ty.kind == 'slot' else 'head'
                args.append({'row': row, cursor: 0xFFFF_FFFF, 'next': 0})
    if proc.workspaces:
        from workspaces import bundle_args
        return bundle_args(proc,args)
    return args


def logical_args(proc, args):
    if proc.workspaces:
        from workspaces import expand_args
        return expand_args(proc,args)
    return args


def trace(module, name, args, *, store_values=False):
    p = module.exports[name]
    values = {t.s: v for (t, _), v in zip(p.params, logical_args(p,args), strict=True)}
    result = run(module, name, args, store_values=store_values)
    histories = {t.s: [] for t, ty in p.params if ty.kind == 'signal'}
    order = []
    actions = []
    cursors = {}
    for event in result['events']:
        op, key, *rest = event
        if op == 'acquire':
            arg = values[key]
            value = arg['reads'][len(histories[key])] if isinstance(arg, dict) else arg
            histories[key].append(value)
            order.append(key)
        if op in ('release', 'cancel', 'retain'):
            publishing = key in result['slots']
            cursor = 'tail' if publishing else 'head'
            row = result['slots' if publishing else 'receipts'][key]
            action = ('publish' if publishing else 'consume') if op == 'release' else op
            actions.append({'action': action, 'resource': key})
            cursors[key] = {'cursor': cursor, 'initial': values[key][cursor], 'final': row[cursor]}
    return dict(**result, actions=actions, cursors=cursors, observations=histories, acquire_order=order)


def observable(out):
    data = {k: v for k, v in out.items() if k != 'events'}
    data['events'] = [e for e in out['events'] if e[0] in MEMORY]
    return data


def query_size(program, index, *, first=None):
    """Canonical SMT-LIB including the failed-clause check, without get-value."""
    return _fingerprint(program, index, solver_bridge.check_command(program), first)


def _fingerprint(program, index, check, first=None):
    start = index if first is None else first
    data = (
        program
        + ''.join(f'(push 1)\n(assert (not claim{i}))\n{check}\n(pop 1)\n' for i in range(start, index + 1))
    ).encode('ascii')
    return dict(bytes=len(data), queries=data.count(b'(check-sat'), sha256=sha256(data).hexdigest())


def same_value(left,right):
    # Keep both signs of floating zero. The separate payload_unknown
    # obligations prevent a raw-equivalence claim based on two NaNs.
    if type(left) is float and type(right) is float:
        return left.hex()==right.hex()
    if isinstance(left,list) and isinstance(right,list):
        return len(left)==len(right) and all(same_value(a,b) for a,b in zip(left,right))
    if isinstance(left,dict) and isinstance(right,dict):
        return left.keys()==right.keys() and all(same_value(v,right[k]) for k,v in left.items())
    return left==right


def matches_model(actual, expected, domain):
    if type(actual) is bool:
        return actual is boolean_word(expected)
    if not fm.real(domain):
        return actual == int(expected)
    bits = fm.pack(actual,domain.width)
    model = int(expected,16) if isinstance(expected,str) else expected
    return bits == model or (fm.evaluate('is_nan',domain.width,bits) and fm.evaluate('is_nan',domain.width,model))


def paired(left, right, name, args):
    a = trace(left, name, args)
    b = trace(right, name, args)
    x, y = observable(a), observable(b)
    changed = sorted(k for k in x.keys() | y.keys() if not same_value(x.get(k), y.get(k)))
    return dict(input=args, original=a, mutant=b, changed=changed)


def witness_args(left, right, name, scalars, streams):
    # A shorter reader need not have supplied every observation used by
    # the other body. Extend only the unconstrained suffix, then trim it.
    sizes = {}
    for module in (left, right):
        counts = {}
        for block in module.graphs[name].blocks:
            for inst in block.instructions:
                if isinstance(inst, Compute) and inst.op == 'acquire':
                    counts[inst.resource] = counts.get(inst.resource, 0) + 1
        for key, n in counts.items():
            sizes[key] = max(sizes.get(key, 0), n)
    data = {
        key: [*streams.get(key, ()), *([0] * max(0, n - len(streams.get(key, ()))))]
        for key, n in sizes.items()
    }
    args = arguments(left.exports[name], scalars, data)
    pair = paired(left, right, name, args)
    proc = left.exports[name]
    for (token, ty), arg in zip(proc.params, logical_args(proc,args), strict=True):
        if ty.kind == 'signal':
            used = max(len(pair[side]['observations'][token.s]) for side in ('original', 'mutant'))
            del arg['reads'][used:]
    return args


def replay_rejection(left, right, name, example):
    args = witness_args(left, right, name, example['inputs'], example.get('observations', {}))
    pair = paired(left, right, name, args)
    out = pair['mutant']
    expected = {k: list(map(int, v)) for k, v in example.get('observations', {}).items()}
    if (
        not matches_model(out['result'], example['result'], left.exports[name].returns)
        or out['actions'] != example['actions']
        or out['observations'] != expected
        or out['acquire_order'] != example.get('acquire_order', [])
    ):
        raise Inconclusive('the reported model does not replay in the source interpreter')
    return pair


def prefix_symbols(body, prefix):
    symbols = set(re.findall(r'^\((?:declare-const|define-fun) ([a-z][a-z0-9_]*) ', body, re.M))

    def rename(text):
        return re.sub(r'\b[a-z][a-z0-9_]*\b', lambda m: prefix + m[0] if m[0] in symbols else m[0], text)

    return rename


def expand_helper(proof, module, inst, budget, prefix):
    """Use a checked, unchanged scalar helper body without assuming any postcondition."""
    fn = module.procs[inst.resource]
    if any(ty.kind != 'int' for _, ty in fn.params):
        raise Inconclusive('the relation does not expand helpers with memory loans')
    budget[0] -= 1
    if budget[0] < 0:
        raise Inconclusive('relational helper expansion limit exceeded')
    body = Executable(module, inst.resource, budget)
    if body.reads or set(body.inputs) != {f'p{i}' for i in range(len(fn.params))}:
        raise Inconclusive('unexpected non-scalar input to a pure function')
    rename = prefix_symbols(body.program(), prefix)
    # Domain restrictions hold on the call path. Moving them outside that
    # path could accidentally restrict the set of inputs to the caller.
    for i, arg in enumerate(inst.args):
        proof.define(f'{prefix}p{i}', arg.width, proof.ref(arg))
    proof.lines.extend(rename(s) for s in body.lines if s.startswith('(define-fun '))
    return prefix + 'ret'


class Executable(Obligations):
    """Exact scalar expansion for the relation and for already checked calls."""

    def __init__(self, module, name, budget=None):
        if any(isinstance(b.end, (Repeat,Step)) for b in module.graphs[name].blocks):
            raise Inconclusive('an induction step is not a complete execution trace')
        self.module = module
        self.budget = [MAX_HELPERS] if budget is None else budget
        proc = module.procs[name]
        zero = Node(proc.name, 'lit', (0,))
        formula = replace(proc, requires=(), ensures=(Node(proc.name, '==', (zero, zero)),))
        super().__init__(formula, module.graphs[name])

    def call(self, inst, on, fields):
        self.call_count += 1
        return expand_helper(self, self.module, inst, self.budget, f'helper{self.call_count}_')


@dataclass(frozen=True)
class CompletedCall:
    instruction: Compute
    active: str
    result: str
    operands: tuple[str, ...]

    def replay(self, module, model):
        if model[self.active] not in (0, 1):
            raise Inconclusive('invalid call activity flag')
        if not model[self.active]:
            return None
        # The callee is an unchanged, verified scalar helper. Its reachable
        # entry requirements were asserted by the pinned replay. The failing
        # callee itself is never part of this list.
        inst = self.instruction
        argv = []
        for key,arg in zip(self.operands, inst.args, strict=True):
            bits=model[key]
            if arg.width == 1:
                bits=bool(bits)
            elif fm.real(arg.domain):
                bits=f'0x{bits:0{arg.width//4}x}'
            elif sm.signed(arg.domain):
                bits=sm.wrap(bits,arg.width)
            argv.append(bits)
        try:
            answer = _invoke(module, inst.resource, argv)
        except (ValueError, AssertionError, IndexError, KeyError) as error:
            raise Inconclusive('cannot interpret a completed helper') from error
        status = model[self.result]
        if inst.result.width == 1:
            status = bool(status)
        if sm.signed(inst.result.domain):
            status = sm.wrap(status, inst.result.width)
        if not matches_model(answer['result'],status,inst.result.domain) or any(e[0] in MEMORY for e in answer['events']):
            raise Inconclusive('concrete helper result differs from the replay model')
        params = module.procs[inst.resource].params
        return dict(
            callee=module.source_name(inst.resource),
            line=inst.token.line,
            column=inst.token.col,
            arguments={t.s: str(v).lower() if ty.width == 1 else str(v)
                       for (t, ty), v in zip(params, argv, strict=True)},
            result=str(answer['result']).lower() if inst.result.width == 1 else str(answer['result']),
        )


class ReplayObligations(Obligations):
    """Retain the real call obligations, then bind only the completed prefix."""

    def __init__(self, proc, graph, helpers):
        if any(isinstance(b.end, (Repeat,Step)) for b in graph.blocks):
            raise Inconclusive('a symbolic iteration requires a full traversal replay')
        self.sites = []
        super().__init__(proc, graph, helpers)

    def call(self, inst, on, fields):
        result = super().call(inst, on, fields)
        self.sites.append((inst, on, result))
        return result

    def select_call(self, candidates):
        if not candidates:
            raise Inconclusive('cannot match the failed call to its definition')
        if len(candidates) == 1:
            index, call = candidates[0]
            return index, call, None
        # Multiple static copies may share the same source span after a
        # bounded loop expansion. Re-establish the first failing obligation
        # in verifier order. Selection alone is never sufficient: the caller
        # must still pin this exact copy, its arguments and its executed prefix.
        program = self.program()
        answer = solver_bridge.solve(program, candidates[-1][0] + 1, ['coverage'])
        if answer is None or answer[1]['coverage'] != 1:
            raise Inconclusive('cannot recover the failed call in the expanded graph')
        for n, (index, call) in enumerate(candidates, 1):
            if answer[0] == index:
                marker = dict(instance=n, instances=len(candidates), **query_size(program, index, first=0))
                return index, call, marker
        raise Inconclusive('the first failed obligation belongs to a different call site')

    def bind_completed(self, module, end):
        if len(self.sites) != self.call_count or not 0 <= end <= self.call_count:
            raise Inconclusive('invalid completed call prefix')
        budget = [MAX_HELPERS]
        completed = []
        for i, (inst, on, result) in enumerate(self.sites[:end], 1):
            prefix = f'completed{i}_'
            value = expand_helper(self, module, inst, budget, prefix)
            active = prefix + 'active'
            self.flag(active, on)
            self.lines.append(
                f'(assert (=> {on} (and (= {prefix}coverage #x00000001) (= {result} {value}))))'
            )
            operands = tuple(f'{prefix}p{j}' for j in range(len(inst.args)))
            completed.append(CompletedCall(inst, active, result, operands))
        return completed


class Side:
    def __init__(self, module, name, prefix, *, local=(), hidden=()):
        proc = module.exports[name]
        if any(ty.buffer for _,ty in proc.params):
            raise Inconclusive('the equivalence relation needs a sparse buffer projection')
        graph = module.graphs[name]
        self.prefix = prefix
        # Both modules have already passed the real obligations. We need the
        # guarded values, not the contracts as assumptions or extra axioms.
        self.p = Executable(module, name)
        self.payload_unknown = []
        if fm.real(proc.returns):
            self.payload_unknown.append(floatproof.term('is_nan',proc.result,'ret'))
        self.outputs = ['ret']
        self.events = {}
        self.graph = graph
        self.sites = 0
        by_name = {t.s: ty for t, ty in proc.params}
        for token, ty in proc.params:
            key = token.s
            if ty.kind in ('slot', 'receipt'):
                action = 'publish' if ty.kind == 'slot' else 'consume'
                self.outputs.append(self.p.outcome(action, key))
            if ty.kind == 'slot' or (ty.writable and key not in local):
                for i in range(ty.cells):
                    if (key, i) in hidden:
                        continue
                    width = ty.element(i).width
                    paths = []
                    for on, exit, fields in self.p.exits:
                        if ty.kind == 'slot':
                            if ('publish', key) not in exit.decisions():
                                continue
                            v = fields[key, i]
                        else:
                            v = fields[key, i] if (key, i) in fields else self.p.memory(key, i)
                        paths.append((on, v))
                    value=self.p.share(choose(paths, word(0, width)), width)
                    self.outputs.append(value)
                    if fm.real(ty.element(i).domain):
                        self.payload_unknown.append(floatproof.term('is_nan',width,value))

        def event(op, key, index=None):
            self.events.setdefault(block.label, []).append((op, key, index))
            self.sites += 1

        for block in graph.blocks:
            for inst in block.instructions:
                if isinstance(inst, Compute) and inst.op == 'acquire':
                    event('acquire', inst.resource)
                elif isinstance(inst, Compute) and inst.op in ('member', 'index', 'row_field'):
                    idx = inst.args[0]
                    sub = self.p.ref(idx)
                    if idx.width == 32:
                        sub = f'((_ zero_extend 32) {sub})'
                    key = inst.resource
                    if id(inst) in self.p.region_events:
                        key, start = self.p.region_events[id(inst)]
                        sub = f'(bvadd {start} {sub})'
                    if inst.op == 'row_field':
                        stride = len(by_name[key].record.fields)
                        offset = inst.args[1].key
                        sub = f'(bvadd (bvmul {sub} {word(stride, 64)}) {word(offset, 64)})'
                    event('read', key, sub)
                elif isinstance(inst, Store):
                    key, sub = inst.resource, word(inst.index, 64)
                    if id(inst) in self.p.region_events:
                        key, start = self.p.region_events[id(inst)]
                        ty = by_name[key]
                        stride = len(ty.record.fields) if ty.block else 1
                        sub = f'(bvadd (bvmul {start} {word(stride,64)}) {sub})'
                        if any(name == key for name, _ in hidden):
                            raise Inconclusive('partial projection of a sliced store needs its absolute index')
                    event('store', key, sub)
            if isinstance(block.end, Finish):
                for op, key in block.end.decisions():
                    if op == 'publish':
                        for j in range(by_name[key].size):
                            event('write', key, word(j, 64))
                    event('release' if op in ('consume', 'publish') else op, key)

    def pack_events(self, capacity):
        # A block may expose up to 64 rows of 64 fields. Keep the original
        # six-bit encoding for scalar rows, and all address bits for blocks.
        extent = max((ty.cells for _, ty in self.p.params.values()), default=1)
        index_bits = max(6, (extent - 1).bit_length())
        unit = index_bits + max(1, (len(self.p.params) * len(TAGS)).bit_length())
        width = unit * max(1, capacity)
        zero = word(0, width)
        incoming = {'entry': [('true', zero)]}
        exits = []
        for block in self.graph.blocks:
            options = incoming.pop(block.label)
            state = options[0][1] if len(options) == 1 else self.p.share(choose(options, zero), width)
            for op, key, index in self.events.get(block.label, []):
                tag = 1 + self.p.params[key][0] * len(TAGS) + TAGS.index(op)
                item = word(tag << index_bits, width)
                if index is not None:
                    number = f'((_ zero_extend {width - index_bits}) ((_ extract {index_bits-1} 0) {index}))'
                    item = f'(bvor {item} {number})'
                state = self.p.share(f'(bvor (bvshl {state} {word(unit, width)}) {item})', width)
            on = 'reach_' + block.label
            end = block.end
            if isinstance(end, Finish):
                exits.append((on, state))
                continue
            if isinstance(end, Jump):
                targets = [end.target]
            elif isinstance(end, Branch):
                targets = [end.yes, end.no]
            elif isinstance(end, Checked):
                targets = [end.success, end.failure]
            else:
                raise Inconclusive('unrecognised terminator')
            for target in targets:
                incoming.setdefault(target, []).append((on, state))
        self.outputs.append(self.p.share(choose(exits, zero), width))

    def encode(self, capacity, lengths):
        self.pack_events(capacity)
        # Feed one symbolic vector of observations to both variants. Each
        # load selects the input at the number of earlier reads on its path.
        # Site values and activation flags remain available for replay.
        sites = {r.symbol: r for r in self.p.reads}
        rows = []
        for line in self.p.lines:
            if line.startswith(('(set-', ';')):
                continue
            if match := re.match(r'\(declare-const (a[0-9]+) ', line):
                symbol = match[1]
                site = sites[symbol]
                param, ty = self.p.params[site.signal]
                w = ty.width
                cases = [
                    (f'(= {site.before} {word(i, w)})', f'stream_{param}_{i}')
                    for i in range(lengths[site.signal])
                ]
                selected = choose(cases, word(0, w))
                line = f'(define-fun {symbol} () (_ BitVec {w}) {selected})'
            rows.append(line)
        body = '\n'.join(rows)
        self.term = prefix_symbols(body, self.prefix)
        self.program = self.term(body)
        self.inputs = {k for k in self.p.inputs if k.startswith(('p', 'm'))}

    def decode(self, model):
        scalars = {self.p.inputs[k]: self.p.decode_word(k, model[self.prefix + k]) for k in self.inputs}
        streams = {}
        for site in self.p.reads:
            flag = model[self.prefix + site.active]
            if flag not in (0, 1):
                raise Inconclusive('invalid activity flag')
            if flag:
                streams.setdefault(site.signal, []).append(model[self.prefix + site.symbol])
        return scalars, streams


def compare(left, right, name, timeout=5000):
    """One finite equality query, after checking the common domain is nonempty."""
    for key in ('params','workspaces','effects','result','returns','order','requires','ensures','fp'):
        if getattr(left.exports[name], key) != getattr(right.exports[name], key):
            raise Inconclusive(f'procedure {key} changed')
    a, b = Side(left, name, 'l_'), Side(right, name, 'r_')
    capacity = max(a.sites, b.sites)
    if capacity > MAX_EVENTS:
        raise Inconclusive('event comparison budget exceeded')
    lengths = Counter(r.signal for r in a.p.reads) | Counter(r.signal for r in b.p.reads)
    if sum(n**2 for n in lengths.values()) > 65536:
        raise Inconclusive('observation selection budget exceeded')
    if not 1 <= timeout <= 5000:
        raise ValueError('the comparison timeout must be between 1 and 5000 ms')
    lines = [f'(set-logic {a.p.logic})', f'(set-option :timeout {int(timeout)})']
    for signal, n in sorted(lengths.items()):
        index, ty = a.p.params[signal]
        lines.extend(f'(declare-const stream_{index}_{i} (_ BitVec {ty.width}))' for i in range(n))
    for side in (a, b):
        side.encode(capacity, lengths)
        lines.append(side.program)
    names = []
    for side in (a, b):
        names.extend(side.prefix + key for key in side.p.inputs)
        names.extend(side.prefix + site.active for site in side.p.reads)
        names.extend([side.prefix + 'ret', side.prefix + 'coverage'])
    for k in sorted(a.inputs & b.inputs):
        lines.append(f'(assert (= l_{k} r_{k}))')
    diffs = [f'(distinct {a.term(x)} {b.term(y)})' for x, y in zip(a.outputs, b.outputs, strict=True)]
    diffs.extend(side.term(x) for side in (a,b) for x in side.payload_unknown)
    lines.extend(
        [
            '(check-sat)',
            f'(define-fun claim0 () Bool (and (= l_coverage #x00000001) '
            f'(= r_coverage #x00000001) (not {any_of(diffs)})))',
        ]
    )
    program = '\n'.join(lines) + '\n'
    meta = dict(
        logic=a.p.logic,
        **query_size(program, 0),
        event_sites=[a.sites, b.sites],
    )
    try:
        failure = solver_bridge.solve(program, 1, names)
    except solver_bridge.SolverError as ex:
        return 'UNKNOWN', None, dict(meta, reason=str(ex))
    if failure is None:
        return 'equivalent', None, meta
    _, model = failure
    if model['l_coverage'] != 1 or model['r_coverage'] != 1:
        raise Inconclusive('invalid path coverage')
    x, xs = a.decode(model)
    y, ys = b.decode(model)
    if any(x[k] != y[k] for k in x.keys() & y.keys()):
        raise Inconclusive('inconsistent initial words')
    streams = {}
    for key in xs.keys() | ys.keys():
        l, r = xs.get(key, []), ys.get(key, [])
        length = min(len(l), len(r))
        if l[:length] != r[:length]:
            raise Inconclusive('inconsistent signal streams')
        streams[key] = l if len(l) >= len(r) else r
    args = arguments(left.exports[name], x | y, streams)
    pair = paired(left, right, name, args)
    if not pair['changed'] and a.p.proc.fp:
        raise Inconclusive('no concrete difference, public NaN payload identity is not guaranteed')
    if (
        not pair['changed']
        or not matches_model(pair['original']['result'],a.p.decode_word('ret',model['l_ret']),a.p.proc.returns)
        or not matches_model(pair['mutant']['result'],b.p.decode_word('ret',model['r_ret']),b.p.proc.returns)
    ):
        raise Inconclusive('a symbolic difference did not replay')
    return 'different', pair, meta


def buffer_pins(ob, token, ty, value, inputs):
    """Constrain only observed valid addresses to words from the actual replay.

    An address outside the buffer cannot contribute a defined observation.
    Never grant the solver an unconstrained in-range word.
    """
    available = {}
    pattern = re.compile(re.escape(token.s) + r'\[(\d+)\](?:\.(\w+))?')
    columns = {f.name.s: i for i,f in enumerate(ty.record.fields)} if ty.block else {None:0}
    for label in inputs:
        match = pattern.fullmatch(label)
        if match and match[2] in columns and int(match[1]) < ty.size:
            available.setdefault(columns[match[2]],set()).add(int(match[1]))
    stride = len(columns)
    budget = 262_144
    for marker,(base,_,column) in ob.buffers.offsets.items():
        key = marker.removeprefix('addr_')
        if base != token.s or key not in ob.inputs:
            continue
        indices = available.get(column,())
        budget -= len(indices)
        if budget < 0:
            raise Inconclusive('sparse buffer replay budget exceeded')
        options = [f'(bvuge {marker} {word(ty.size,64)})']
        for i in sorted(indices):
            flat = i*stride+column
            actual = ob.encode_word(key,ty.cell_value(value,flat),ty.element(flat).width)
            options.append(f'(and (= {marker} {word(i,64)}) (= {key} {actual}))')
        yield any_of(options)


def confirm_violation(source, module, name, error, args, *, archived=None):
    """Pin the failed condition to a concrete input, including *executed* reads.

    Build a test-only obligation set, with no route to code generation. For
    E76, only operations through the failing call may contribute observations.
    """
    from check import Checker
    from flowcheck import Verifier, verify_graph
    from syntax import Parser

    example = error.counterexample
    parsed = Parser(source)
    procedures = parsed.module()
    helpers = {}
    for proc in procedures:
        key = proc.name.s
        if key == name:
            break
        if proc.internal:
            if proc != module.procs.get(key):
                raise Inconclusive('helper changed during replay')
            helpers[key] = verify_graph(proc, module.graphs[key], module.target, helpers)
    else:
        raise Inconclusive('missing procedure during replay')
    graph = Checker(proc, {}, module.target, helpers).function()
    verifier = Verifier(proc, module.target, helpers)
    verifier.verify(graph)
    ob = ReplayObligations(proc, graph, verifier.called)
    selection = None
    if error.code == 'E76':
        # Both front ends expose the fully qualified source name. The
        # symbolic call refers to the linked function, even for an alias.
        found = [
            (i, call)
            for i, call in enumerate(ob.calls)
            if call[0].line == error.token.line
            and call[0].col == error.token.col
            and call[3] == example['condition']
            and call[2].t.line == example['requirement_line']
            and module.source_name(call[1].name.s) == example['callee']
        ]
        index, call, selection = ob.select_call(found)
        limit = ob.call_reads[call[4][0]]
        end = call[4][0] - 1
    else:
        index = len(ob.calls) + example['condition'] - 1
        limit = len(ob.reads)
        end = ob.call_count
    if not 0 <= index < ob.count:
        raise Inconclusive('missing failed obligation')
    completed = ob.bind_completed(module, end)
    # A rejected precondition never licenses a call to its callee. Earlier
    # calls must have valid arguments on the trace used to replay the failure.
    terms = [f'claim{i}' for i, prior in enumerate(ob.calls) if prior[4][0] <= end]
    for i, ((token, ty), value) in enumerate(zip(proc.params, logical_args(proc,args), strict=True)):
        if ty.kind == 'int':
            terms.append(f'(= p{i} {ob.encode_word("p" + str(i), value, ty.width)})')
        elif ty.kind == 'signal':
            samples = example.get('observations', {}).get(token.s, [])
            if list(map(str, value['reads'][: len(samples)])) != samples:
                raise Inconclusive('signal prefix differs from the counterexample')
            sites = [s for s in ob.reads[:limit] if s.signal == token.s]
            if len(sites) * len(samples) > 65536:
                raise Inconclusive('observation replay budget exceeded')
            active = [s.active for s in sites]
            total = (
                (active[0] if len(active) == 1 else f'(bvadd {" ".join(active)})')
                if active
                else word(0, 32)
            )
            terms.append(f'(= {total} {word(len(samples), 32)})')
            for site in sites:
                cases = [
                    both(
                        f'(= {site.before} {word(j, ty.width)})',
                        f'(= {site.symbol} {word(int(v), ty.width)})',
                    )
                    for j, v in enumerate(samples)
                ]
                terms.append(f'(=> (= {site.active} #x00000001) {any_of(cases)})')
        elif ty.buffer:
            terms.extend(buffer_pins(ob, token, ty, value, example['inputs']))
        else:
            row = value if ty.kind == 'view' else value['row']
            for j in range(ty.cells):
                sym = f'm{i}_{j}'
                if sym in ob.inputs:
                    terms.append(
                        f'(= {sym} {ob.encode_word(sym, ty.cell_value(row, j), ty.element(j).width)})'
                    )
    terms.append(f'(= d{index} {word(int(example["cause"] == "false"), 32)})')
    if index in ob.members:
        family = example.get('family')
        terms.append(f'(= {ob.members[index]} {word(int(family is not None),32)})')
        if family is not None:
            from postcheck import prefix_conclusion
            clause = prefix_conclusion(proc.ensures[example['condition']-1])
            pos = family.get('index')
            if (clause is None or family.get('binder') != clause.args[0].s
                    or type(pos) is not int or not 0 <= pos < clause.args[2]):
                raise Inconclusive('invalid symbolic family member')
            terms.append(f'(= ordinal {word(pos,32)})')
    if error.code == 'E72':
        expected = example['result']
        if proc.result == 1:
            expected = boolean_word(expected)
        elif not fm.real(proc.returns):
            expected = int(expected)
        terms.append(f'(= ret {ob.encode_word("ret", expected, proc.result)})')
    pin = f'(assert {both(*terms)})\n'
    program = ob.program() + pin
    keys = ['coverage', 'site', 'ret', *(site.active for site in ob.reads[:limit]), *ob.argument_keys]
    keys.extend(ob.buffers.offsets)
    keys.extend(key for c in completed for key in (c.active, c.result, *c.operands))
    failure = solver_bridge.replay_claim(program, index, keys)
    if failure is None and completed:
        raise WitnessMismatch('the failed clause did not reproduce with concrete helper results')
    if failure is None:
        raise WitnessMismatch('the failed clause did not reproduce on the supplied input')
    if failure[0] != index or failure[1]['coverage'] != 1:
        raise Inconclusive('the failed clause did not reproduce on the supplied input')
    model = failure[1]
    order = [site.signal for site in ob.reads[:limit] if model[site.active]]
    if order != example.get('acquire_order', []):
        raise WitnessMismatch('the observed order differs on replay')
    if error.code == 'E76':
        actual = {shown: str(ob.decode_word(key, model[key])) for key, (n, label) in ob.argument_keys.items()
                  if n == call[4][0] and (shown:=ob.buffers.label(key,label,model)) is not None}
        if actual != example['arguments']:
            raise DifferentCallArguments(actual)
    elif ob.exits[model['site']][1].token.line != example['exit_line']:
        raise WitnessMismatch('the failing exit did not replay')
    result = dict(
        logic=ob.logic,
        condition=example['condition'],
        cause=example['cause'],
        **query_size(program, index),
    )
    if completed:
        result['completed_calls'] = [row for c in completed if (row := c.replay(module, model)) is not None]
    if selection is not None:
        result['expanded_call'] = selection
    if archived is not None:
        verify_recheck_stamp(archived, result, ob, graph, pin, index)
    return result


class _ArchiveScan(Obligations):
    """Recreate pre-indexing bytes for hashing only. Never used to solve a claim."""

    def candidates(self, name, width, sub):
        for i, site in enumerate(self.reads, 1):
            if site.signal == name:
                yield i, site


def verify_recheck_stamp(archived, current, ob, graph, pin, index):
    """Match the exact version 1 bytes only after a successful current replay.

    The historical ctx-simplify command predates the local preprocessing cap.
    It is used only for hashing. No report-supplied tactic or code is executed.
    """

    def same(record):
        return json.dumps(record, sort_keys=True) == json.dumps(archived, sort_keys=True)

    if same(current):
        return
    program = ob.program() + pin
    # Older signed quotient witnesses used the default command. Verify
    # only a reconstructed historical digest after an actual current SAT.
    if (solver_bridge.repeated_signed_division(program)
            and solver_bridge.check_command(program) == solver_bridge.DIVISION_CHECK
            and not ('(bvudiv ' in program and '(bvmul ' in program)
            and '; aid: indexed history\n' not in program
            and same({**current, **_fingerprint(program,index,'(check-sat)')})):
        return
    if ob.has_indexed_history and not ob.call_count and not ob.proc.requires:
        # Only the contract's selectors may change. The input labels, reads
        # and all symbols used by the pin must have the same definitions.
        if len(ob.reads) * len(ob.selections) > 65536:
            raise Inconclusive('archived history projection budget exceeded')
        scan = _ArchiveScan(ob.proc, graph)
        if (scan.inputs, scan.reads, scan.count) != (ob.inputs, ob.reads, ob.count):
            raise Inconclusive('archived history inputs changed')
        program = scan.program() + pin
    elif solver_bridge.check_command(program) not in (
        solver_bridge.BOUNDED_CONTEXT, solver_bridge.FLAT_CHECK,
    ):
        raise Inconclusive('recorded violation query did not replay')
    old = '(check-sat)'
    if '; aid: scalar joins\n' in program or '; aid: event order\n' in program:
        old = solver_bridge.CONTEXT_CHECK
    if not same({**current, **_fingerprint(program, index, old)}):
        raise Inconclusive('recorded violation query did not replay')
