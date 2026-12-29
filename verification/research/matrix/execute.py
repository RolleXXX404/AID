"""Checked examples in the AID interpreter and the exact-integer reference."""

from collections import Counter

from model import run

from .agreement import Rejected
from .source import limit


def arguments(law, data):
    if type(data) is not dict or set(data) != set(law.views):
        raise Rejected('M05', 'expected exactly the named input and output buffers')
    owners = {}
    arrays = {}

    def flatten(view, item, shape):
        if not shape:
            if type(item) is not int or not 0 <= item <= limit(view.width):
                raise Rejected('M06', f'{view.name} requires u{view.width} words')
            return [item]
        if type(item) is not list or len(item) != shape[0]:
            raise Rejected('M03', f'{view.name} expects shape {view.shape}')
        other = owners.get(id(item))
        if other and (view.mode == 'edit' or other.mode == 'edit'):
            raise Rejected('M05', f'{view.name} overlaps {other.name}')
        owners[id(item)] = view
        return [v for part in item for v in flatten(view, part, shape[1:])]

    for view in law.views.values():
        arrays[view.name] = flatten(view, data[view.name], view.shape)
    return arrays


def reshape(values, shape):
    if len(shape) == 1:
        return values
    return [values[i : i + shape[1]] for i in range(0, len(values), shape[1])]


def execute(checked, data):
    if checked.pipeline:
        values = arguments(checked.spec.law, data)
        if checked.pipeline.evaluate(values) != checked.spec.evaluate(values):
            raise Rejected('M12', 'fused law differs from sequential evaluation')
    return replay(checked.spec, data, [checked.baseline.module, checked.selected.module])


def replay(spec, data, modules):
    args = arguments(spec.law, data)
    code, outputs = spec.evaluate(args)
    expected = Counter() if code else Counter((c.name, c.index) for c in spec.cells)
    for module in modules:
        observed = run(module, spec.law.name, list(args.values()))
        stores = Counter((k, i) for action, k, i in observed['events'] if action == 'store')
        if (
            stores != expected
            or observed['result'] != code
            or any(observed['objects'][name] != row for name, row in outputs.items())
        ):
            raise Rejected('M12', 'interpreter differs from reference')
    return dict(
        result=code,
        stores=expected.total(),
        outputs={name: reshape(arr, spec.law.views[name].shape) for name, arr in outputs.items()},
    )
