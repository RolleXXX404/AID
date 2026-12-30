"""Read the closed, verified Clang 19 IR profile used by adapter.bind_adapter.

Every block is accounted for. A call has both status edges, even if the
particular examples supplied for replay never take one of them.
"""

from collections import deque
import re

from mutation_model import Inconclusive
from . import At, Call, Stop, require

NAME = r'[A-Za-z0-9._]+'
REF = rf'%{NAME}'
NUMBER = r'-?[0-9]+'
TARGETS = {
    'aarch64': 'aarch64-unknown-none-elf',
    'riscv64': 'riscv64-unknown-unknown-elf',
    'x86_64': 'x86_64-unknown-linux-gnu',
    'wasm32': 'wasm32-unknown-unknown',
}


def integer(text, width):
    require(re.fullmatch(NUMBER, text) and len(text) <= 21, 'expected an integer constant')
    n = int(text)
    require(-(1 << (width - 1)) <= n < 1 << width, 'wrong IR constant width')
    return n % (1 << width)


def result_type(width, target):
    return ('signext ' if target == 'riscv64' and width == 32 else '') + f'i{width}'


def argument_type(port, target):
    if port.mode != 'value':
        return 'ptr noundef'
    extension = ' signext' if target == 'riscv64' and port.width == 32 else ''
    return f'i{port.width} noundef{extension}'


def blocks(ir, plan, target, results):
    visibility = 'hidden' if target == 'wasm32' else 'dso_local'
    prefix_entry = f'define {visibility} {result_type(32, target)} @handoff('
    prefix = 'dso_local ' if target in ('aarch64', 'riscv64') else ''
    declarations = set()
    for node in plan.steps:
        if isinstance(node, Call):
            name = node.stage.symbol
            args = ', '.join(argument_type(p, target) for p in node.stage.ports)
            declarations.add(f'declare {prefix}{result_type(results[name], target)} @{name}({args}) #1')
    lines = [row.split(';', 1)[0].strip() for row in ir.splitlines()]
    require(lines.count(f'target triple = "{TARGETS[target]}"') == 1, 'different target triple')
    definitions = [s for s in lines if s.startswith('define ')]
    require(len(definitions) == 1, 'expected a single adapter entry')
    signature = definitions[0]
    # Clang may disambiguate a parameter such as "entry" by adding a suffix.
    # The C signature pins names and order. The ABI is strictly positional.
    args = re.findall(rf'ptr noundef ({REF})', signature)
    rendered = ', '.join(f'ptr noundef {name}' for name in args)
    require(
        len(set(args)) == len(args) == len(plan.areas) and signature == prefix_entry + rendered + ') #0 {',
        'wrong C entry or arguments',
    )
    bases = {arg: At(area.name) for arg, area in zip(args, plan.areas, strict=True)}
    require({s for s in lines if s.startswith('declare ')} == declarations, 'different C imports or ABI')
    require(not any(s.startswith(('@', 'module asm')) for s in lines), 'unexpected global data or assembly')
    table = {}
    label = None
    for line in lines[lines.index(signature) + 1 :]:
        if line == '}':
            require(table and all(table.values()), 'invalid adapter CFG')
            return table, bases
        if not line:
            continue
        if re.fullmatch(NAME + ':', line):
            label = line[:-1]
            require(label not in table, 'duplicate block')
            table[label] = []
        else:
            require(label is not None, 'missing entry label')
            table[label].append(line)
    raise Inconclusive('incomplete adapter IR')


def actual_args(rows, areas, bases, target, stage, operands):
    """No load survives a call. A scalar must refer to the current input version."""
    pointers = bases.copy()
    scalars = {}
    bits = 32 if target == 'wasm32' else 64
    for line in rows:
        gep = re.fullmatch(
            rf'({REF}) = getelementptr inbounds i(32|64), ptr ({REF}), i{bits} ({NUMBER})', line
        )
        if gep:
            out, width, base, index = gep.groups()
            require(base in pointers, 'unknown pointer origin')
            origin = pointers[base]
            area = areas[origin.area]
            offset = origin.start + int(index)
            require(
                int(width) == area.width and 0 <= offset < area.words,
                'wrong word width or address outside the declared area',
            )
            pointers[out] = At(area.name, offset)
            continue
        load = re.fullmatch(rf'({REF}) = load i(32|64), ptr ({REF}), align ([48])', line)
        if not load:
            raise Inconclusive(f'unsupported adapter instruction: {line[:128]}')
        out, width, base, align = load.groups()
        require(base in pointers, 'scalar from an unknown pointer')
        at = pointers[base]
        require(int(width) == areas[at.area].width == int(align) * 8, 'wrong scalar load type')
        scalars[out] = at

    args = operands.split(', ') if operands else []
    require(len(args) == len(stage.ports), 'wrong call arity')
    result = []
    for arg, port in zip(args, stage.ports, strict=True):
        prefix = argument_type(port, target) + ' '
        require(arg.startswith(prefix), 'different call argument type')
        value = arg[len(prefix) :]
        if port.mode != 'value':
            require(value in pointers, 'indirect pointer argument')
            result.append(pointers[value])
        elif value.startswith('%'):
            require(value in scalars, 'stale or reused scalar load')
            result.append(scalars.pop(value))
        else:
            result.append(integer(value, port.width))
    require(not scalars, 'extra load outside the declared arguments')
    return tuple(result)


def successors(rows, node, areas, bases, target, width):
    label = node.label
    require(len(rows) >= 3, f'{label}: adapter skips a call')
    call = re.fullmatch(rf'({REF}) = call {result_type(width, target)} @({NAME})\((.*)\) #2', rows[-3])
    require(call and call[2] == node.stage.symbol, f'{label}: missing or different procedure')
    arguments = actual_args(rows[:-3], areas, bases, target, node.stage, call[3])
    require(arguments == node.args, f'{label}: different arguments or offsets')
    test = re.fullmatch(rf'({REF}) = icmp (eq|ne) i{width} ({REF}), ({NUMBER})', rows[-2])
    require(
        test and test[3] == call[1] and integer(test[4], width) == node.test,
        f'{label}: different status check',
    )
    branch = re.fullmatch(rf'br i1 ({REF}), label %({NAME}), label %({NAME})', rows[-1])
    require(branch and branch[1] == test[1], f'{label}: missing branch on this call')
    yes, no = branch[2], branch[3]
    return (yes, no) if test[2] == 'eq' else (no, yes)


def returned(rows, previous):
    if len(rows) == 1:
        value = re.fullmatch(rf'ret i32 ({NUMBER})', rows[0])
        require(value, 'expected a constant adapter exit')
        return integer(value[1], 32)
    require(len(rows) == 2, 'extra instructions at adapter exit')
    phi = re.fullmatch(rf'({REF}) = phi i32 (.+)', rows[0])
    require(phi and rows[1] == f'ret i32 {phi[1]}', 'unexpected value at adapter exit')
    items = re.findall(rf'\[ ({NUMBER}), %({NAME}) \]', phi[2])
    require(
        ', '.join(f'[ {n}, %{label} ]' for n, label in items) == phi[2]
        and len({label for _, label in items}) == len(items),
        'unexpected return phi',
    )
    incoming = {label: integer(n, 32) for n, label in items}
    require(previous in incoming, 'missing incoming adapter exit')
    return incoming[previous]


def compare(ir, plan, target, results, exits):
    table, bases = blocks(ir, plan, target, results)
    if len(table) > 1024:
        raise Inconclusive('adapter block budget exceeded')
    areas = {a.name: a for a in plan.areas}
    sites = {s.label: s for s in plan.steps}
    pending = deque([(plan.steps[0].label, next(iter(table)), None)])
    calls = {}
    stops = set()
    visited = set()
    while pending:
        label, block, previous = pending.popleft()
        jumps = set()
        while True:
            require(block in table and block not in jumps, f'{label}: invalid jump or cycle')
            visited.add(block)
            rows = table[block]
            jump = len(rows) == 1 and re.fullmatch(rf'br label %({NAME})', rows[0])
            if not jump:
                break
            jumps.add(block)
            previous, block = block, jump[1]
        node = sites[label]
        if isinstance(node, Stop):
            require(returned(rows, previous) == exits[label], f'{label}: different adapter exit code')
            stops.add(label)
        elif label in calls:
            require(calls[label]['block'] == block, f'{label}: duplicated or redirected call')
        else:
            require(all(c['block'] != block for c in calls.values()), f'{label}: conflated calls')
            ok, fail = successors(rows, node, areas, bases, target, results[node.stage.symbol])
            calls[label] = dict(block=block, symbol=node.stage.symbol, ok=ok, fail=fail)
            pending.append((node.ok, ok, block))
            pending.append((node.fail, fail, block))
    require(set(calls) | stops == sites.keys(), 'plan contains unvisited sites')
    require(visited == table.keys(), 'adapter contains unchecked blocks')
    return dict(blocks=len(table), calls=calls, status_edges=2 * len(calls))
