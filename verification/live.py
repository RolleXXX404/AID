"""Client-only AID objects and result checks for a locally booted AID Core."""
from __future__ import annotations

from dataclasses import dataclass, replace
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil

from abi import interface
from aidllvm import emit
from audit import closed
from objectinfo import elf_sections, functions
from verification.frontend import checked_ir

HERE = Path(__file__).resolve().parent
CLIENT = {
    'notify': ('post_notify',),
    'completion': ('accept_cqe',),
    'queue': ('sq_space', 'sq_offset', 'cq_offset', 'need_wakeup'),
    'memory': ('distance',),
}
FIXED = ('sq_write_offset__n_8', 'cq_read_offset__n_8')
FIXED_EVENT = '@aid:user name=init text="AID fixed n=8 sq_checks=4129 cq_checks=4130"'
TYPED = {'notify': 'contracts/sq', 'completion': 'contracts/cq'}
MODULAR = {'notify': 'systems/submission', 'completion': 'systems/ack', 'observe': 'systems/observe'}
PROBE_EVENT = re.compile(
    r'@aid:user name=init text="AID modular n=8 calls=([1-9][0-9]{0,2}) ready=3 exhausted=([1-9][0-9]{0,2})"')


def check_protocol(name, module, *, modular=False):
    """Reject drift even if the pointer-level ABI and symbol names still match."""
    spec = {
        'notify': (
            'NotifySqe',
            ('command', 'user_data', 'handle', 'mask', 'arg2', 'arg3', 'arg4', 'arg5'),
            'NotifyResult',
            ('Ok', 'WideHandle', 'BadMode'),
        ),
        'completion': (
            'Completion',
            ('user_data', 'status_flags', 'value0', 'value1'),
            'CqeResult',
            ('Ok', 'Tag', 'Status', 'Value0', 'Value1'),
        ),
    }
    record, fields, status, variants = spec[name]
    proc = module.procs[CLIENT[name][0]]
    ty = proc.params[0][1]
    row = ty.record
    expected = [(field, 64, i * 8) for i, field in enumerate(fields)]
    if (
        row is None
        or row.name.s != record
        or (row.size, row.alignment, row.padding) != (len(fields) * 8, 8, ())
        or [(f.name.s, f.width, f.offset) for f in row.fields] != expected
    ):
        raise ValueError(f'{name}: unexpected ring record')
    if modular and (not row.fixed or ty.mode != 'own'):
        raise ValueError(f'{name}: expected an owned resource with fixed layout')
    if (
        not proc.returns
        or proc.returns.kind != 'error'
        or proc.returns.name.s != status
        or [(t.s, code) for t, code in proc.returns.variants] != list(zip(variants, range(len(variants))))
        or len(proc.ensures) != 7
    ):
        raise ValueError(f'{name}: unexpected status or missing obligations')
    if name == 'notify':
        commands = row.fields[0].domain
        if (
            not commands
            or commands.kind != 'enum'
            or commands.name.s != 'NotifyCommand'
            or [(t.s, k) for t, k in commands.variants] != [('Signal', 28), ('Wait', 29)]
        ):
            raise ValueError('notify: unexpected command encoding')
    if any(f.domain for f in row.fields[int(name == 'notify') :]):
        raise ValueError(f'{name}: arbitrary ring words must remain plain integers')


@dataclass
class LiveObjects:
    objects: dict[str, bytes]
    bindings: dict[str, str]
    code: dict[str, bytes]
    specialized: bool = False
    modular: bool = False


def check_client_code(code, *, specialized=False, modular=False):
    refs = json.loads((HERE.parent / 'reviewed.json').read_text(encoding='utf-8'))['aarch64']
    expected = {name for functions in CLIENT.values() for name in functions}
    if specialized:
        expected.update(FIXED)
    if modular:
        expected.add('observe_cq')
    if set(code) != expected:
        raise ValueError('incomplete or unexpected live client function set')
    for symbol, body in code.items():
        if refs[symbol]['sha256'] != sha256(body).hexdigest():
            raise ValueError(f'{symbol}: unreviewed live client instructions')


def prepare(example_module, *, rust=False, specialized=False, modular=False):
    from check import compile_source
    from verification.fusion import functions as ir_functions
    from verification.guards_a64 import compare, SIGNATURES
    from verification.proof import z3_api
    from verification.publication import check_paths, instructions

    result = LiveObjects({}, {}, {}, specialized, modular)
    solver = z3_api()
    selected_modules = dict(CLIENT)
    typed = MODULAR if modular else TYPED
    if specialized:
        selected_modules['access8'] = FIXED
    if modular:
        selected_modules['observe'] = ('observe_cq',)
    for name, names in selected_modules.items():
        source, module = example_module(typed.get(name, name), 'aarch64')
        if name in TYPED:
            check_protocol(name, module, modular=modular)
        # Select complete checked functions, excluding host-side simulation of CQ production.
        checked = checked_ir(source, module, rust)
        if name in typed:
            # Keep internal helpers referenced by a checked entry point.
            guest_ir = checked
        else:
            units = checked.strip().split('\n\n')
            selected = [
                s
                for s in units
                if s.startswith('declare ') or any(f'@{n}(' in s.splitlines()[0] for n in names)
            ]
            guest_ir = '\n\n'.join(selected) + '\n'
        obj = emit(guest_ir, 'aarch64', 'obj', 2)
        closed(obj)
        if name in typed:
            # A weaker but true postcondition could leave all instructions
            # untouched. Require the exact reviewed source, ABI and SMT-LIB.
            from bundle import generate

            verified, report = generate(module, source.encode('ascii'), 2, True, reviewed=True)
            if report['review']['module'] != Path(typed[name]).name or obj != verified['module.o']:
                raise ValueError(f'{name}: typed client differs from reviewed build')
        sections = elf_sections(obj, 'aarch64')
        exports = {}
        for symbol, binding, index, _, data in functions(obj, sections):
            if (
                binding != 1
                or symbol not in names
                or symbol in exports
                or sections[index].flags != 6
                or any(s.kind in (4, 9) and s.info == index and s.size for s in sections)
            ):
                raise ValueError(f'{name}: unexpected function or text relocation: {symbol}')
            exports[symbol] = data
        if set(exports) != set(names):
            raise ValueError(f'{name}: missing guest functions')
        # Check the objects actually bound into init, which can differ from a
        # full example module after unused procedures have been removed.
        if any(symbol in SIGNATURES for symbol in names):
            reference = compile_source(source, 'aarch64', fuse_guards=False)
            before = ir_functions(checked_ir(source, reference, rust, fuse_guards=False))
            for symbol in names:
                if symbol in SIGNATURES:
                    if symbol in FIXED:
                        from verification.access import validate

                        for observe in (False, True):
                            if validate(solver, before[symbol], symbol, 8, observe) is not None:
                                raise ValueError(f'{symbol}: bad specialization contract')
                    witnesses = compare(solver, symbol, before[symbol], instructions(obj, symbol))
                    if any(witnesses):
                        raise ValueError(f'{symbol}: guest machine code diverges from IR: {witnesses}')
        view = replace(
            module,
            procs={key: module.procs[key] for key in names},
            graphs={key: module.graphs[key] for key in names},
        )
        result.code.update(exports)
        result.objects[name] = obj
        result.bindings[name] = interface(module if name in typed else view, 'rust')
    check_client_code(result.code, specialized=specialized, modular=modular)
    check_paths('post_notify', instructions(result.objects['notify'], 'post_notify'))
    check_paths('accept_cqe', instructions(result.objects['completion'], 'accept_cqe'))
    if modular:
        from verification.observe_a64 import verify_observer
        verify_observer(solver, result.objects['observe'])
        print('PASS modular live SQ/CQ: 14 ring and 9 observation postconditions, fixed 64/32-byte records, '
              'reviewed AArch64 code and exact CQ distance and acquire count', flush=True)
    else:
        print('PASS typed live SQ/CQ: 14 postconditions, 64/32-byte records, reviewed AArch64 code', flush=True)
    return result


def install(init: Path, live: LiveObjects):
    src = init / 'src/aid_live'
    src.mkdir()
    shutil.copyfile(HERE / 'core/live.rs', init / 'src/aid_live.rs')
    shutil.copyfile(HERE / 'core/one_shot.rs', init / 'src/one_shot.rs')
    for name, data in live.objects.items():
        (init / f'{name}.o').write_bytes(data)
        (src / f'{name}.rs').write_text(live.bindings[name], encoding='utf-8')


STREAM = 4096
CAPACITIES = (1, 2, 4, 8, 16, 32, 64, 128, 256)
EVENT = re.compile(
    r'@aid:user name=init text="AID live SQ/CQ n=(\d+) sq=(\d+) cq=(\d+) '
    r'cancel=(\d+) retain=(\d+) full=(\d+) wake=(\d+) reverse=(\d+) stream=(\d+) '
    r'start=(\d+) end=(\d+)"')


def check_log(log, marker, *, rollover=False, specialized=False, modular=False):
    """Require a complete transaction trace from init and clean kernel counters."""
    if any('AID live FAIL' in line for line in log):
        raise ValueError('EL0 reported a live ring failure')
    events = [(i, line) for i, line in enumerate(log)
              if line.startswith('@aid:user name=init text="AID live SQ/CQ')]
    if len(events) != len(CAPACITIES):
        raise ValueError('expected one live SQ/CQ event for every capacity')
    # DEBUG_WRITE prints both "[init] ..." and an @aid:user event. Only the
    # latter identifies a machine event, just as for per-capacity counters.
    fixed = [(i, s) for i, s in enumerate(log)
             if s.startswith('@aid:user ') and ' text="AID fixed ' in s]
    if specialized:
        if (len(fixed) != 1 or fixed[0][1] != FIXED_EVENT or
                not events[2][0] < fixed[0][0] < events[3][0]):
            raise ValueError(f'missing or wrong N=8 specialization evidence: {fixed!r}')
    elif fixed:
        raise ValueError('unexpected specialized calls')
    probes = [(i, s) for i, s in enumerate(log)
              if s.startswith('@aid:user ') and ' text="AID modular' in s]
    if modular:
        limit = fixed[0][0] if specialized else events[3][0]
        if len(probes) != 1 or not events[2][0] < probes[0][0] < limit:
            raise ValueError('missing or misplaced modular CQ evidence')
        probe = PROBE_EVENT.fullmatch(probes[0][1])
        if not probe or not 4 <= int(probe[1]) <= 601 or int(probe[1]) != 3 + int(probe[2]):
            raise ValueError('invalid modular CQ counts')
    elif probes:
        raise ValueError('unexpected modular CQ evidence')
    first = log.index(f'@aid:user name=init text="{marker}"')
    end = log.index('@aid:init exit=0')
    total = num_wake = 0
    trace = []
    for (pos, line), n in zip(events, CAPACITIES, strict=True):
        match = EVENT.fullmatch(line)
        if not match or not first < pos < end:
            raise ValueError('invalid live event or order')
        size, sq, cq, cancel, retain, full, wake, reverse, stream, start, final = map(int, match.groups())
        # Two batches, one blocked signal, one WAIT, two failing operations,
        # one deferred WAIT and one kernel cancellation. At N=8 add two waits,
        # two signal/wait pairs and a stream followed by its aggregate WAIT.
        count = 2 * n + 6 + (STREAM + 7 if n == 8 else 0)
        if (size, sq, cq, cancel, retain, full) != (n, count, count, 2, 4 + int(n == 8), 2):
            raise ValueError(f'wrong live SQ/CQ accounting: {line}')
        # With a synthetic start, the first direct batch ends at zero.
        # At N=8 the crossing instead occurs four submissions into the poll stream.
        distance = 30 if n == 8 else n
        expected = ((1 << 32) - distance, count - distance) if rollover else (0, count)
        if (start, final) != expected:
            raise ValueError(f'wrong initial or final ring cursor: {line}')
        if (reverse, stream) != ((2, STREAM) if n == 8 else (0, 0)):
            raise ValueError('incomplete async or streaming test')
        # A kick is conditional. Its exact count depends on when the poller sleeps.
        if not (1 <= wake <= 2 * STREAM + 3 if n == 8 else wake == 0):
            raise ValueError('wrong poll wakeup count')
        total += sq
        num_wake += wake
        if modular and n == 8:
            trace.append(probes[0][1])
        if specialized and n == 8:
            trace.append(FIXED_EVENT)
        trace.append(line)
    for prefix, required in (('@aid:objs ', ('rings=0', 'polls=0')),
                             ('@aid:pools ', ('root_used=0', 'user_leaked=0'))):
        finals = [(i, line) for i, line in enumerate(log) if line.startswith(prefix)]
        if len(finals) != 1 or not events[-1][0] < finals[0][0] < log.index('@aid:done status=ok'):
            raise ValueError(f'missing or misplaced kernel counters: {prefix}')
        for field in required:
            key = field.split('=')[0] + '='
            if [x for x in finals[0][1].split() if x.startswith(key)] != [field]:
                raise ValueError(f'kernel cleanup failed: {field}')
        trace.append(finals[0][1])
    return total, num_wake, trace
