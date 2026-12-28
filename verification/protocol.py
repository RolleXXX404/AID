"""Bounded model comparison for the staging protocol, no LLVM required."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import compile_source
from syntax import AidError
from model import run


def check(compile_program=compile_source):
    count = passed = cancelled = published = 0
    q = dict(row=[33]*3, tail=87, next=88)
    prefix = 'proc f(q: slot<u32, 3>) -> u32 uses [publish(q) on 0] {'
    for k in range(6):
        for trace in product(range(4), repeat=k):
            stages = ''.join(f'stage q[{i}] = {i+1};' for i in trace)
            for op, code in product(['publish','cancel','return'], [0,1]):
                last = f'{op} q -> {code};' if op != 'return' else f'return {code};'
                count += 1
                distinct = len(set(trace)) == len(trace)
                valid = distinct and set(trace) <= {0,1,2}
                do_publish = op == 'publish' and code == 0 and len(trace) == 3
                do_cancel = op == 'cancel' and code == 1
                expected = valid and (do_publish or do_cancel)
                try:
                    m = compile_program(prefix + stages + last + '}')
                except AidError:
                    if expected:
                        raise
                    continue
                if not expected:
                    raise RuntimeError(f'unexpected acceptance: {trace} {last}')
                r = run(m, 'f', [q])
                row = [1,2,3] if do_publish else q['row']
                if r['slots']['q'] != dict(row=row, tail=87+int(do_publish), next=88) or r['result'] != code:
                    raise RuntimeError(f'bad output: {trace} {last}')
                passed += 1
                cancelled += int(do_cancel)
                published += int(do_publish)
    print(f'PASS bounded slot language: {count} traces, {passed} accepted '
          f'({published} publish, {cancelled} cancel), {count-passed} rejected')


def check_branches(compile_program=compile_source):
    """Compare two-way programs with an oracle over both complete traces."""
    stages = ((), (0,), (1,), (0, 1), (1, 0), (0, 0), (2,))
    exits = ('publish q -> 0;', 'cancel q -> 1;', 'publish q -> 1;',
             'cancel q -> 0;', 'return 0;')
    templates = (
        ('if x == 0 {{ {} }} else {{ {} }}', 0),
        ('guard x != 0 else {{ {} }} {}', 0),
        ('let n = add_checked(x, 1) else {{ {} }} {}', (1 << 32) - 1),
    )
    header = 'proc f(q:slot<u32,2>, x:u32)->u32 uses[publish(q) on 0] {'
    slot = dict(row=[90, 91], tail=(1 << 32) - 1, next=0)
    count = accepted = executions = 0

    def writes(trace):
        return ''.join(f'stage q[{i}] = {i + 1};' for i in trace)

    def valid(trace, end):
        # A complete publication contains a permutation of both fields.
        if end == exits[0]:
            return sorted(trace) == [0, 1]
        return end == exits[1] and trace in stages[:5]

    for prefix, left, right in product(stages, repeat=3):
        for first, second in product(exits, repeat=2):
            expected = valid(prefix + left, first) and valid(prefix + right, second)
            for template, x in templates:
                body = template.format(writes(left) + first, writes(right) + second)
                source = header + writes(prefix) + body + '}'
                count += 1
                try:
                    module = compile_program(source)
                except AidError:
                    if expected:
                        raise
                    continue
                if not expected:
                    raise RuntimeError(f'unexpected acceptance: {source}')
                accepted += 1
                for arg, end in ((x, first), (1, second)):
                    result = run(module, 'f', [slot, arg])
                    published = end == exits[0]
                    after = dict(row=[1, 2], tail=0, next=0) if published else slot
                    events = ([['write', 'q', 0], ['write', 'q', 1], ['release', 'q', 0]]
                              if published else [['cancel', 'q']])
                    if result != dict(result=int(not published), slots={'q': after}, events=events):
                        raise RuntimeError(f'wrong edge for x={arg}: {source}')
                    executions += 1
    print(f'PASS branching slots: {count} programs, {accepted} accepted, '
          f'{count - accepted} rejected, {executions} paths executed')


def check_joins(compile_program=compile_source):
    """Bounded two-field diamonds. The oracle operates on traces, not compiler state."""
    header = 'proc join_test(q:slot<u32,2>, x:u32)->u32 uses[publish(q) on 0]{'
    slot = dict(row=[90, 91], tail=(1 << 32) - 1, next=0)
    traces = ((), (0,), (1,), (0,1), (1,0), (0,0), (2,))
    exits = ('', 'cancel q->1;', 'publish q->0;')
    suffixes = ('publish q->0;', 'cancel q->2;', 'return 0;')
    count = accepted = executions = phis = 0

    def writes(trace, base):
        return ''.join(f'stage q[{i}]={base + i};' for i in trace)

    def valid(trace):
        return sorted(trace) in ([], [0], [1], [0,1])

    def legal(trace, end):
        return valid(trace) and (end.startswith('cancel') or
                                 (end.startswith('publish') and len(trace) == 2))

    for prefix, left, right in product(traces[:3], traces, traces):
        for yes, no in product(exits, repeat=2):
            incoming = [(prefix + arm, exit_) for arm, exit_ in ((left, yes), (right, no))]
            live = [t for t, end in incoming if not end]
            compatible = bool(live) and all(set(t) == set(live[0]) for t in live)
            prefix_ok = all(legal(t, end) for t, end in incoming if end)
            branch = (header + writes(prefix, 10) + 'if x==0 {' + writes(left, 20) + yes
                      + '}else{' + writes(right, 30) + no + '}')
            for tail, last in product(traces, suffixes):
                expected = compatible and prefix_ok and all(legal(t + tail, last) for t in live)
                source = branch + writes(tail, 40) + last + '}'
                count += 1
                try:
                    module = compile_program(source)
                except AidError:
                    if expected:
                        raise
                    continue
                if not expected:
                    raise RuntimeError(f'unexpected joined acceptance: {source}')
                accepted += 1
                ir = module.ir
                expected_phis = len(left) if len(live) == 2 else 0
                if ir.count(' = phi i32 ') != expected_phis:
                    raise RuntimeError(f'wrong phi count: {source}')
                phis += expected_phis
                for x, arm, end in ((0, left, yes), (1, right, no)):
                    result = run(module, 'join_test', [slot, x])
                    publish = (end or last).startswith('publish')
                    code = 0 if publish else (1 if end else 2)
                    row = [10 + i if i in prefix else (20 + 10*x) + i if i in arm else 40 + i
                           for i in range(2)]
                    after = dict(row=row, tail=0, next=0) if publish else slot
                    events = ([['write','q',0], ['write','q',1], ['release','q',0]]
                              if publish else [['cancel','q']])
                    if result != dict(result=code, slots={'q':after}, events=events):
                        raise RuntimeError(f'wrong joined result on x={x}: {source}')
                    executions += 1
    print(f'PASS CFG joins: {count} programs, {accepted} accepted, {count - accepted} rejected, '
          f'{executions} paths executed, {phis} phi values')


if __name__ == '__main__':
    check()
    check_branches()
    check_joins()
