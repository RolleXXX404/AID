"""Bounded model comparison for the staging protocol, no LLVM required."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import compile_source
from syntax import AidError
from model import run


def check():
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
                    m = compile_source(prefix + stages + last + '}')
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


if __name__ == '__main__':
    check()
