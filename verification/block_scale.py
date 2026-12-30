"""A maximal block loan should only materialize the words used at a call."""

import argparse
import json
from math import ceil
from statistics import median
import subprocess
from time import perf_counter_ns

from check import compile_with_proofs
from objectinfo import require
from syntax import AidError
from verification.frontend import RUST

TEXT = (
    'record Wide{'
    + ''.join(f'm{i}:u32;' for i in range(64))
    + '}'
    + """fn last(data:loan view<Wide,64>)->u32 uses[read(data)]
    requires [data[63].m63<10] ensures [result==data[63].m63] = data[63].m63;
proc tail(rows:loan view<Wide,64>)->u32 uses[read(rows)] ensures [result<10] {
    guard rows[63].m63<10 else return 0;
    return last(&rows);
}"""
)
WRONG = TEXT.replace('guard rows[63].m63<10', 'guard rows[62].m63<10')


def calls(frontend, samples):
    times = []
    for i in range(samples):
        start = perf_counter_ns()
        if frontend == 'Python':
            _, proofs = compile_with_proofs(TEXT)
            query = proofs[-1].query.encode('ascii')
        else:
            query = subprocess.check_output(
                [RUST, 'prove', '-', '--proc', 'tail', '--format', 'smt2'],
                input=TEXT.encode('ascii'),
                timeout=60,
            )
        times.append(round((perf_counter_ns() - start) / 1e6, 3))
        require(query.count(b'(check-sat') == 2, 'missing proof')
        require(query.count(b'(declare-const m0_') == 1 and b'm0_4095' in query, 'wrong memory selection')
        require(
            query.count(b'(define-fun arg1_') == 1 and b'arg1_0_4095' in query, 'wrong argument selection'
        )
        if not i:
            result = subprocess.check_output(['z3', '-in', '-smt2'], input=query, timeout=15).split()
            require(result == [b'unsat', b'unsat'], 'uncertified block loan')
    print(
        frontend,
        len(query),
        'bytes, 1 input word, 1 argument word, 2 requests, median',
        median(times),
        'p95',
        sorted(times)[ceil(samples * 0.95) - 1],
        'ms',
        times,
        flush=True,
    )


def bad_index():
    try:
        compile_with_proofs(WRONG)
    except AidError as ex:
        require(ex.code == 'E76', str(ex))
        witness = ex.counterexample
    else:
        raise ValueError('changed guard accepted by Python')
    result = subprocess.run(
        [RUST, 'check', '-', '--diagnostic-format=json'],
        input=WRONG.encode('ascii'),
        capture_output=True,
        timeout=40,
    )
    require(result.returncode and not result.stdout, 'changed guard accepted by Rust')
    d = json.loads(result.stderr)
    require(d['code'] == 'E76', 'missing requirement diagnostic')
    for item in (witness, d['counterexample']):
        require(
            int(item['inputs']['rows[62].m63']) < 10 and int(item['inputs']['rows[63].m63']) >= 10,
            'bad witness',
        )
        require(
            item['arguments'] == {'data[63].m63': item['inputs']['rows[63].m63']}, 'wrong call arguments'
        )
    print(
        'PASS different rows still produce E76 with both root coordinates and the failed formal', flush=True
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int, default=10)
    args = parser.parse_args()
    require(1 <= args.samples <= 100, 'expected 1..100 samples')
    for mode in ('Python', 'Rust'):
        calls(mode, args.samples)
    bad_index()


if __name__ == '__main__':
    main()
