#!/usr/bin/env python3
"""Check fresh wire and queue IR against independent total bit-vector functions."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from check import compile_source
from model import run
from verification.frontend import checked_ir
from verification.proof import DECODER_DOMAIN, SPEC, mismatch, require, translate, translate_tree, z3_api

INPUTS = ('nr', 'label', 'data_words', 'cap_count', 'extra_words')
PRELUDE = '(set-option :timeout 5000)\n(set-logic QF_BV)\n'

# Use concatenation, a 65-bit sum and explicit high-bit checks. The AID source
# uses shifts, OR and guarded arithmetic, and is translated independently.
VALID = """
(define-fun allowed () Bool
  (and (= ((_ extract 63 16) nr) (_ bv0 48))
       (= ((_ extract 63 32) label) (_ bv0 32))
       (bvule cap_count (_ bv4 64))
       (bvule (bvadd ((_ zero_extend 1) cap_count) ((_ zero_extend 1) data_words)) (_ bv7 65))
       (bvule extra_words (_ bv256 64))))
"""
ENCODE = VALID + """
(define-fun extension () (_ BitVec 9)
  (ite (= extra_words (_ bv0 64))
       (_ bv0 9)
       (concat #b1 ((_ extract 7 0) (bvsub extra_words (_ bv1 64))))))
(define-fun packed () (_ BitVec 64)
  (concat ((_ extract 31 0) label)
    (concat extension
      (concat ((_ extract 2 0) cap_count)
        (concat ((_ extract 3 0) data_words) ((_ extract 15 0) nr))))))
(define-fun expected () (_ BitVec 64) (ite allowed packed #xffffffffffffffff))
"""


def declarations(names, bits):
    return PRELUDE + ''.join(f'(declare-const {name} (_ BitVec {bits}))\n' for name in names)


def translate_module(text, rust):
    module = compile_source(text)
    ir = checked_ir(text, module, rust)
    result = {}
    for symbol in module.procs:
        units = [s for s in ir.strip().split('\n\n')
                 if s.startswith('define ') and f'@{symbol}(' in s.splitlines()[0]]
        require(len(units) == 1, f'expected exactly one definition for {symbol}')
        result[symbol] = units[0]
    return result


def functions(path, rust):
    return translate_module((ROOT / 'examples' / path).read_text(encoding='utf-8'), rust)


def compare(lib, name, actual, spec, inputs, bits, *, control=False):
    witness = mismatch(lib, actual, spec=spec, inputs=inputs, bits=bits)
    if control:
        require(witness is not None, f'{name}: failed to detect a wrong implementation')
        print(f'PASS {name}: SAT {witness}', flush=True)
        return {key: int(value, 16) for key, value in (pair.split('=') for pair in witness.split())}
    else:
        require(witness is None, f'{name}: mismatch {witness}')
        print(f'PASS {name} mismatch: UNSAT ({len(inputs)} x u{bits})', flush=True)


def negative(lib, rust, path, symbol, change, spec, inputs, bits, *, snapshot=False):
    original = (ROOT / 'examples' / path).read_text(encoding='utf-8')
    old, new = change
    require(original.count(old) == 1, f'cannot mutate {symbol}')
    altered = original.replace(old, new)
    ir = translate_module(altered, rust)[symbol]
    actual = translate_tree(ir, symbol, inputs, bits, snapshot=snapshot)
    witness = compare(lib, f'mutant {symbol} ({new})', actual, spec, inputs, bits, control=True)
    args = [witness[name] for name in inputs]
    for source, key in ((original, 'expected'), (altered, 'actual')):
        value = run(compile_source(source), symbol, args)['result']
        require(value == witness[key], f'{symbol}: model did not reproduce {key}')
    print(f'PASS {symbol}: counterexample replayed on both source programs', flush=True)


def wire(lib, rust):
    parts = functions('wire/msg_info.aid', rust)
    dec = translate(parts['ipc_extra'])
    raw = parts['ipc_encode']
    enc = translate_tree(raw, 'ipc_encode', INPUTS, 64)
    domain = declarations(INPUTS, 64)
    compare(lib, 'wire decoder', dec, SPEC, ('x8',), 64)
    compare(lib, 'wire encoder', enc, domain + ENCODE, INPUTS, 64)

    forward = domain + VALID + f"""
(define-fun decode ((x8 (_ BitVec 64))) (_ BitVec 64) {dec})
(define-fun expected () (_ BitVec 64) (ite allowed extra_words #xffffffffffffffff))
"""
    compare(lib, 'decode(encode(fields))', f'(decode {enc})', forward, INPUTS, 64)

    # Rebuild a valid incoming header from its fields and the actual decoder result.
    params = ' '.join(f'({name} (_ BitVec 64))' for name in INPUTS)
    inverse = DECODER_DOMAIN + f"""
(define-fun encode ({params}) (_ BitVec 64) {enc})
(define-fun expected () (_ BitVec 64) x8)
"""
    rebuild = f"""(ite valid
      (encode ((_ zero_extend 48) ((_ extract 15 0) x8))
              ((_ zero_extend 32) ((_ extract 63 32) x8))
              ((_ zero_extend 59) words) ((_ zero_extend 59) caps) {dec}) x8)"""
    compare(lib, 'encode(valid header fields)', rebuild, inverse, ('x8',), 64)

    negative(lib, rust, 'wire/msg_info.aid', 'ipc_encode', ('extra <= 256', 'extra < 256'),
             domain + ENCODE, INPUTS, 64)


def by_capacity(bits, expression):
    """Enumerate the nine legal capacities independently of the power-of-two guard."""
    result = f'(_ bv0 {bits})'
    for n in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        result = f'(ite (= entries (_ bv{n} 32)) {expression(n)} {result})'
    return result


def queue(lib, rust):
    parts = functions('queue.aid', rust)
    for side, scale, stride in [('sq', 1, 64), ('cq', 2, 32)]:
        def offset(n):
            start = 64 if side == 'sq' else 64 + n * 64
            return (f'(bvadd (_ bv{start} 32) (bvmul (_ bv{stride} 32) '
                    f'(bvurem ticket (_ bv{scale * n} 32))))')

        name = side + '_offset'
        inputs = ('ticket', 'entries')
        spec = declarations(inputs, 32) + (
            f'(define-fun expected () (_ BitVec 32) {by_capacity(32, offset)})\n')
        translated = translate_tree(parts[name], name, inputs, 32)
        compare(lib, name, translated, spec, inputs, 32)

        name = side + '_space'
        inputs = ('head', 'tail', 'entries')
        capacity = by_capacity(33, lambda n: f'(_ bv{scale * n} 33)')
        # A single acquire observation is a free variable. This checks only the
        # returned count, not the visibility or synchronization of the load.
        spec = declarations(inputs, 32) + f"""
(define-fun capacity () (_ BitVec 33) {capacity})
(define-fun adjusted_tail () (_ BitVec 33)
  (concat (ite (bvult tail head) #b1 #b0) tail))
(define-fun occupied () (_ BitVec 33)
  (bvsub adjusted_tail ((_ zero_extend 1) head)))
(define-fun expected () (_ BitVec 32)
  (ite (bvuge occupied capacity) (_ bv0 32)
       ((_ extract 31 0) (bvsub capacity occupied))))
"""
        raw = parts[name]
        compare(lib, name, translate_tree(raw, name, inputs, 32, snapshot=True), spec, inputs, 32)
        if side == 'cq':
            negative(lib, rust, 'queue.aid', name,
                     ('sub_checked(2 * n, used)', 'sub_checked(n, used)'),
                     spec, inputs, 32, snapshot=True)

    inputs = ('flags',)
    spec = declarations(inputs, 32) + """
(define-fun expected () (_ BitVec 32) ((_ zero_extend 31) ((_ extract 0 0) flags)))
"""
    flag = translate_tree(parts['need_wakeup'], 'need_wakeup', inputs, 32, snapshot=True)
    compare(lib, 'need_wakeup', flag, spec, inputs, 32)

    # Live CQ consumers use distance after one acquire. Count the two segments
    # separately on a crossing, using an extra bit for the end of the u32 range.
    inputs = ('tail', 'head')
    spec = declarations(inputs, 32) + """
(define-fun t () (_ BitVec 33) ((_ zero_extend 1) tail))
(define-fun h () (_ BitVec 33) ((_ zero_extend 1) head))
(define-fun length () (_ BitVec 33)
  (ite (bvult t h) (bvadd (bvsub (_ bv4294967296 33) h) t) (bvsub t h)))
(define-fun expected () (_ BitVec 32) ((_ extract 31 0) length))
"""
    raw = functions('memory.aid', rust)['distance']
    compare(lib, 'distance', translate_tree(raw, 'distance', inputs, 32, snapshot=True),
            spec, inputs, 32)
    # Require the broken client to miss a realisable occupancy for an eight-entry SQ.
    negative(lib, rust, 'memory.aid', 'distance',
             ('return acquire(tail) -% head;',
              'let t = acquire(tail); if t < head { return 0; } else { return t -% head; }'),
             spec + '(assert (bvule length (_ bv16 33)))\n', inputs, 32, snapshot=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', action='store_true', help='check IR emitted by both front ends')
    args = parser.parse_args()
    z3 = z3_api()
    print('Z3', z3.Z3_get_full_version().decode('ascii'), flush=True)
    wire(z3, args.rust)
    queue(z3, args.rust)
