#!/usr/bin/env python3
"""Check one AID ipc_extra IR tree against a separately written ABI formula."""
import argparse
import ctypes as C
from pathlib import Path
import re
import sys

# MsgInfo::decode_extended, projected to invalid / extra count (proof.md).
# This side uses field slices and short unsigned vectors, independent of IR.
SPEC = """
(set-option :timeout 5000)
(set-logic QF_BV)
(declare-const x8 (_ BitVec 64))
(define-fun words () (_ BitVec 5) ((_ zero_extend 1) ((_ extract 19 16) x8)))
(define-fun caps () (_ BitVec 5) ((_ zero_extend 2) ((_ extract 22 20) x8)))
(define-fun lenm1 () (_ BitVec 8) ((_ extract 30 23) x8))
(define-fun extended () Bool (= ((_ extract 31 31) x8) #b1))
(define-fun extra () (_ BitVec 9)
  (ite extended (bvadd ((_ zero_extend 1) lenm1) (_ bv1 9)) (_ bv0 9)))
(define-fun valid () Bool
  (and (bvule words (_ bv7 5)) (bvule caps (_ bv4 5))
       (bvule (bvadd words caps) (_ bv7 5))
       (or extended (= lenm1 #x00)) (bvule extra (_ bv256 9))))
(define-fun expected () (_ BitVec 64)
  (ite valid ((_ zero_extend 55) extra) #xffffffffffffffff))
"""

OP = {"and": "bvand", "lshr": "bvlshr", "add": "bvadd", "icmp ule": "bvule",
      "icmp ult": "bvult", "icmp ugt": "bvugt", "icmp eq": "=", "icmp ne": "distinct"}
ARG = r"(?:%p0|%v[0-9]+|0|[1-9][0-9]{0,19})"
ASSIGN = re.compile(rf"(%v[0-9]+) = ({'|'.join(OP)}) i64 ({ARG}), ({ARG})")
BRANCH = re.compile(r"br i1 (%v[0-9]+), label %(b[0-9]+), label %(b[0-9]+)")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def translate(ir):
    """Only the raw compiler dialect. Every line and both arms must be checked."""
    require(len(ir) < 65536 and re.fullmatch(r"[ -~\t\n]+", ir), "unexpected IR encoding or size")
    lines = [s.strip() for s in ir.split("\n") if s.strip()]
    require(3 <= len(lines) <= 256 and lines[:2] == [
        "define i64 @ipc_extra(i64 %p0) {", "entry:"] and lines[-1] == "}", "IR envelope")
    blocks = {}
    for line in lines[1:-1]:
        if re.fullmatch(r"(?:entry|b[0-9]+):", line):
            name = line[:-1]
            require(name not in blocks, f"duplicate block {name}")
            blocks[name] = []
        else:
            blocks[name].append(line)
    seen, bound = set(), set()

    def visit(name, inherited):
        require(name in blocks and name not in seen and blocks[name],
                f"missing, repeated or empty block {name}")
        seen.add(name)
        types = inherited.copy()

        def value(arg, sort="i64"):
            if arg.isdecimal():
                require(sort == "i64" and int(arg) < 1 << 64, f"bad literal {arg}")
                return f"(_ bv{arg} 64)"
            require(types.get(arg) == sort, f"invalid {sort} use of {arg}")
            return "x8" if arg == "%p0" else arg[1:]

        *body, term = blocks[name]
        bindings = []
        for line in body:
            m = ASSIGN.fullmatch(line)
            require(m, f"unsupported instruction {line!r}")
            dest, op, left, right = m.groups()
            require(dest not in bound, f"duplicate SSA name {dest}")
            if op == "lshr":
                require(right.isdecimal() and int(right) < 64, "unsafe shift amount")
            expr = f"({OP[op]} {value(left)} {value(right)})"
            bindings.append(f"(let (({dest[1:]} {expr})) ")
            bound.add(dest)
            types[dest] = "i1" if op.startswith("icmp") else "i64"

        if ret := re.fullmatch(rf"ret i64 ({ARG})", term):
            result = value(ret[1])
        elif br := BRANCH.fullmatch(term):
            cond = value(br[1], "i1")
            result = f"(ite {cond} {visit(br[2], types)} {visit(br[3], types)})"
        else:
            raise ValueError(f"unsupported terminator {term!r}")
        return "".join(bindings) + result + ")" * len(bindings)

    result = visit("entry", {"%p0": "i64"})
    require(seen == blocks.keys(), "unreachable block")
    return result


def z3_api():
    lib = C.CDLL("libz3.so.4")
    ptr, string = C.c_void_p, C.c_char_p
    for name, result, *params in [
        ("get_full_version", string), ("mk_config", ptr), ("del_config", None, ptr),
        ("mk_context", ptr, ptr), ("del_context", None, ptr),
        ("eval_smtlib2_string", string, ptr, string),
    ]:
        fn = getattr(lib, "Z3_" + name)
        fn.restype, fn.argtypes = result, params
    return lib


def mismatch(lib, expr):
    query = SPEC + f"""
(define-fun actual () (_ BitVec 64) {expr})
(assert (distinct actual expected))
(check-sat)
"""
    config = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(config)
    lib.Z3_del_config(config)
    try:
        def evaluate(s):
            out = lib.Z3_eval_smtlib2_string(ctx, s.encode("ascii"))
            require(out, "Z3 returned no response")
            return out.decode("ascii").strip()

        status = evaluate(query)
        if status == "unsat":
            return None
        require(status == "sat", f"inconclusive solver response {status!r}")
        model = evaluate("(get-value (x8 actual expected))")
        fields = re.findall(r"\((x8|actual|expected)\s+#x([0-9a-fA-F]{16})\)", model)
        require(len(fields) == 3 and {k for k, _ in fields} == {"x8", "actual", "expected"},
                f"unexpected model {model!r}")
        values = {k: int(v, 16) for k, v in fields}
        require(values["actual"] != values["expected"], "bad witness")
        return " ".join(f"{k}=0x{v:016x}" for k, v in values.items())
    finally:
        lib.Z3_del_context(ctx)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ir", type=Path, nargs="?", default=Path(__file__).with_name("ipc.ll"))
    ir = parser.parse_args().ir.read_text(encoding="ascii")
    expr = translate(ir)
    z3 = z3_api()
    print("Z3", z3.Z3_get_full_version().decode("ascii"))
    witness = mismatch(z3, expr)
    require(witness is None, f"SAT: ipc_extra mismatch, {witness}")
    print("ipc_extra mismatch: UNSAT (all 2^64 defined inputs)")

    # Negative control: reject exactly four capabilities, which the ABI permits.
    altered, count = re.subn(r"icmp ule i64 (%v[0-9]+), 4\b", r"icmp ult i64 \1, 4", ir)
    require(count == 1, "negative control requires one caps <= 4 check")
    witness = mismatch(z3, translate(altered))
    require(witness is not None, "negative control missed its counterexample")
    print("mutant caps < 4: SAT", witness)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, AttributeError) as err:
        sys.exit(f"FAIL: {err}")
