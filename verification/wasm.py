#!/usr/bin/env python3
"""Evaluate the frozen IPC decoder and the wire example in Node.

This checks the IR → Wasm → runtime path; regenerate ipc.ll separately when
changing the source. Only relocation-free examples can run without a linker.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from aidllvm import emit
from check import compile_source

SCRIPT = r"""
const bytes = require("node:fs").readFileSync(0);
const mod = new WebAssembly.Module(bytes);
for (const name of ["reloc.CODE", "reloc.DATA"]) {
    if (WebAssembly.Module.customSections(mod, name).length) {
        throw new Error("Unresolved relocations in " + name + ". Link the object first.");
    }
}
const memory = new WebAssembly.Memory({initial: 1});
const {ipc_extra, ipc_encode} = new WebAssembly.Instance(mod, {env: {__linear_memory: memory}}).exports;

// Build a set of legal encodings, independent of the decoder's bit extraction.
// Each permitted cap count (0..4) permits respectively 8, 7, 6, 5 or 4 word counts.
const expected = new Int16Array(65536).fill(-1);
for (const [caps, choices] of [8, 7, 6, 5, 4].entries()) {
    for (let words = 0; words < choices; ++words) {
        const base = 16 * caps + words;
        expected[base] = 0;
        for (let count = 1; count <= 256; ++count) {
            expected[32768 + 128 * (count - 1) + base] = count;
        }
    }
}

let invalid = 0, short = 0, extended = 0;
for (let control = 0; control < expected.length; ++control) {
    const x8 = BigInt(control) << 16n;
    const actual = ipc_extra(x8);  // WebAssembly i64 → signed BigInt, all ones = -1n
    if (actual !== BigInt(expected[control])) {
        throw new Error("x8=0x" + x8.toString(16) + " expected=" + expected[control] +
                        " got=" + actual);
    }
    if (actual === -1n) ++invalid;
    else if (actual === 0n) ++short;
    else ++extended;
}
console.log("PASS wasm32 O2 ipc_extra, bits 16..31: " + expected.length +
            " cases; invalid=" + invalid + ", short=" + short + ", extended=" + extended);
"""

WIRE_SCRIPT = SCRIPT + r"""
let encoded = 0;
for (let ctl = 0; ctl < expected.length; ++ctl) {
    if (expected[ctl] < 0) continue;
    for (const [nr, label] of [[0n, 0n], [65535n, 0xffffffffn]]) {
        const x8 = ipc_encode(nr, label, BigInt(ctl & 15), BigInt((ctl >> 4) & 7), BigInt(expected[ctl]));
        const word = (label << 32n) | (BigInt(ctl) << 16n) | nr;
        if (BigInt.asUintN(64, x8) !== word || ipc_extra(x8) !== BigInt(expected[ctl])) {
            throw new Error("wire roundtrip failed, control=" + ctl);
        }
        ++encoded;
    }
}
const invalidInputs = [
    [65536n,0n,0n,0n,0n], [0n,1n<<32n,0n,0n,0n], [0n,0n,8n,0n,0n],
    [0n,0n,0n,5n,0n], [0n,0n,4n,4n,0n], [0n,0n,0n,0n,257n],
];
for (const args of invalidInputs) {
    if (ipc_encode(...args) !== -1n) throw new Error("accepted invalid wire inputs: " + args);
}
if (encoded !== 15420) throw new Error("incomplete wire corpus");
console.log("PASS wasm32 O2 wire: " + encoded + " roundtrips, " + invalidInputs.length + " rejections");
"""


def exported(ir, *names):
    for name in names:
        pattern = rf"(?m)^(define i64 @{name}\([^)]*\)) \{{"
        ir, count = re.subn(pattern, rf'\1 "wasm-export-name"="{name}" {{', ir)
        if count != 1:
            raise ValueError(f"Expected one definition of i64 @{name}")
    return emit(ir, "wasm32", "obj", 2)


def main():
    node = shutil.which("node")
    if not node:
        raise SystemExit("Install Node.js with WebAssembly i64/BigInt support.")
    ir = (HERE / "ipc.ll").read_text(encoding="utf-8")
    obj = exported(ir, "ipc_extra")
    subprocess.run([node, "-e", SCRIPT], input=obj, check=True)
    source = (HERE.parent / "examples/wire/msg_info.aid").read_text(encoding="utf-8")
    wire = exported(compile_source(source, "wasm32").ir, "ipc_extra", "ipc_encode")
    subprocess.run([node, "-e", WIRE_SCRIPT], input=wire, check=True)


if __name__ == "__main__":
    main()
