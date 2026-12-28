#!/usr/bin/env python3
"""Evaluate the frozen IPC module in Node against an enumerated legal set.

This checks the IR → Wasm → runtime path; regenerate ipc.ll separately when
changing the source. It only works for this relocation-free leaf function.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from aidllvm import emit

SCRIPT = r"""
const bytes = require("node:fs").readFileSync(0);
const mod = new WebAssembly.Module(bytes);
for (const name of ["reloc.CODE", "reloc.DATA"]) {
    if (WebAssembly.Module.customSections(mod, name).length) {
        throw new Error("Unresolved relocations in " + name + ". Link the object first.");
    }
}
const memory = new WebAssembly.Memory({initial: 1});
const {ipc_extra} = new WebAssembly.Instance(mod, {env: {__linear_memory: memory}}).exports;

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


def main():
    node = shutil.which("node")
    if not node:
        raise SystemExit("Install Node.js with WebAssembly i64/BigInt support.")
    ir = (HERE / "ipc.ll").read_text(encoding="utf-8")
    pattern = r"(?m)^(define\s+i64\s+@ipc_extra\(i64\s+%[.\w]+\))\s*\{"
    # Add an export attribute only. The instructions are unchanged.
    ir, count = re.subn(pattern, r'\1 "wasm-export-name"="ipc_extra" {', ir)
    if count != 1:
        raise SystemExit("Expected one definition of i64 @ipc_extra(i64) in ipc.ll")
    obj = emit(ir, "wasm32", "obj", 2)
    subprocess.run([node, "-e", SCRIPT], input=obj, check=True)


if __name__ == "__main__":
    main()
