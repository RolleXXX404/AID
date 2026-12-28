#!/usr/bin/env python3
"""Evaluate the frozen IPC decoder and the wire example in Node.

This checks the IR → Wasm → runtime path; regenerate ipc.ll separately when
changing the source. Only relocation-free examples can run without a linker.
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from aidllvm import emit
from check import compile_source
from abi import describe
from verification.frontend import checked_ir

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


RECORD_SCRIPT = r"""
const bytes = require("node:fs").readFileSync(0);
const mod = new WebAssembly.Module(bytes);
for (const name of ["reloc.CODE", "reloc.DATA"]) {
    if (WebAssembly.Module.customSections(mod, name).length) throw new Error("Unresolved record relocation");
}
const imported = new WebAssembly.Memory({initial: 1});
const guest = new WebAssembly.Instance(mod, {env: {__linear_memory: imported}}).exports;
const memory = guest.memory || imported;
const data = new DataView(memory.buffer);
const words = [0n, 1n, 0xffffffffn, 1n<<32n, 1n<<63n, (1n<<64n)-1n];
let n = 0;
const seen = new Set();
for (const ptr of [64, data.byteLength-24]) {
    const row = new Uint8Array(memory.buffer, ptr, 24);
    for (const length of words) for (const limit of words) {
        for (const flags of [0,255,256,0xffffffff]) {
            for (const kind of [7,9]) for (const expected of [7,9]) {
                row.fill(0xa5);
                data.setUint32(ptr,kind,true);
                data.setBigUint64(ptr+8,length,true);
                data.setUint32(ptr+16,flags,true);
                const snapshot = row.slice();
                const status = guest.inspect_packet(ptr,limit,expected);
                const want = length > limit ? 1 : flags > 255 ? 2 : kind !== expected ? 3 : 0;
                if (status !== want || !snapshot.every((x,i) => x===row[i])) {
                    throw new Error("wrong wasm32 status or modified input");
                }
                seen.add(status);
                ++n;
            }
        }
    }
}
if (n !== 1152 || seen.size !== 4) throw new Error("incomplete typed wasm32 corpus");
console.log("PASS wasm32 O2 record: " + n + " calls, four typed outcomes, unchanged bytes");
"""


def record_ir(rust):
    source = (HERE / 'protocol_wasm.aid').read_text(encoding='ascii')
    module = compile_source(source,'wasm32')
    abi = describe(module)
    record, = abi['records']
    if (abi['target']['pointer_bits'] != 32 or abi['version'] != 2 or record['bytes'] != 24
            or [f['offset'] for f in record['fields']] != [0,8,16]):
        raise ValueError('wasm32 record layout drift')
    return checked_ir(source,module,rust)


def exported(ir, *names):
    for name in names:
        pattern = rf"(?m)^(define i(?:32|64) @{name}\([^)]*\)) \{{"
        ir, count = re.subn(pattern, rf'\1 "wasm-export-name"="{name}" {{', ir)
        if count != 1:
            raise ValueError(f"Expected one integer definition of @{name}")
    return emit(ir, "wasm32", "obj", 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust',action='store_true')
    args = parser.parse_args()
    node = shutil.which("node")
    if not node:
        raise SystemExit("Install Node.js with WebAssembly i64/BigInt support.")
    ir = (HERE / "ipc.ll").read_text(encoding="utf-8")
    obj = exported(ir, "ipc_extra")
    subprocess.run([node, "-e", SCRIPT], input=obj, check=True)
    source = (HERE.parent / "examples/wire/msg_info.aid").read_text(encoding="utf-8")
    wire = exported(compile_source(source, "wasm32").ir, "ipc_extra", "ipc_encode")
    subprocess.run([node, "-e", WIRE_SCRIPT], input=wire, check=True)
    packet = exported(record_ir(args.rust), "inspect_packet")
    subprocess.run([node, "-e", RECORD_SCRIPT], input=packet, check=True)


if __name__ == "__main__":
    main()
