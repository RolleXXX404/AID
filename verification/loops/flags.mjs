// Direct calls through the published, unwrapped Wasm exports.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const lengths = [...Array.from({length: 34}, (_, i) => i), 0x80000000, 0xffffffff];
assert(process.argv.length > 2);
for (const dir of process.argv.slice(2)) {
    const {abi, instantiate} = await import(pathToFileURL(dir + '/module.mjs'));
    const memory = new WebAssembly.Memory({initial: 1});
    const code = new WebAssembly.Module(readFileSync(dir + '/module.wasm'));
    const api = instantiate(code, memory);
    const ptr = 512;
    const words = new Uint32Array(memory.buffer, ptr, 32);
    const bytes = new Uint8Array(memory.buffer);
    bytes.fill(0xa5);
    assert.equal(abi.exports.length, 5);
    let rows = 0;
    for (let seed = 0; seed < 256; seed++) {
        const input = Array.from({length: 32}, (_, i) =>
            (i * 19 + seed * 3) % 17 === 0 ? 1 : (seed + 5 * i) % 19 === 0 ? 0xffffffff : 0);
        words.set(input);
        for (const n of lengths) {
            const prefix = input.slice(0, n);
            const present = prefix.some(x => x !== 0);
            const ones = prefix.filter(x => x === 1).length;
            for (const b of [0, 1]) {
                assert.equal(api.any(ptr, n, b), Number(n <= 32 && b === 1 && present));
                assert.equal(api.parity(ptr, n, b), Number(n <= 32 && (ones + b) % 2 === 1));
                assert.equal(api.toggles(n, b), n < 31 ? b : 1 - b);
                assert.equal(api.done(n, b), Number(b === 0 && n < 11));
                assert.equal(api.advanced(b, n), Math.floor((Math.min(n, 17) + b) / 2));
                rows++;
            }
        }
        assert.deepEqual([...words], input);
    }
    assert.equal(rows, 18432);
    assert(bytes.subarray(0, ptr).every(b => b === 0xa5));
    assert(bytes.subarray(ptr + words.byteLength).every(b => b === 0xa5));
}
