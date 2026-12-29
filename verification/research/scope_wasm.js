// Optional AID Scope O3 link test. Each instance gets a fresh two-page memory.
'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const files = process.argv.slice(2);
assert.equal(files.length, 3, 'expected O0 reference, O3 and overlap control');
const [reference, linked, overlap] = files.map(file => new WebAssembly.Module(fs.readFileSync(file)));

function load(module, memory = new WebAssembly.Memory({initial: 2, maximum: 2})) {
    const bytes = new Uint8Array(memory.buffer);
    bytes.fill(0xa5);
    const instance = new WebAssembly.Instance(module, {env: {__linear_memory: memory}});
    return {f: instance.exports, bytes};
}

assert.deepEqual(WebAssembly.Module.imports(linked), [
    {module: 'env', name: '__linear_memory', kind: 'memory'},
]);
assert.deepEqual(WebAssembly.Module.exports(linked).map(x => x.name).sort(),
                 ['arity', 'layout_ok', 'locate', 'row_ok', 'valid_window']);
const a = load(linked), b = load(reference), control = load(overlap);
const untouched = bytes => bytes.every(v => v === 0xa5);
assert(untouched(a.bytes.subarray(0, 65536)));
assert(untouched(a.bytes.subarray(65616)));
assert(a.bytes.subarray(65536, 65616).every(v => v !== 0xa5));
assert(!untouched(control.bytes.subarray(4096, 4160)));
for (const options of [{initial: 1, maximum: 2}, {initial: 2}]) {
    assert.throws(() => load(linked, new WebAssembly.Memory(options)), WebAssembly.LinkError);
}
console.log('PASS memory env.__linear_memory [2,2] pages, 5 exports, DATA [65536,65616), incompatible memories rejected, collision control at 4096 detected');

let comparisons = 0;
function check(name, ...args) {
    comparisons++;
    const actual = a.f[name](...args);
    assert.equal(actual, b.f[name](...args));
    return actual;
}

const arity = [0, 3, 1, 3, 3, 4, 2, 2, 2, 3, 3];
for (let i = 0; i < 65536; i++) {
    assert.equal(check('arity', BigInt(i)), BigInt(arity[i] ?? 0));
}
for (const i of [1n << 32n, 1n << 63n, (1n << 64n) - 1n]) {
    assert.equal(check('arity', i), 0n);
}

const expected = a.bytes.slice();
let seed = 0xc0ffee;
function rand(n) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed % n;
}

for (let i = 0; i < 25000; i++) {
    const slots = BigInt(2 ** (3 + rand(9))), count = BigInt(rand(130));
    const cpu = BigInt(rand(Number(count) + 1));
    const seq = BigInt(rand(0xffffffff)) + (rand(2) === 0 ? 0n : 1n << 32n);
    const header = [0x4543415254444941n, 0x4000000001n, (slots << 32n) | count, 24000000n, 8192n, 64n * slots];
    const len = 8192n + count * slots * 64n;
    if (i % 2) header[rand(6)] ^= 1n;
    // The second address puts the last input byte immediately before .rodata.
    const pos = i % 2 ? 4096 : 65488;
    for (const buf of [a.bytes, b.bytes, expected]) {
        new BigUint64Array(buf.buffer, pos, 6).set(header);
    }
    check('layout_ok', pos, len - BigInt(rand(2)));
    check('locate', cpu, count, slots, seq, len - BigInt(rand(128)));
    const tag = ((seq & 0xffffffffn) << 32n) | (BigInt(rand(9)) << 24n) | (cpu << 16n) | BigInt(rand(14));
    check('row_ok', tag, i % 2 ? tag : tag ^ 4n, cpu, seq);
    check('valid_window', seq, BigInt.asUintN(64, seq + BigInt(rand(1027)) - 1n),
          BigInt(rand(1027)), BigInt(rand(3)), i % 2 ? seq : 0n);
    assert.deepEqual(a.bytes.subarray(pos, pos + 48), expected.subarray(pos, pos + 48));
}
assert.deepEqual(a.bytes, expected);
assert.deepEqual(b.bytes.subarray(0, 65536), expected.subarray(0, 65536));
console.log('PASS', comparisons, 'O0/O3 comparisons, 65539 independent arity results, 2nd page and input unchanged');
