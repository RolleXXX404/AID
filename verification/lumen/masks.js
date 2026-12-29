// Check exact masks, then measure the same JS to Wasm call used by the compositor.
'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');

const {groups, rounds, calls} = JSON.parse(fs.readFileSync(0, 'utf8'));
const memory = new WebAssembly.Memory({initial: 1});
const words = new Uint32Array(memory.buffer);
const cases = groups.map(group => group.map(path => {
    const mod = new WebAssembly.Module(fs.readFileSync(path));
    const {diff16, flat16} = new WebAssembly.Instance(mod, {env: {__linear_memory: memory}}).exports;
    return {fn: diff16 || flat16, pair: Boolean(diff16)};
}));
let seed = 42;
function next() {
    seed ^= seed << 13;
    seed ^= seed >>> 17;
    seed ^= seed << 5;
    return seed >>> 0;
}
function prepare(offset, color, index) {
    words.fill(color, offset, offset + 16);
    if (index % 4 === 1) {
        const bit = (index >>> 2) % 512;
        words[offset + (bit >>> 5)] ^= 1 << (bit & 31);
    }
    if (index % 4 === 2) {
        for (let lane = 0; lane < 16; ++lane) words[offset + lane] = next();
    }
    if (index % 4 === 3) {
        const mask = next();
        for (let lane = 0; lane < 16; ++lane) words[offset + lane] ^= next() & mask;
    }
    let result = 0;
    for (let i = 0; i < 16; i++) result |= words[offset + i] ^ color;
    return result;
}

const all = cases.flat();
const count = 8192;
for (let i = 0; i < count; ++i) {
    // All four legal alignments within a v128, plus a view ending exactly at 64 KiB.
    const start = i % 5 === 4 ? words.length - 16 : i % 5;
    const color = next();
    const answer = prepare(start, color, i);
    words.fill(color, 32, 48);
    const input = words.slice(start, start + 16);
    for (const {fn, pair} of all) {
        assert.equal(fn(start * 4, pair ? 128 : color), answer);
    }
    assert.deepEqual(words.subarray(start, start + 16), input);
    for (let j = 32; j < 48; ++j) assert.equal(words[j], color);
}

// Keep both parameter vectors outside the timed interval. The paired test
// deliberately excludes the cost of constructing the second view.
const colors = new Uint32Array(256);
const offsets = new Uint32Array(256);
let total = 0;
for (let i = 0; i < 256; i++) {
    colors[i] = next();
    offsets[i] = i * 128 + 64;
    words.fill(colors[i], i * 32 + 16, i * 32 + 32);
    total += prepare(i * 32, colors[i], i);
}
assert.equal(calls % 256, 0);
const gold = Math.imul(total, calls / 256);
function measure({fn, pair}) {
    const args = pair ? offsets : colors;
    let sum = 0;
    const start = process.hrtime.bigint();
    for (let i = 0; i < calls; i++) {
        const j = i & 255;
        sum = (sum + fn(j * 128, args[j])) | 0;
    }
    const ns = Number(process.hrtime.bigint() - start);
    assert.equal(sum, gold);
    return ns;
}
const raw = cases.map(group => group.map(() => []));
const warmup = 4;
for (let r = -warmup; r < rounds; ++r) {
    for (let i = 0; i < cases.length; i++) {
        const g = (i + r + cases.length) % cases.length;
        const n = cases[g].length;
        for (let j = 0; j < n; j++) {
            // Complete rotations in both directions in each block of 2*n rounds.
            const v = (r + 3*n + (Math.floor(r/n) % 2 ? -j : j)) % n;
            const ns = measure(cases[g][v]);
            if (r >= 0) raw[g][v].push(ns);
        }
    }
}
process.stdout.write(JSON.stringify({version: process.version, v8: process.versions.v8, warmup,
    rounds, calls, gold, inputs: count, modules: all.length, raw}));
