import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {abi, instantiate} from './module.mjs';
import {recordAt, recordsAt, enumCodes} from './wasm_records.mjs';

const memory = new WebAssembly.Memory({initial: 1, maximum: 3});
const code = new WebAssembly.Module(readFileSync('module.wasm'));
const api = instantiate(code, memory);
const command = enumCodes(abi, 'Command'), status = enumCodes(abi, 'Status');
const limit = 2n ** 64n - 1n;
assert.deepEqual(command, {Hold: 0, Submit: 7, Last: 4294967295});
assert.deepEqual(status, {Ok: 0n, Limit: limit});
assert.throws(() => { command.Submit = 1; }, TypeError);

const packet = recordAt(abi, memory, 'Packet', 64);
const exact = {number: limit, op: command.Last, lane: 4, delta: -(2 ** 31), base: -(2n ** 63n), status: limit};
assert.equal(packet.bytes, 64);
assert.equal(packet.alignment, 32);
assert.deepEqual(packet.names, Object.keys(exact));
new Uint8Array(memory.buffer).fill(0xa5);
packet.write(exact);
assert.deepEqual(packet.read(), exact);
assert.equal(packet.fields.number, limit);
assert.equal(packet.get('op'), command.Last);
assert.deepEqual(Object.keys(packet.fields), packet.names);
assert.equal(Object.getPrototypeOf(packet.fields), null);
assert.throws(() => { packet.fields.delta = 2; }, TypeError);
assert.throws(() => packet.get('constructor'), TypeError);
const raw = new DataView(memory.buffer);
assert.equal(raw.getUint8(63), 0xa5);
assert.equal(raw.getUint8(128), 0xa5);
for (const n of [8, 24, 28, 40, 44, 56, 60]) assert.equal(raw.getUint32(64+n, true), 0);
assert.equal(raw.getBigUint64(64, true), limit);
assert.equal(raw.getUint32(76, true), 0xffffffff);
assert.equal(raw.getInt32(84, true), -2147483648);
assert.equal(raw.getBigInt64(96, true), exact.base);
assert.equal(raw.getBigUint64(112, true), limit);
assert.equal(BigInt.asUintN(64, api.visit(packet.ptr)), limit);
assert.deepEqual(packet.read(), {...exact, number: 0n});
let badRows = 0;
const invalid = row => {
  const snapshot = new Uint8Array(memory.buffer).slice();
  assert.throws(() => packet.write(row), TypeError);
  assert.deepEqual(new Uint8Array(memory.buffer), snapshot);
  ++badRows;
};
for (const patch of [
  {number: -1n}, {number: 1}, {number: limit+1n}, {op: 2}, {op: '7'}, {op: true},
  {op: 7n}, {op: 1.5}, {lane: 0}, {lane: 5}, {delta: 2 ** 31}, {delta: -(2 ** 31)-1},
  {base: -1n-(2n**63n)}, {base: 2n ** 63n}, {status: 1n}, {status: 0}, {extra: 1},
]) invalid({...exact,...patch});
for (const key of packet.names) {
  const incomplete = {...exact};
  delete incomplete[key];
  invalid(incomplete);
}
let hits = 0;
invalid({...exact, get status() { ++hits; return 0n; }});
assert.equal(hits, 0);
invalid(null);
invalid([]);
invalid({...exact, [Symbol('extra')]: 2});
packet.write({...exact, number: 9007199254740993n});
raw.setUint32(76, 8, true);
assert.throws(() => packet.read(), TypeError);
assert.throws(() => packet.fields.op, TypeError);
assert.throws(() => packet.get('op'), TypeError);
assert.equal(packet.fields.number, 9007199254740993n);
raw.setUint32(76, 7, true);
memory.grow(1);
assert.equal(packet.read().number, 9007199254740993n);
assert.equal(api.visit(packet.ptr), 9007199254740993n);
assert.equal(packet.fields.number, 9007199254740994n);
assert.equal(packet.read().number, 9007199254740994n);
packet.write(exact);
assert.deepEqual(packet.read(), exact);

const pair = recordAt(abi, memory, 'Pair', 2*65536-24);
pair.write({tail: 5, big: 0xffffeeeeaaaaffffn, small: 8});
assert.deepEqual(pair.read(), {small: 8, big: 0xffffeeeeaaaaffffn, tail: 5});
const floating = recordAt(abi, memory, 'FloatPair', 128);
for (const scale of [0, -0, 0.25, Infinity, NaN, -Infinity, 2 ** -149]) {
  const sample = scale === 0 ? -0 : scale;
  floating.write({scale, sample});
  assert.deepEqual(floating.read(), {scale, sample});
  assert.ok(Object.is(floating.fields.scale, scale));
  assert.ok(Object.is(floating.get('sample'), sample));
  assert.ok(Object.is(api.sample(floating.ptr), sample));
}
assert.throws(() => floating.write({scale: 0.1, sample: 0.25}), TypeError);
for (const p of [-64, 1, 16, 0.5, 0xffffffff, 2 ** 32, '64', 1n, NaN, Infinity, 2*65536-32]) {
  assert.throws(() => recordAt(abi, memory, 'Packet', p), RangeError);
}
for (const name of ['Key', 'missing', 'Command']) {
  assert.throws(() => recordAt(abi, memory, name, 32), TypeError);
}
for (const name of ['Lane', 'Handle', 'missing']) assert.throws(() => enumCodes(abi, name), TypeError);
const foreign = new WebAssembly.Memory({initial: 1, maximum: 2, shared: true});
assert.throws(() => recordAt(abi, foreign, 'Packet', 64), TypeError);
assert.throws(() => recordsAt(abi, foreign, 'Packet', 64, 2), TypeError);
const tableMemory = new WebAssembly.Memory({initial: 1, maximum: 3});
const first = 65536 - 3*64;
const table = recordsAt(abi, tableMemory, 'Packet', first, 3);
assert.equal(table.length, 3);
assert.equal(table.stride, 64);
assert.equal(table.bytes, 192);
assert.equal(table.alignment, 32);
assert.deepEqual(table.names, packet.names);
assert.ok(Object.isFrozen(table) && Object.isFrozen(table.names));
const second = table.at(1);
const projection = second.fields;
assert.ok(Object.isFrozen(second) && Object.isFrozen(projection));
assert.equal(second.ptr, first + 64);
for (let i=0; i<3; ++i) {
  const p = table.at(i);
  const expected = {...exact, number: limit-BigInt(i), delta: -i-1};
  p.write(expected);
  assert.deepEqual(p.read(), expected);
  for (const key of table.names) {
    assert.equal(p.fields[key], expected[key]);
    assert.equal(p.get(key), expected[key]);
    assert.equal(table.get(i, key), expected[key]);
  }
}
assert.throws(() => table.get(0, 'missing'), TypeError);
for (const index of [-1, 3, 0.1, NaN, Infinity, '0', 0n, 2**32, 2**53]) {
  assert.throws(() => table.at(index), RangeError);
  assert.throws(() => table.get(index,'number'), RangeError);
}
for (const length of [-1, 0, 4, 1.5, '1', 1n, Infinity, NaN, 2**32, Number.MAX_SAFE_INTEGER]) {
  assert.throws(() => recordsAt(abi, tableMemory, 'Packet', first, length), RangeError);
}
for (const ptr of [-64, 1, 32.5, '32', 2**32-32, Number.MAX_SAFE_INTEGER]) {
  assert.throws(() => recordsAt(abi, tableMemory, 'Packet', ptr, 2), RangeError);
}
const original = new Uint8Array(tableMemory.buffer).slice();
assert.throws(() => table.at(2).write({...exact, status: 1n}), TypeError);
assert.throws(() => table.at(0).write(new Proxy(exact, {
  ownKeys() { second.write(exact); return Reflect.ownKeys(exact); },
})), TypeError);
assert.deepEqual(new Uint8Array(tableMemory.buffer), original);
tableMemory.grow(1);
assert.equal(projection.delta, -2);
const guest = instantiate(code, tableMemory);
assert.equal(guest.visit(second.ptr), -2n);
assert.equal(projection.number, limit);
assert.equal(table.get(1,'number'), limit);
assert.equal(table.get(2,'number'), limit-2n);
assert.equal(table.get(0,'number'), limit);
assert.throws(() => table.at(3), RangeError);
const alternate = structuredClone(abi);
alternate.records.find(r => r.name==='Packet').fields[0].name='__proto__';
const tricky = recordsAt(alternate, tableMemory, 'Packet', first, 3);
assert.equal(tricky.get(0, '__proto__'), limit);
assert.equal(tricky.at(0).fields.__proto__, limit);
assert.equal(Object.getPrototypeOf(tricky.at(0).fields), null);
console.log('PASS projected reads of scalar and nominal fields, three padded rows, reentry and growth');
let badShapes = 0;
for (const damage of [
  (_, __, a) => a.version = true,
  (_, __, a) => a.memory.shared = true,
  (_, __, a) => a.memory.reserved_bytes = 8,
  (p, _, a) => a.records.push(p),
  p => p.bytes = 63,
  p => p.alignment = 2,
  p => p.fields[2].name = 'op',
  p => delete p.fields[1],
  p => p.fields[1].offset = 0,
  p => p.fields[2].bytes = 8,
  p => p.fields[4].offset = 36,
  p => p.fields[5].offset = 64,
  p => p.zero_padding.pop(),
  p => p.zero_padding.push({offset: 64, bytes: 4}),
  p => p.zero_padding[0].offset = 0,
  (_, c) => c.variants[1].code = '0',
  (_, c) => c.variants[2].code = '4294967296',
  (_, c) => c.variants[1].name = 'Hold',
  (_, c) => c.variants[1].code = '0x7',
  (_, c) => c.variants[1].code = 7,
  (_, c) => c.representation = 'u64',
  (_, c, a) => a.domains.push(c),
  (_, __, a) => a.domains.find(x => x.name === 'Lane').minimum = '5',
]) {
  const copy = structuredClone(abi);
  damage(copy.records.find(r => r.name === 'Packet'), copy.domains.find(t => t.name === 'Command'), copy);
  assert.throws(() => recordAt(copy, memory, 'Packet', 64), TypeError);
  assert.throws(() => recordsAt(copy, memory, 'Packet', 64, 3), TypeError);
  ++badShapes;
}
console.log('PASS Wasm host layout, scalar limits, memory growth,', badRows,
  'rejected writes preserved bytes,',badShapes,'bad layouts rejected');
