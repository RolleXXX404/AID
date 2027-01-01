// Consume a generated module and ABI at a separate local site. All offsets are bytes.
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {recordAt, enumCodes} from '../../library/wasm_records.mjs';

const {abi, instantiate} = await import(pathToFileURL(resolve('build/wasm32/module.mjs')));
const bytes = readFileSync('build/wasm32/module.wasm');
assert.equal(createHash('sha256').update(bytes).digest('hex'), abi.sha256);
const memory = new WebAssembly.Memory({initial: 1, maximum: 3});
const api = instantiate(new WebAssembly.Module(bytes), memory);
const spec = JSON.parse(readFileSync('src/port.json'));
const report = JSON.parse(readFileSync('reports/operate.json'));
const state = recordAt(abi, memory, 'Pier', 64);
const commands = enumCodes(abi, spec.actions);
assert.deepEqual(commands, report.actions);
assert.deepEqual([...state.names].reverse(), Object.keys(spec.fields));
const input = readFileSync('reports/inputs.bin');
const output = readFileSync('reports/outputs.bin');
const observed = Buffer.alloc(output.length);
const stride = state.bytes + 3 * 4;
assert.equal(input.length, 4801 * stride);
assert.equal(output.length, input.length);

for (let pos = 0; pos < input.length; pos += stride) {
  if (pos === stride * 700) memory.grow(1);
  const fields = Object.fromEntries(state.names.map((name, i) => [name, input.readUInt32LE(pos + 4*i)]));
  state.write(fields);
  const op = input.readUInt32LE(pos + state.bytes);
  const index = input.readUInt32LE(pos + state.bytes + 4);
  const rc = [api.operate, api.gap, api.blind][index](state.ptr, op);
  const row = state.read();
  for (const [i, name] of state.names.entries()) observed.writeUInt32LE(row[name], pos + i*4);
  observed.writeUInt32LE(rc, pos + state.bytes);
  observed.writeUInt32LE(api.inventory(state.ptr), pos + state.bytes + 4);
  observed.writeUInt32LE(api.pilot(state.ptr), pos + state.bytes + 8);
}
assert.ok(observed.equals(output), 'different field, return status, inventory or pilot');
console.log('PASS Node', input.length / stride, 'rows, ABI names and memory growth,',
  createHash('sha256').update(observed).digest('hex'));
