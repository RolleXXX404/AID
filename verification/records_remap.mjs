// Deliberately keep the program and expected outcomes independent of numeric tags.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {recordAt, enumCodes} from '../library/wasm_records.mjs';

const rows = JSON.parse(readFileSync('tickets.json'));
const bindings = [];
for (const name of ['original','permuted']) {
  const {abi, instantiate} = await import(pathToFileURL(resolve(name, 'module.mjs')));
  const memory = new WebAssembly.Memory({initial: 1});
  const api = instantiate(new WebAssembly.Module(readFileSync(resolve(name, 'module.wasm'))), memory);
  const state = recordAt(abi, memory, 'Mailbox', 64);
  const actions = enumCodes(abi, 'Command');
  bindings.push({state, actions, memory, api});
  for (const {before, action, step, expected} of rows) {
    state.write(before);
    assert.equal(api[step](state.ptr, actions[action]), expected.result);
    assert.deepEqual(state.read(), expected.objects.s);
  }
}
const [a, b] = bindings;
for (const label of Object.keys(a.actions)) assert.notEqual(a.actions[label], b.actions[label]);
for (const key of a.state.names) assert.notEqual(a.state.names.indexOf(key), b.state.names.indexOf(key));
const start = {head: 1, delayed: 0, paid: 0};
a.state.write(start);
b.state.write(start);
assert.equal(a.api.deliver(a.state.ptr, a.actions.Delay), 0);
assert.equal(b.api.deliver(b.state.ptr, a.actions.Delay), 0);
assert.notDeepEqual(a.state.read(), b.state.read());
a.state.write(start);
new Uint8Array(b.memory.buffer, b.state.ptr, b.state.bytes)
  .set(new Uint8Array(a.memory.buffer, a.state.ptr, a.state.bytes));
assert.notDeepEqual(b.state.read(), start);
console.log('PASS', rows.length, 'transitions on each ABI, all tags and offsets changed, two stale controls detected');
