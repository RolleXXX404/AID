import {abi, instantiate} from './module.mjs';
import {recordAt, recordsAt, enumCodes, type RecordValue} from './wasm_records.mjs';

const m = new WebAssembly.Memory({initial: 1});
declare const wasm: WebAssembly.Module;
const api = instantiate(wasm, m);
const packet = recordAt(abi, m, 'Packet', 64);
const codes = enumCodes(abi, 'Command');
const exactCommand: 7 = codes.Submit;
const exactStatus: 18446744073709551615n = enumCodes(abi, 'Status').Limit;
const row: RecordValue<typeof abi, 'Packet'> = {
  number: 100n, op: codes.Submit, lane: 4, delta: 0, base: -1n, status: enumCodes(abi, 'Status').Ok,
};
packet.write(row);
const tag: bigint = api.visit(packet.ptr);
const flag: number = packet.read().op;
const word: bigint = packet.read().base;
const sample: number = recordAt(abi, m, 'FloatPair', 128).read().sample;
const packets = recordsAt(abi, m, 'Packet', 128, 80);
const other: typeof packet = packets.at(79);
const current: bigint = other.fields.number;
const projected: typeof row.op = packets.get(0, 'op');
const lastCode: typeof row.status = packet.get('status');
// @ts-expect-error a projection is read-only
other.fields.delta = 1;
// @ts-expect-error no such field
other.fields.missing;
// @ts-expect-error no such field in a record array
packets.get(1, 'missing');
// @ts-expect-error indices are safe integers, not bigint
packets.at(1n);
// @ts-expect-error 64-bit fields return bigint
const wrongWidth: number = packets.get(2,'base');
// @ts-expect-error 32-bit fields return number
const wrongType: bigint = packet.get('lane');
// @ts-expect-error a raw word does not authorize an address domain
recordsAt(abi, m, 'Key', 64, 2);
// @ts-expect-error a 64-bit AID word needs bigint
packet.write({...row, number: 1});
// @ts-expect-error a 32-bit AID word needs number
packet.write({...row, lane: 4n});
// @ts-expect-error a complete record is required
packet.write({op: 7});
// @ts-expect-error no such field
packet.read().unused;
// @ts-expect-error no such record
recordAt(abi, m, 'NotAPacket', 256);
// @ts-expect-error no such named variant
codes.Confirm;
// @ts-expect-error value classes are not enums
enumCodes(abi, 'Lane');
// @ts-expect-error enumerations are read-only
codes.Hold = 1;
// @ts-expect-error a raw number outside Command is not a Command
packet.write({...row, op: 2});
// @ts-expect-error a 64-bit error code must still be a variant of Status
packet.write({...row, status: 1n});
// @ts-expect-error a host integer cannot authorize a typed guest address
recordAt(abi, m, 'Key', 64);
