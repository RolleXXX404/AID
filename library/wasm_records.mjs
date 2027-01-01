// Optional host helpers for an existing AID module.mjs. They do not change the guest.
function check(ok, message) {
  if (!ok) throw new TypeError(message);
}

function metadata(abi) {
  check(abi?.format === 'aid.wasm' && abi.version === 1 &&
    abi.memory?.shared === false && abi.memory?.reserved_bytes === 0 &&
    Array.isArray(abi.records) && Array.isArray(abi.domains), 'Expected AID Wasm ABI v1');
}

function named(items, name) {
  const found = items.filter(item => item.name === name);
  check(typeof name === 'string' && name.length > 0 && found.length === 1,
    'Missing or ambiguous AID declaration');
  return found[0];
}

function decimal(text, type) {
  check(typeof text === 'string' && /^(?:0|[1-9][0-9]{0,19})$/.test(text), 'Invalid decimal code');
  const n = BigInt(text);
  check(type === 'u32' || type === 'u64', 'Expected unsigned representation');
  check(n <= (type === 'u32' ? 0xffffffffn : 0xffffffffffffffffn), 'Code does not fit representation');
  return type === 'u32' ? Number(n) : n;
}

function variants(domain) {
  check((domain.kind === 'enum' || domain.kind === 'error') &&
    Array.isArray(domain.variants) && domain.variants.length > 0, 'Expected enum or error');
  const pairs = new Map(), used = new Set();
  for (const {name, code} of domain.variants) {
    const n = decimal(code, domain.representation);
    check(typeof name === 'string' && name && !pairs.has(name) && !used.has(n), 'Ambiguous variant');
    used.add(n);
    pairs.set(name, n);
  }
  return pairs;
}

export function enumCodes(abi, name) {
  metadata(abi);
  return Object.freeze(Object.fromEntries(variants(named(abi.domains, name))));
}

const scalars = new Map([
  ['u32', [4, 'Uint32', v => Number.isInteger(v) && 0 <= v && v <= 0xffffffff]],
  ['i32', [4, 'Int32', v => Number.isInteger(v) && -0x80000000 <= v && v <= 0x7fffffff]],
  ['u64', [8, 'BigUint64', v => typeof v === 'bigint' && 0n <= v && v <= 0xffffffffffffffffn]],
  ['i64', [8, 'BigInt64', v => typeof v === 'bigint' && -(1n << 63n) <= v && v < (1n << 63n)]],
  ['f32', [4, 'Float32', v => typeof v === 'number' && Object.is(Math.fround(v), v)]],
  ['f64', [8, 'Float64', v => typeof v === 'number']],
]);

function format(abi, type) {
  if (scalars.has(type)) {
    check(!abi.domains.some(d => d.name === type), 'Ambiguous word type');
    return scalars.get(type);
  }
  const d = named(abi.domains, type);
  check(d.representation === 'u32' || d.representation === 'u64', 'Invalid representation');
  const [size, codec, fits] = scalars.get(d.representation);
  if (d.kind === 'value') {
    const lo = decimal(d.minimum, d.representation), hi = decimal(d.maximum, d.representation);
    check(lo <= hi, 'Empty value class');
    return [size, codec, v => fits(v) && lo <= v && v <= hi];
  }
  const allowed = new Set(variants(d).values());
  return [size, codec, v => allowed.has(v)];
}

function layout(abi, record) {
  const {bytes, alignment, fields, zero_padding: padding} = record;
  check([4, 8, 16, 32, 64].includes(alignment) && Number.isInteger(bytes) &&
    bytes > 0 && bytes <= 4096 && bytes % alignment === 0, 'Invalid size or alignment');
  check(Array.isArray(fields) && fields.length > 0 && fields.length <= 64 &&
    Array.isArray(padding) && padding.length <= bytes / 4, 'Invalid record shape');
  const names = new Set();
  let end = 0, pad = 0;
  function gap(until) {
    while (end < until) {
      check(padding[pad]?.offset === end && padding[pad].bytes === 4, 'Invalid padding');
      end += 4;
      ++pad;
    }
  }
  const slots = fields.map(field => {
    const {name, offset, type} = field;
    check(typeof name === 'string' && name && !names.has(name), 'Invalid or duplicate field');
    names.add(name);
    const [size, codec, valid] = format(abi, type);
    check(Number.isInteger(offset) && offset >= end && size === field.bytes &&
      offset + size <= bytes && offset % size === 0 && alignment >= size, 'Invalid field offset or size');
    gap(offset);
    end += size;
    return {name, offset, get: 'get' + codec, set: 'set' + codec, valid};
  });
  gap(bytes);
  check(pad === padding.length, 'Unexpected padding');
  return slots;
}

export function recordAt(abi, memory, name, ptr) {
  metadata(abi);
  check(memory instanceof WebAssembly.Memory && memory.buffer instanceof ArrayBuffer,
    'Expected caller-owned, unshared WebAssembly.Memory');
  const record = named(abi.records, name);
  const fields = layout(abi, record);
  const {bytes, alignment} = record;
  if (!Number.isInteger(ptr) || ptr < 0 || ptr % alignment || ptr + bytes > 2 ** 32 ||
      ptr + bytes > memory.buffer.byteLength) {
    throw new RangeError('Record address outside memory or misaligned');
  }

  // A fresh view after memory.grow avoids access through a detached buffer.
  let view;
  function current() {
    const buffer = memory.buffer;
    if (view?.buffer !== buffer) view = new DataView(buffer, ptr, bytes);
    return view;
  }

  const scratch = new DataView(new ArrayBuffer(bytes));
  const image = new Uint8Array(scratch.buffer);
  let writing = false;
  function write(row) {
    check(!writing && row !== null && typeof row === 'object' && !Array.isArray(row),
      'Expected a record object');
    writing = true;
    try {
      check(Reflect.ownKeys(row).length === fields.length, 'Expected all fields and no extras');
      for (const field of fields) {
        const prop = Object.getOwnPropertyDescriptor(row, field.name);
        check(prop && Object.hasOwn(prop, 'value') && field.valid(prop.value),
          'Invalid or missing field ' + field.name);
        scratch[field.set](field.offset, prop.value, true);
      }
      // Padding stays zero. No destination byte is touched during validation.
      new Uint8Array(current().buffer, ptr, bytes).set(image);
    } finally {
      writing = false;
    }
  }

  function read() {
    const data = current();
    return Object.fromEntries(fields.map(field => {
      const value = data[field.get](field.offset, true);
      check(field.valid(value), 'Invalid guest value in ' + field.name);
      return [field.name, value];
    }));
  }
  return Object.freeze({ptr, bytes, alignment, names: Object.freeze(fields.map(f => f.name)), read, write});
}
