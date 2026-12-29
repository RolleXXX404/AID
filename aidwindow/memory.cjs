'use strict';
// A single-threaded module. Offsets count bytes, lengths and pitches count words.
// No caller-supplied pointers or unchecked arithmetic reach an exported kernel.
function natural(value) {
    if (!Number.isSafeInteger(value) || value < 0 || value > 0xffffffff)
        throw new RangeError('expected an unsigned 32-bit integer');
    return value;
}

function view(input, spec, memory, first) {
    const bytes = spec.bits / 8;
    const start = natural(input.offset);
    const length = natural(input.words);
    const end = start + length * bytes;
    if (start < first || start % bytes || length > Math.floor(0x7fffffff / bytes)
            || end > memory.buffer.byteLength || length < spec.count)
        throw new RangeError('invalid extent or alignment');
    if (!spec.rows) return {start, end, pointer: start, edit: spec.edit};
    const width = natural(input.width), height = natural(input.height);
    const pitch = natural(input.pitch), x = natural(input.x), y = natural(input.y);
    if (width < spec.columns || height < spec.rows || pitch < width
            || pitch > spec.max_pitch || x > width - spec.columns || y > height - spec.rows
            || length < width || height - 1 > Math.floor((length - width) / pitch))
        throw new RangeError('invalid window geometry');
    // Products now fit within the already validated word count.
    const pointer = start + bytes * (y * pitch + x);
    const last = pointer + bytes * ((spec.rows - 1) * pitch + spec.columns);
    if (last > end) throw new RangeError('last row outside surface');
    return {start, end, pointer, pitch, edit: false, bytes,
            maxX: width - spec.columns, maxY: height - spec.rows};
}

function bind(instance, procedures) {
    const {memory, __heap_base} = instance.exports;
    if (!(memory instanceof WebAssembly.Memory) || !(memory.buffer instanceof ArrayBuffer))
        throw new TypeError('expected unshared Wasm memory');
    const first = natural(__heap_base.value);
    const result = Object.create(null);
    for (const [name, proc] of Object.entries(procedures)) {
        const invoke = instance.exports[proc.symbol];
        if (typeof invoke !== 'function') throw new TypeError('missing kernel');
        function prepare(args, grid) {
            if (args.length !== proc.params.length) throw new TypeError('wrong argument count');
            const pointers = [], pitches = [], ranges = [], windows = [];
            for (let k = 0; k < args.length; ++k) {
                const spec = proc.params[k], arg = args[k];
                if (spec.kind === 'int') {
                    if (spec.bits === 32) natural(arg);
                    else if (typeof arg !== 'bigint' || BigInt.asUintN(64, arg) !== arg)
                        throw new RangeError('expected an unsigned 64-bit integer');
                    pointers.push(arg);
                    continue;
                }
                const row = view(arg, spec, memory, first);
                for (const other of ranges)
                    if ((row.edit || other.edit) && row.start < other.end && other.start < row.end)
                        throw new RangeError('overlapping exclusive memory');
                ranges.push(row);
                pointers.push(row.pointer);
                if (spec.rows) {
                    if (grid && row.pointer !== row.start)
                        throw new RangeError('a prepared grid starts at the surface origin');
                    pitches.push(row.pitch);
                    if (grid) windows.push({index: k, ...row});
                }
            }
            pointers.push(...pitches);
            return {pointers, windows};
        }
        function run(pointers) {
            const value = Reflect.apply(invoke, undefined, pointers);
            return proc.status === 32 ? value >>> 0 : BigInt.asUintN(64, value);
        }
        const call = (...args) => run(prepare(args, false).pointers);
        // One checked snapshot for a sequence of calls on the same buffers.
        // Unshared linear memory may grow but it cannot shrink. Capture only
        // primitive coordinates and offsets. Never consult descriptors again.
        call.grid = (...args) => {
            const {pointers, windows} = prepare(args, true);
            const maxX = Math.min(...windows.map(w => w.maxX));
            const maxY = Math.min(...windows.map(w => w.maxY));
            return (x, y) => {
                if (natural(x) > maxX || natural(y) > maxY)
                    throw new RangeError('window outside prepared grid');
                for (let k=0; k<windows.length; ++k) {
                    const w=windows[k];
                    pointers[w.index]=w.start+w.bytes*(y*w.pitch+x);
                }
                return run(pointers);
            };
        };
        result[name] = Object.freeze(call);
    }
    return Object.freeze(result);
}
