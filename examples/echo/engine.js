// Memory and the clock belong to the host. All pressure updates, including
// the edge condition and the final peak reduction, run inside wave.aid.
const W = 256, H = 160, PITCH = W + 2, SIZE = PITCH * (H + 2);
const MICS = 2 * (W + H), TICKS = 640, ZERO = 1 << 23;
const cell = (x, y) => (y + 1) * PITCH + x + 1;

class Echo {
    constructor(bytes) {
        const memory = new WebAssembly.Memory({initial: 8});
        this.api = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
            env: {__linear_memory: memory}
        }).exports;
        // The two words of Focus are separate from all three planes.
        this.mem = new Uint32Array(memory.buffer);
        this.now = 2;
        this.past = 2 + SIZE;
        this.wall = 2 + 2 * SIZE;
        this.tape = new Uint32Array((TICKS + 1) * MICS);
        this.edge = [];
        this.near = [];
        const pair = (a, b) => { this.edge.push(a); this.near.push(b); };
        for (let x = 0; x < W; x++) pair(cell(x, -1), cell(x, 0));
        for (let y = 0; y < H; y++) pair(cell(W, y), cell(W - 1, y));
        for (let x = W - 1; x >= 0; x--) pair(cell(x, H), cell(x, H - 1));
        for (let y = H - 1; y >= 0; y--) pair(cell(-1, y), cell(0, y));
    }

    layout(scene) {
        const wall = this.mem.subarray(this.wall, this.wall + SIZE);
        wall.fill(0);
        const posts = [[67,40], [99,104], [139,53], [171,117], [206,71]];
        for (let y = 0; y < H; y++) {
            for (let x = 0; x < W; x++) {
                if (scene === 'slits' && x >= 126 && x <= 129 &&
                    Math.abs(y - 48) > 9 && Math.abs(y - 111) > 9) wall[cell(x,y)] = 1;
                if (scene === 'posts' && posts.some(([a,b]) => (x-a)**2 + (y-b)**2 <= 100))
                    wall[cell(x,y)] = 1;
            }
        }
    }

    canPlace(x, y) {
        if (!Number.isInteger(x) || !Number.isInteger(y) ||
            x < 8 || y < 8 || x >= W - 8 || y >= H - 8) return false;
        for (let j = -7; j <= 7; j++) for (let i = -7; i <= 7; i++)
            if (i*i + j*j < 64 && this.mem[this.wall + cell(x+i,y+j)]) return false;
        return true;
    }

    clearField() {
        for (const p of [this.now, this.past]) this.mem.fill(ZERO, p, p + SIZE);
    }

    record(x, y, count = MICS) {
        if (!this.canPlace(x, y)) throw new RangeError('Pulse overlaps the boundary or a wall');
        if (!Number.isInteger(count) || count < 0 || count > MICS) throw new RangeError('Bad microphone count');
        const stride = this.api.spacing(count);
        if (count && !stride) throw new RangeError('Uneven microphone spacing');
        this.stride = stride;
        this.clearField();
        this.active = this.edge.map((_, i) => stride > 0 && i % stride === 0);
        this.tape.fill(ZERO);
        this.tick = 0;
        this.backward = false;
        for (let dy = -7; dy <= 7; dy++) for (let dx = -7; dx <= 7; dx++) {
            const i = cell(x + dx, y + dy);
            const p = this.api.pulse(Math.abs(dx), Math.abs(dy));
            this.mem[this.now + i] = this.mem[this.past + i] = p;
        }
    }

    reverse() {
        if (this.tick !== TICKS || this.backward) throw new Error('Incomplete recording');
        this.clearField();
        this.backward = true;
        for (let k = 0; k < MICS; k++)
            if (this.active[k]) this.mem[this.now + this.edge[k]] = this.tape[TICKS * MICS + k];
    }

    step() {
        const {now, past, wall, mem, backward, api, edge, near, tape, active} = this;
        const t = this.tick + (backward ? -1 : 1);
        if (t < 0 || t > TICKS) throw new RangeError('End of tape');
        for (let y = 0; y < H; y++) for (let x = 0; x < W; x += 32) {
            const i = cell(x, y);
            api.advance(4*(past+i), 4*(now+i-PITCH), 4*(now+i-1), 4*(now+i+PITCH), 4*(wall+i));
        }
        for (let k = 0; k < MICS; k++) {
            const a = edge[k], b = near[k], offset = t * MICS + k;
            const p = backward && active[k] ? tape[offset] :
                api.absorb(mem[now+a], mem[now+b], mem[past+b]);
            mem[past+a] = p;
            if (!backward && active[k]) tape[offset] = p;
        }
        this.now = past;
        this.past = now;
        this.tick = t;
    }

    locate() {
        this.mem[0] = ZERO;
        this.mem[1] = 0;
        for (let y = 0; y < H; y++) for (let x = 0; x < W; x += 4)
            this.api.peak(4 * (this.now + cell(x, y)), (y * W + x) / 4, 0);
        const [pressure, index] = this.mem;
        if (pressure === ZERO) return null;
        return {x: index % W, y: Math.floor(index / W), amplitude: pressure - ZERO};
    }
}

if (typeof module !== 'undefined') module.exports = {Echo, W, H, MICS, TICKS, ZERO, cell};
