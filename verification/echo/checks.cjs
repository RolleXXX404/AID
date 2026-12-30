const assert = require('node:assert/strict');
const {spawnSync} = require('node:child_process');
const {readFileSync} = require('node:fs');
const {Echo, W, H, TICKS, ZERO} = require('../../examples/echo/engine.js');
const bytes = readFileSync(process.argv[2]);
const size = (W + 2) * (H + 2);

function native(lab) {
    const input = Buffer.concat([
        Buffer.from(lab.mem.buffer, lab.wall * 4, size * 4),
        Buffer.from(lab.active.map(Number)), Buffer.from(lab.tape.buffer)
    ]);
    const result = spawnSync(process.argv[3], [], {input, timeout: 10000});
    assert.equal(result.status, 0, String(result.error || result.stderr));
    return result.stdout;
}

function replay(lab) {
    const expected = native(lab);
    lab.reverse();
    while (lab.tick) lab.step();
    const found = lab.locate();
    const actual = Buffer.concat([Buffer.from(lab.mem.buffer, 0, 8),
                                  Buffer.from(lab.mem.buffer, lab.now * 4, size * 4)]);
    assert.equal(actual.compare(expected), 0, 'Wasm and native field or focus mismatch');
    return found;
}

const lab = new Echo(bytes);
let exact = 0, sparse = 0;
console.log('scene source.x source.y mics peak.x peak.y amplitude');
for (const scene of ['open', 'slits', 'posts']) {
    lab.layout(scene);
    for (const [x, y] of [[74,82], [153,32], [44,136], [210,120]]) {
        let amplitude = Infinity;
        for (const count of [832, 208, 52, 13]) {
            lab.record(x, y, count);
            while (lab.tick < TICKS) lab.step();
            assert.equal(lab.active.filter(Boolean).length, count);
            const hit = replay(lab);
            if (count === 13) {
                if (hit.x === x && hit.y === y) sparse++;
                if (scene === 'slits' && x === 74)
                    assert.deepEqual(hit, {x: 74, y: 83, amplitude: 39290});
            } else {
                assert.deepEqual([hit.x, hit.y], [x, y]);
                exact++;
            }
            assert.ok(hit.amplitude > 0 && hit.amplitude < amplitude);
            amplitude = hit.amplitude;
            console.log(scene, x, y, count, hit.x, hit.y, hit.amplitude);
        }
    }
}

assert.equal(sparse, 6);
lab.layout('slits');
// Overwrite a valid tape. A stale focus or a hidden copy of the input would
// incorrectly report the original source.
lab.record(74, 82);
while (lab.tick < TICKS) lab.step();
lab.tape.fill(ZERO);
assert.equal(replay(lab), null);
assert.throws(() => lab.step(), RangeError);
assert.throws(() => lab.record(74, 82, 3), RangeError);
lab.record(74, 82, 0);
assert.ok(!lab.active.some(Boolean));
assert.throws(() => lab.record(128, 80), RangeError);
console.log('PASS:', exact, 'of 36 exact,', sparse, 'of 12 sparse exact, silence, identical fields and peaks');
