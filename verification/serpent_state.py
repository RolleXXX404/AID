"""Exercise native AID transitions in an explicit finite environment for Serpent."""

import argparse
from collections import deque
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import describe
from aidllvm import emit_bundle
from check import compile_with_proofs
from library.finite import Field, Limits, Model, Move, explore, replay
from objectinfo import require
from proof_profile import Session
from sumsq import require_sumsq
from verification.frontend import checked_ir
from verification.native import native_target
from verification.serpent import contents

BYTES = 65536
DIRS = ('right', 'down', 'left', 'up')
DELTAS = ((1, 0), (0, 1), (-1, 0), (0, -1))


class Board:
    """Bind the compiled module by its verified physical layout."""

    def __init__(self, src, folder, label):
        target = native_target()
        module, qs = compile_with_proofs(src, target)
        require(len(qs) == 27 and sum(q.conditions for q in qs) == 230, 'incomplete game proof')
        require_sumsq(module, ['radius'])
        ir = checked_ir(src, module, True, require_sumsq=['radius'])
        obj = folder / (label + '.o')
        obj.write_bytes(emit_bundle(ir, target, 3, no_builtins=True)['obj'])
        self.object_sha = sha256(obj.read_bytes()).hexdigest()
        lib = folder / (label + '.so')
        subprocess.run(['cc', '-shared', obj, '-o', lib], check=True, timeout=60)
        self.api = C.CDLL(str(lib))
        info = describe(module)
        layouts = {a['name']: a for a in info['records'] + info['workspaces']}
        self.memory = C.create_string_buffer(BYTES + 64)
        self.base = (C.addressof(self.memory) + 63) & ~63
        cursor = 64
        self.address = {}
        for name in ('Game', 'Garden', 'Clock', 'Compass'):
            item = layouts[name]
            require(item['alignment'] <= 64, 'unsupported record alignment')
            self.address[name] = self.base + cursor
            cursor = (cursor + item['bytes'] + 63) & ~63
        self.address['delta'] = self.base + cursor
        require(cursor + 8 <= BYTES, 'insufficient arena')
        self.pointers = {
            'start': ('Game', 'Garden'),
            'turnBack': ('Game', 'Garden', 'Clock'),
            'tick': ('Game', 'Garden', 'Clock', 'delta'),
            'route': ('Game', 'Garden', 'Compass'),
        }
        signatures = {p['symbol']: p for p in info['procedures']}
        for key, pointers in self.pointers.items():
            n = {'start': 2, 'turnBack': 0, 'tick': 2, 'route': 1}[key]
            spec = signatures[key]
            require(
                spec['result']['type'] == 'u32'
                and [a['type'] for a in spec['arguments']] == ['pointer'] * len(pointers) + ['u32'] * n,
                'unexpected physical signature',
            )
            f = getattr(self.api, key)
            f.argtypes = [C.c_void_p] * len(pointers) + [C.c_uint32] * n
            f.restype = C.c_uint32
        self.game = {}
        for field in layouts['Game']['fields']:
            require(
                field['type'] == 'u32' and field['offset'] + 4 <= layouts['Game']['bytes'], 'invalid word'
            )
            self.game[field['name']] = C.c_uint32.from_address(self.address['Game'] + field['offset'])
        for group, key in [('Garden', 'body'), ('Garden', 'rock'), ('Compass', 'parent')]:
            layout = layouts[group]
            item = next(f for f in layout['fields'] if f['name'] == key)
            require(
                item['count'] == 384
                and item['element'] == 'u32'
                and item['offset'] + 4 * 384 <= layout['bytes'],
                'bad array extent',
            )
            setattr(self, key, (C.c_uint32 * 384).from_address(self.address[group] + item['offset']))
        require(self.call('start', 0, 12831) == 0, 'initialization failed')
        self.initial = self.image()

    def call(self, key, *args):
        return getattr(self.api, key)(*(self.address[p] for p in self.pointers[key]), *args)

    def image(self):
        return C.string_at(self.base, BYTES)

    def load(self, image):
        require(type(image) is bytes and len(image) == BYTES, 'invalid arena image')
        C.memmove(self.base, image, BYTES)

    def read(self):
        return {k: v.value for k, v in self.game.items()}


def queued_commands(board, policy):
    """One external message may survive local moves and a branch change."""
    horizon = 4
    actions = (*DIRS, 'hold', 'deliver', 'rewind')
    bound = sum(len(actions) ** n for n in range(horizon + 1))
    empty = horizon + 1
    images = [board.initial]
    index = {images[0]: 0}
    board.load(board.initial)
    initial, body = board.read(), board.body[:]
    require(initial['tick'] == 0 and initial['charges'] == 2, 'wrong starting state')

    def describe_state(state):
        _, ident, epoch, ticket, version = state
        board.load(images[ident])
        g = board.read()
        return dict(
            turn=g['tick'],
            credit=g['charges'],
            head=board.body[0],
            phase=g['phase'],
            generation=epoch,
            ticket=None if ticket == empty else ticket,
            issued_in=None if version == empty else version,
            arena=sha256(images[ident]).hexdigest(),
        )

    def fire(state, label):
        left, ident, epoch, ticket, issued = state
        if not left:
            return None
        before = images[ident]
        board.load(before)
        g = board.read()
        problem = None
        if label == 'rewind':
            n = board.call('turnBack')
            if not n:
                require(before == board.image(), 'failed rewind changed memory')
                return None
            if (
                n != g['saved']
                or g['tick'] != n
                or board.body[:] != body
                or board.read() != {**initial, 'charges': g['charges'] - 1}
            ):
                problem = 'restoration or credit mismatch'
            epoch += 1
            if policy == 'clear':
                ticket = issued = empty
        elif g['phase'] != 0:
            return None
        elif label == 'hold':
            if ticket != empty:
                return None
            ticket, issued = g['tick'], epoch
        elif label == 'deliver':
            if ticket == empty:
                return None
            if policy != 'generation' or epoch == issued:
                result = board.call('tick', 3, ticket)
                if ticket != g['tick'] and (result != 128 or before != board.image()):
                    problem = 'wrong turn accepted'
                if issued != epoch and result != 128:
                    problem = 'accepted command from an earlier branch'
            ticket = issued = empty
        else:
            result = board.call('tick', DIRS.index(label), g['tick'])
            if result == 128:
                problem = 'valid local action refused'
        image = board.image()
        if image not in index:
            require(len(images) < bound, 'snapshot table exhausted')
            index[image] = len(images)
            images.append(image)
        return Move((left - 1, index[image], epoch, ticket, issued), problem)

    def can_stop(state):
        return state[0] == 0 or describe_state(state)['phase'] != 0

    model = Model(
        (
            Field('left', 0, horizon + 1),
            Field('image', 0, bound),
            Field('epoch', 0, horizon + 1),
            Field('ticket', 0, empty + 1),
            Field('issued_in', 0, empty + 1),
        ),
        ((horizon, 0, 0, empty, empty),),
        actions,
        fire,
        can_stop=can_stop,
    )
    result = explore(model, Limits(horizon, bound, bound * len(actions), bound))
    data = dict(
        policy=policy,
        status=result.status,
        depth=result.depth,
        states=result.states,
        images=len(images),
        edges=result.transitions,
        attempts=result.attempts,
        peak=result.queue_peak,
    )
    if policy == 'ticket':
        require(
            result.status == 'violation'
            and result.trace.failure.label == 'accepted command from an earlier branch'
            and result.depth == 4,
            'wrong late command example',
        )
        replay(model, result.trace)
        data.update(trace=[describe_state(s) for s in result.trace.states], actions=result.trace.actions)
    else:
        require(result.status == 'closed', 'model incomplete or violated')
    print(json.dumps(data, separators=(',', ':')), flush=True)


def path_trial(board, example, negative):
    board.load(board.initial)
    keys = {'heading': 'heading', 'tick': 'tick', 'ruby': 'goal', 'guardPos': 'guard'}
    for dest, key in keys.items():
        board.game[dest].value = example[key]
    body = example['head_to_tail']
    board.game['size'].value = len(body)
    board.game['eaten'].value = len(body) - 9
    board.body[: len(body)] = body
    g = board.read()
    goal = g['ruby']
    origin = body[0]
    portals = {g['gateA']: g['gateB'], g['gateB']: g['gateA']}

    def neighbors(p):
        for d, (dx, dy) in enumerate(DELTAS):
            x, y = p % 24 + dx, p // 24 + dy
            if 0 <= x < 24 and 0 <= y < 16:
                yield d, 24 * y + x

    blocked = set(body) | {i for i in range(384) if board.rock[i]} | {g['guardPos']}
    if not g['frost']:
        blocked.update(p for _, p in neighbors(g['guardPos']) if p != goal)
    frontier = deque([origin])
    distance = {origin: 0}
    while frontier:
        p = frontier.popleft()
        for d, entry in neighbors(p):
            if p == origin and d == (g['heading'] + 2) % 4:
                continue
            exit = portals.get(entry, entry)
            if entry in blocked or exit in blocked or exit in distance:
                continue
            distance[exit] = distance[p] + 1
            frontier.append(exit)
    call = board.call('route', goal)
    require(goal in distance and call < 4, 'expected a reachable goal')
    path = [goal]
    while path[-1] != origin:
        parent = board.parent[path[-1]]
        require(parent < 384 and parent not in path, 'invalid parent chain')
        path.append(parent)
    path.reverse()
    invalid = []
    for i, (before, after) in enumerate(zip(path, path[1:])):
        (entry,) = [q for d, q in neighbors(before) if portals.get(q, q) == after and (i or d == call)]
        if entry in blocked or after in blocked:
            invalid.append([i, before, entry, after])
    if negative:
        require(invalid == [[1, 309, 308, 75]] and call != example['expected'], 'wrong portal control')
    else:
        require(
            not invalid and call == example['expected'] and len(path) - 1 == distance[goal],
            'invalid shortest path',
        )
    print(
        'PASS route',
        label(negative),
        'first',
        call,
        'length',
        len(path) - 1,
        'independent shortest',
        distance[goal],
        'invalid entries',
        invalid,
        'path',
        path,
        flush=True,
    )


def label(bad):
    return 'earlier control' if bad else 'current'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    inputs = {str(p): b for p, b in contents(args.source)}
    text = inputs['src/temple.aid'].decode()
    example = json.loads(inputs['tests/portal.json'])
    omit = 'guard entry != origin else return tail;'
    require(text.count(omit) == 1, 'ambiguous control')
    with Session(), TemporaryDirectory() as work:
        for bad in (False, True):
            board = Board(
                text.replace(omit, '') if bad else text, Path(work), 'prior' if bad else 'current'
            )
            print('PASS', label(bad), '230 obligations and ordered radius', board.object_sha, flush=True)
            if not bad:
                expected = inputs['build/' + native_target() + '/module.o']
                require(sha256(expected).hexdigest() == board.object_sha, 'host artifact drift')
                for policy in ('ticket', 'clear', 'generation'):
                    queued_commands(board, policy)
            path_trial(board, example, bad)


if __name__ == '__main__':
    main()
