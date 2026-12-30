"""Replay a native two-tick witness starting at reset on checked AID interpreters."""

from collections import Counter, deque

from check import compile_source
from model import run
from mutation_model import confirm_violation
from mutation_sites import Body
from objectinfo import require
from semantic_verify import checked

CELLS = 768
INF = 65535
FIELDS = ('cell', 'phase', 'goal', 'energy', 'delivered', 'wait', 'prev', 'moves')


def neighbors(p):
    col = p % 32
    return (
        p - 32 if p >= 32 else CELLS,
        p + 1 if col < 31 else CELLS,
        p + 32 if p < CELLS - 32 else CELLS,
        p - 1 if col else CELLS,
    )


def breadth_first(walls, dock):
    values = [INF] * (CELLS + 1)
    values[dock] = 0
    queue = deque([dock])
    while queue:
        p = queue.popleft()
        for cell in neighbors(p):
            if cell < CELLS and not walls[cell] and values[cell] == INF:
                values[cell] = values[p] + 1
                queue.append(cell)
    require(
        all(v != INF or wall for v, wall in zip(values[:-1], walls, strict=True)), 'a free cell has no path'
    )
    return values


def winner(dist, mask, age, rotation, current):
    """Independent lexicographic specification for a single decision."""
    options = []
    if 0 < current < INF:
        for i, d in enumerate(dist):
            if not (mask >> i) & 1 and d < INF and (age >= 3 or d < current):
                options.append((d, (i - rotation) % 4, i))
    return min(options)[2] if options else 4


class Model:
    def __init__(self, read, sample):
        self.modules = {}
        for stem in ('floor', 'dispatch', 'routing', 'fleet', 'telemetry'):
            text = read(f'aid/{stem}.aid')
            module = compile_source(text)
            for name in module.exports:
                self.modules[name] = module
        self.seed = sample['seed']
        self.focus = sample['id']
        self.docks = [self.result('str_dock', i) for i in range(8)]
        self.walls = [self.result('str_wall', cell, sample['layout']) for cell in range(CELLS)]
        self.dist = [breadth_first(self.walls, d) for d in self.docks]
        self.rows = []
        self.steps = 0
        self.choices = 0
        p = (self.seed ^ (self.seed >> 16)) & 511
        for _ in range(CELLS):
            if not self.walls[p]:
                seed = dict.fromkeys(FIELDS, 0)
                out = self.call('str_spawn', seed, len(self.rows), self.seed, p)
                require(out['result'] == 1, 'spawn failed')
                self.rows.append(out['objects']['row'])
                if len(self.rows) == sample['n']:
                    break
            p = self.result('str_scatter', p)
        require(len(self.rows) == sample['n'], 'wrong initial fleet')

    def call(self, name, *args):
        return run(self.modules[name], name, list(args))

    def result(self, name, *args):
        return self.call(name, *args)['result']

    def words(self):
        return [[row[k] for k in FIELDS] for row in self.rows]

    def step(self):
        self.steps += 1
        tick = self.steps
        occupied = {row['cell']: i for i, row in enumerate(self.rows)}
        require(len(occupied) == len(self.rows), 'input overlap')
        load = Counter(r['goal'] for r in self.rows)
        award = {}
        winners = {}
        pending = []
        for i, row in enumerate(self.rows):
            cell = row['cell']
            goal = row['goal']
            age = row['wait']
            spin = (self.seed + tick + 5 * i + age) % 4
            task = self.result('str_task', row, self.docks[goal])
            dest = cell
            job = goal
            event = dict(id=i, task=task, source=cell, goal=goal)
            if task == 1:
                self.choices += 1
                nearby = neighbors(cell)
                mask = sum(1 << d for d, p in enumerate(nearby) if p == CELLS or p in occupied)
                dist = [self.dist[goal][p] for p in nearby]
                args = [dist, mask, age, spin, self.dist[goal][cell]]
                direction = self.result('str_way', *args)
                require(direction == winner(*args), 'rank disagrees with distance and tie order')
                event.update(
                    direction=direction,
                    inputs=args,
                    neighbors=list(nearby),
                    occupied_by=[occupied.get(p) for p in nearby],
                )
                if direction != 4:
                    dest = nearby[direction]
                    require(dest not in occupied and not self.walls[dest], 'selected blocked neighbor')
                    bid = self.result('str_bid', age, i, tick)
                    expected = (min(age + 1, 65535) << 16) | (65535 - ((i - tick) % 65536))
                    require(bid == expected, 'unexpected bid')
                    row_before = award.get(dest, [0, 0])
                    claim = self.call('str_claim', row_before, i, bid, 0)
                    award[dest] = claim['objects']['award']
                    winners[dest] = max(winners.get(dest, (0, 0)), (bid, i))
                    require(tuple(award[dest]) == winners[dest], 'wrong winning claim')
                    event['bid'] = bid
            elif task in (2, 3):
                base = 4 if task == 3 else 0
                lengths = [self.dist[base + k][cell] for k in range(4)]
                counts = [load[base + k] for k in range(4)]
                index = self.result('str_assign', counts, lengths, spin)
                best = min(range(4), key=lambda j: (32 * counts[j] + lengths[j], (j - spin) % 4))
                require(index == best, 'wrong dock assignment')
                job = base + index
            else:
                require(task == 0, 'unexpected task')
            pending.append((dest, job, event))

        states = []
        selected = []
        for i, (row, (dest, job, event)) in enumerate(zip(self.rows, pending, strict=True)):
            pos = row['cell']
            goal = row['goal']
            to = self.result('str_accept', award.get(dest, [0, 0]), i, pos, dest, int(dest in occupied))
            expected = dest if dest in winners and winners[dest][1] == i else pos
            require(to == expected and (to == pos or to not in occupied), 'snapshot reservation violated')
            advanced = self.call('str_advance', row, to, self.docks[goal], job)
            updated = advanced['objects']['row']
            require(
                advanced['result'] == 1
                and updated['cell'] == to
                and self.result('str_valid', updated, self.docks[updated['goal']], tick) == 1,
                'invalid transition',
            )
            packet = self.call('str_event', [updated[f] for f in FIELDS], tick, i, [0] * 8)['objects'][
                'event'
            ]
            traffic = self.call('str_observe', packet, [0, 0])
            require(
                traffic['result'] == 1 and traffic['objects']['traffic'] == [tick, pos + 1024 * to],
                'telemetry does not reproduce the move',
            )
            states.append(updated)
            event.update(
                proposed=dest,
                accepted=to,
                wait=updated['wait'],
                distance=self.dist[goal][to],
                energy=updated['energy'],
            )
            selected.append(event)
        require(len({x['cell'] for x in states}) == len(states), 'two robots entered one cell')
        self.rows = states
        return dict(tick=tick, actors=selected)


def verify_trace(read, sample):
    """Do not trust the saved frames as the starting state."""
    require(
        (sample['n'], sample['seed'], sample['layout'], sample['at'], sample['id']) == (16, 42, 0, 16, 15),
        'unexpected first counterexample',
    )
    world = Model(read, sample)
    for _ in range(sample['at']):
        world.step()
    history = []
    for i, frame in enumerate(sample['frames']):
        if i:
            history.append(world.step())
        require(world.words() == frame, 'native and model snapshots differ')
    require(len(history) == 2, 'two transitions required')
    left, right = (s['actors'][world.focus] for s in history)
    require(
        left['source'] == right['accepted'] != left['accepted'] == right['source']
        and left['inputs'][4] == right['distance'] < left['distance']
        and left['wait'] == right['wait'] == 0,
        'no moving-without-progress witness',
    )
    return history, world.choices


def conditions(read, record):
    text = read('aid/routing.aid')
    module = compile_source(text)
    body = Body(text, module, 'str_way')
    at = body.opening

    def add(claim):
        return text[:at] + ' ensures [' + claim + '] ' + text[at:]

    closer = ' || '.join(f'(((occupied >> {j}) & 1)==0 && dist[{j}]<current)' for j in range(4))
    selected = ' || '.join(f'(result=={j} && dist[{j}]<current)' for j in range(4))
    claim = f'current < 65535 && ({closer}) => ({selected})'
    proved, error, _ = checked(add(claim), 'aarch64', True)
    require(error is None and proved.ir == module.ir, 'closer-step lemma failed or affected IR')
    # Deliberately omit the free, closer neighbor. Pin the observed direction,
    # input vector and return rather than accepting an abstract witness.
    index = record['direction']
    broken = add(f'result=={index} => dist[{index}]<current')
    _, error, tools = checked(broken, 'aarch64', True)
    require(error and error.code == 'E72', 'missed an unconditional progress claim')
    results = {}
    for lang, diagnostic in tools.items():
        c = diagnostic['counterexample']
        require(
            c['condition'] == len(body.proc.ensures) + 1
            and c['cause'] == 'false'
            and int(c['result']) == index,
            'unrelated condition failed',
        )
        error.counterexample = c
        results[lang] = confirm_violation(broken, module, 'str_way', error, record['inputs'])
    return results
