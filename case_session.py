"""Use freshly reproduced journal frames as a sequence of typed model inputs."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256

from finite_abi import load_spec
from finite_session import run_bound
from library.cases import normalize, require
from library.finite_graph import Route
from tool_reports import parse, same


@dataclass
class Journal:
    report: dict
    frames: list
    commands: list

    @classmethod
    def read(cls, raw, manifest, sources, *, rust, initial, watch, session_format):
        # The file can identify one explicitly requested transition. Never
        # resolve an arbitrary procedure name or watcher supplied by the file.
        require(type(raw) is bytes, 'expected a journal encoded as bytes')
        data = parse(raw)
        require(type(data) is dict, 'expected a command journal')
        for side, module, source, step in sources:
            if data.get('mode') == step and data.get('source_sha256') == sha256(source).hexdigest():
                break
        else:
            raise ValueError('session must match a selected procedure and its source')
        del data
        bound = load_spec(module, manifest, step=step)
        if side == 'right' and module is not sources[0][1]:
            primary = load_spec(sources[0][1], manifest)
            require(dict(primary.actions) == dict(bound.actions), 'different model command mappings')
        result = run_bound(
            bound,
            source,
            manifest,
            session=raw,
            rust=rust,
            initial=initial,
            watch=watch,
            session_format=session_format,
        )
        verified = result.pop('original', None)
        result['side'] = side
        if result['status'] == 'unknown':
            return cls(result, [], [])
        require(verified is not None and result['history_verified'], 'unchecked session')
        # All subsequent work starts with newly computed values.
        return cls(result, verified['history'], verified['commands'])

    def inputs(self, spec):
        for i, code in enumerate(self.commands):
            yield normalize(spec, [self.frames[i]['state'], code])

    def record(self, i, example, name):
        """Check the selected transition and track loss of a shared trajectory."""
        side = self.report['side'] if 'left' in example else 'output'
        require(
            same(example[side]['objects'][name], self.frames[i]['state']),
            f'journal transition differs on replay at command {i}',
        )
        if i < len(self.commands) or self.report['status'] != 'violation':
            require(example[side]['result'] == 0, f'journal action rejected on replay at command {i}')
        example['session_step'] = i
        if 'left' in example and 'first_split' not in self.report:
            a, b = example['left'], example['right']
            if a['result'] != b['result'] or not same(a['objects'], b['objects']):
                self.report['first_split'] = i

    def common_route(self, i, reachable):
        """An alternative witness when a shorter model path diverges in the peer."""
        if self.report.get('first_split', i) < i:
            return None
        states = tuple(tuple(row['state'][key] for key in reachable.bound.names) for row in self.frames[:i])
        labels = tuple(reachable.labels[n] for n in self.commands[: i - 1])
        return Route(states, labels)
