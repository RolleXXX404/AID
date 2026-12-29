"""Lexical rights for disjoint parameter objects, replayed on each CFG edge."""

from __future__ import annotations

from dataclasses import dataclass, field
from syntax import Token, Note


@dataclass(eq=False)
class Rights:
    # Missing entries denote the original owner. None is a discharged right.
    holders: dict[str, str | None] = field(default_factory=dict)
    loans: dict[str, tuple[str, str]] = field(default_factory=dict)
    sites: dict[str, Token] = field(default_factory=dict)

    def fork(self):
        return Rights(self.holders.copy(), self.loans.copy(), self.sites.copy())

    def compatible(self, other: Rights) -> bool:
        # Ending a borrow pops the most recent binding. Equal dictionaries
        # alone would let one predecessor silently choose the other's stack.
        return self.holders == other.holders and tuple(self.loans.items()) == tuple(other.loans.items())

    def check(self, proc, token, name, action):
        root = proc.aliases.get(name, name)
        holder = self.holders.get(root, root)
        loans = [(alias, mode) for alias, (source, mode) in self.loans.items() if source == root]
        if name != holder and name not in self.loans:
            notes = [Note(self.sites[root], 'last change of ownership here')] if root in self.sites else []
            token.fail('E94', f'{name} has been moved, dropped or its borrow has ended', notes=notes)
        for alias, mode in loans:
            if mode == 'loan' and action in ('read', 'loan'):
                continue
            if mode == 'edit' and alias == name and action in ('read', 'write', 'stage'):
                continue
            token.fail(
                'E95',
                f'{action} conflicts with {mode} {alias} on {root}',
                notes=[Note(self.sites[alias], 'borrow begins here')],
            )
        return root

    def change(self, proc, resources, token, op, source, name):
        root = proc.aliases.get(source, source)
        if op == 'end':
            if (
                not self.loans
                or next(reversed(self.loans)) != source
                or self.loans[source][0] != root
                or name is not None
            ):
                token.fail('E95', 'borrow scopes must end in reverse order')
            del self.loans[source]
            return root
        root = self.check(proc, token, source, op)
        ty = resources.get(root)
        if not ty or ty.kind not in ('view', 'slot', 'receipt'):
            token.fail('E94', 'expected an object, slot or receipt')
        if op == 'drop':
            if name is not None or not (ty.kind == 'view' and ty.mode == 'own'):
                token.fail('E96', 'only an owned memory object may be dropped')
            self.holders[root] = None
            self.sites[root] = token
            return root
        if (
            not name
            or proc.aliases.get(name) != root
            or name in self.loans
            or name in self.holders.values()
            or name == source
        ):
            token.fail('E95', 'conflicting or incorrectly typed resource binding')
        if op == 'move':
            if ty.kind == 'view' and ty.mode != 'own':
                token.fail('E94', 'a borrowed object cannot be moved')
            self.holders[root] = name
            self.sites[root] = token
        elif op in ('loan', 'edit'):
            if op == 'loan' and ty.kind == 'slot':
                token.fail('E95', 'an unpublished slot cannot be borrowed for reading')
            if op == 'edit' and not (ty.kind == 'slot' or ty.writable):
                token.fail('E95', 'exclusive borrow needs a writable owner or slot')
            self.loans[name] = (root, op)
            self.sites[name] = token
        else:
            token.fail('E94', 'unknown ownership operation')
        return root

    def complete(self, proc, token):
        for t, ty in proc.params:
            if ty.kind == 'view' and ty.mode == 'own' and self.holders.get(t.s, t.s) is not None:
                token.fail(
                    'E96',
                    f'live owned object {self.holders.get(t.s, t.s)} on exit',
                    notes=[Note(t, 'ownership received here')],
                )
