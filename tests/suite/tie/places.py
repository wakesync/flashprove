# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The places of masks in what is committed. A code names entry j of the plan's random leaf i as (i << 22) + j."""

from collections import Counter
from functools import cache

import numpy as np

from flow import BIT, ENTRY, KEPT, LATE, split
from planned import P, Reader, Secret
from walk import sampled


def solve(a, wanted, values, ok):
    """Finds the variables at which the argument a has these values."""
    c, multiples = a
    wanted = wanted - c
    for m, v in multiples:
        if v in values:
            wanted = wanted - m * values[v]
    for m, v in sorted((q for q in multiples if q[1] not in values), reverse=True):
        values[v] = np.minimum(np.maximum(wanted, 0) // m, v[0]) if m else 0 * wanted
        wanted = wanted - m * values[v]
    ok &= wanted == 0


def joined(found):
    found = [x for x in found if x and len(x[1])]
    return [*map(np.concatenate, zip(*found))] or None


def grid(*shape):
    return np.indices(shape).reshape(len(shape), -1).T


class Places:
    def __init__(self, plan, batch):
        self.plan, self.batch, self.named, self.support = plan, batch, cache(self.named), cache(self.support)

    def support(self, i):
        """The entries of a small public leaf that aren't 0."""
        t = self.plan.moved[i]
        assert t[2] == b"define" and i not in self.plan.own
        r, out = Reader(t, 4), Counter()
        params = r.list(r.var)
        me = b"leaf", (i,), [(0, [(1, v)]) for v in params]
        for n in r.list():
            coef, bound, factors = self.plan.term(0, n)
            for where, c in self.plan.walk("F", (coef, bound + params, factors + [me]), {}, me):
                out[where] = (out[where] + c) % P
        return {k: c for k, c in out.items() if c}

    def carried(self, side, params, n, wide):
        """The named entries that a term carries over unchanged: their places on the parameters, and their codes."""
        plan, shift, raw, leaves = self.plan, 3 * wide, self.plan.terms[side][n], self.plan.leaves(side, [n])
        secret = [i for i in leaves if (i % 8 in (0, 1, 2) or not wide) and plan.depends(i >> shift)]
        if len(secret) != 1 or len(leaves) > 2 or any(x in raw for x in (b"vec", b"pow", b"bit")):
            return
        if not (x := self.named(secret[0] >> shift)):
            return
        (coef, bound, factors), (where, code) = plan.term(side, n), x
        if coef != 1:
            return
        [f] = [f for f in factors if f[0] == b"leaf" and f[1][0] == secret[0]]
        values, ok = {}, np.ones(len(code), bool)
        for d, a in enumerate(f[2]):
            solve(a, where[:, d], values, ok)
        tail = where[:, len(f[2]) :]
        todo = [g for g in factors if g is not f]
        while todo:
            for g in todo:
                known = [all(v in values or not v[0] for _, v in a[1]) for a in g[2]]
                wanted = lambda a: a[0] + sum(m * values.get(v, 0) for m, v in a[1]) + 0 * code
                if g[0] == b"tie" and any(known):
                    assert not g[1][0]
                    solve(g[2][known[0]], wanted(g[2][1 - known[0]]), values, ok)
                    break
                if g[0] == b"leaf" and sum(known) == len(known) - 1:
                    try:
                        entries = self.support(g[1][0] >> shift)
                    except (Secret, AssertionError, KeyError):
                        return
                    unknown, by = known.index(False), {}
                    for k, c in entries.items():
                        if c != 1 or by.setdefault(k[:unknown] + k[unknown + 1 :], k[unknown]) != k[unknown]:
                            return
                    got = np.array(
                        [by.get(k, -1) for k in zip(*(wanted(a).tolist() for d, a in enumerate(g[2]) if d != unknown))]
                    )
                    ok &= got >= 0
                    solve(g[2][unknown], got, values, ok)
                    break
            else:
                return
            todo.remove(g)
        if any(v not in values and v[0] for v in params + bound):
            return
        return np.column_stack([values.get(v, 0) + 0 * code for v in params] + [tail])[ok], code[ok]

    def named(self, i):
        """The entries of a leaf that are masks, or their bits: their places, and their codes."""
        plan = self.plan
        t, side = (plan.own[i], 1) if i in plan.own else (plan.moved.get(i), 0)
        if i == 9 and not self.batch:
            rows = np.arange(plan.kept_rows)
            where = [np.column_stack([x + 0 * rows, rows]) for x in sampled(rows, plan.skip, plan.tails)]
            where = np.unique(np.concatenate(where), axis=0)
            return where, KEPT + (where[:, 1] << 20) + where[:, 0]
        if t is None or not plan.depends(i):
            return
        if i in plan.random:
            kind, shape = plan.random[i][0], [a + 1 for a in plan.random_shape(i)]
            if kind in ("random", "scalars"):
                assert plan.volume(i) < 1 << 22
                return grid(*shape), (i << 22) + np.arange(plan.volume(i))
            if kind == "elems":
                return grid(*shape, 2), (i << 22) + 64 * np.arange(2 * plan.volume(i))
            return
        kind, r, found, low = t[0 if side else 2], Reader(t, 1 if side else 4), [], 0
        if kind in (b"body", b"define"):
            params = r.list(r.var)
            if not (side and r.list(r.var)):
                found = (self.carried(side, params, n, False) for n in r.list())
        elif kind == b"join":
            r.list(r.var)
            for j, (top, _) in r.list(lambda: (r.num(), r.var())):
                if x := self.named(j):
                    keep = x[0][:, 0] <= top
                    found.append((where := x[0][keep], x[1][keep]))
                    where[:, 0] += low
                low += top + 1
        elif kind == b"rows":
            r.num()
            for count, tails, _, load in r.list(lambda: r.nums(4)):
                if x := self.named(load):
                    found.append((x[0] + [tails, low], x[1]))
                low += count
        elif kind == b"ghost" and (side or t[3] == b"is"):
            return self.ghost(side, Reader(t, 1 if side else 5))
        return joined(found)

    def ghost(self, side, r):
        if (kind := r.word()) == "sum":
            params = r.list(r.var)
            return joined(self.carried(side, params, n, True) for n in r.list())
        if kind == "bits" and (x := self.named(r.num())):
            bit = np.repeat(np.arange(64), len(x[1]))
            return np.column_stack([bit, np.tile(x[0], (64, 1))]), np.tile(x[1], 64) + bit
        if kind == "digits":
            params, terms = r.list(r.var), r.list()
            leaf = self.plan.leaves(side, terms)[0] >> 3
            if len(terms) == 1 and self.plan.random.get(leaf, (0,))[0] == "longs" and r.nums(3) == [0, 1, 352]:
                where = grid(params[0][0] + 1, 11)  # Eleven bits of each late mask are followed.
                where[:, 1] = 35 * where[:, 1] + (where[:, 1] == 10)
                return where, (leaf << 22) + 352 * where[:, 0] + where[:, 1]


def check_rows(state, places):
    for oracle, mine in state.laid.items():
        x = places.named(int(state.plan.own[oracle][2]))
        theirs = dict(zip(map(tuple, x[0].tolist()), x[1].tolist())) if x else {}
        places.named.cache_clear()
        if mine.keys() != theirs.keys():
            state.fault("masks lie at other places of a commitment than in the plan", None, oracle)
            continue
        state.counts["places"] += len(mine)
        for at, atom in mine.items():
            if atom & KEPT:
                if atom != theirs[at]:
                    state.fault("a kept pad lies elsewhere than in the plan", None, oracle, at)
                continue
            leaf, j = divmod(theirs[at], 1 << 22)
            if atom & BIT:
                if atom % 128 != j % 128:
                    state.fault("the bits of a binary mask have another order", None, oracle, at)
                atom, j = (atom - BIT & ~ENTRY) + (atom & ENTRY) // 128, j // 128
            if atom not in state.cover and (leaf, j) not in state.atom_of:
                state.cover[atom], state.atom_of[leaf, j] = (leaf, j), atom
            elif state.cover.get(atom) != (leaf, j):
                state.fault("the mask that is committed isn't the mask that covers", None, oracle, at, (leaf, j))


def check_tables(state, places):
    """Late masks lie as bits in tables of 44 rows."""
    plan, seen = state.plan, set()
    by_slot = {slot: i for i, (kind, slot) in plan.random.items() if kind == "lateMasks"}
    for i, t in plan.own.items():
        if t[:2] == [b"body", b"4"] and t[6] == b"43" and t[8] == b"31" and (x := places.named(i)):
            places.named.cache_clear()
            (where, code), streams, across = x, set(), int(t[4]) + 1
            (leaf, n), each = np.divmod(code, 1 << 22), (int(t[2]) + 1) * across // state.cards
            card, bit = (
                where[:, 0] // each * across + where[:, 1],
                (where[:, 0] % each * 44 + where[:, 2]) * 32 + where[:, 3],
            )
            if len(code) != 44 * each * state.cards or (bit % 352 != n % 352).any():
                state.fault("a table of late masks has another form", None, i)
                continue
            for q in np.flatnonzero(n % 352 == 0):
                if atom := state.atom_of.get((by_slot.get(plan.random[int(leaf[q])][1]), int(n[q]) // 352)):
                    stream, *at = split(atom)
                    streams.add(stream), seen.add(atom)
                    if at != [card[q], bit[q] // 352]:
                        state.fault("a late mask lies elsewhere in its table", None, i)
            if len(streams) != 1:
                state.fault("a table of late masks doesn't come from one stream", None, i)
    if len(seen) != sum(1 for atom in state.cover if atom & LATE):
        state.fault("late masks have no place in a table", None, len(seen))
    state.counts["places"] += len(seen)


def check(state):
    places = Places(state.plan, state.batch)
    check_rows(state, places)
    check_tables(state, places)
