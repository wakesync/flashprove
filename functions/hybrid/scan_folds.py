# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The scan's sums, and the way that a late claim on them goes on, after ../super/scan.py.

    y[i] = query[i] raise_C[i] (the total over j of window[i, j] key[j] raise_B[j] (C[i] . B[j]) x[j]) + skip[i] x[i]

Each step only moves brackets. It names a partial sum under the claim's weights, which moves in one of the tick's sum-checks
and opens ahead of the next.
"""

from functions.exact.order import Order, border, role
from functions.super.scan import parted, total
from plan.cuts import awkward, product_cut, secrets_of
from plan.folds import live, variables_of
from plan.tensors import Form, Virtual, Weight, flat


class Folds:
    def __init__(self, m, x, bc, query, key, raised, windows, skip, lists):
        self.m, self.F, self.x, self.bc, self.query, self.key, self.raised, self.windows, self.skip, self.lists = (
            m,
            m.F,
            x,
            bc,
            query,
            key,
            raised,
            windows,
            skip,
            lists,
        )
        self.words, self.pairs = m.by_token(m.heads), windows * m.earlier(key * raised.at({m.which: 0}))

    def side(self, a, i):
        return a.at({self.m.which: i})

    def only(self, i):
        return self.F.program.note(
            "unit", self.F.public(self.m.which, [1 - i, i]), left=(self.m.which,), right=(), plus=i
        )

    def sums(self, x):
        m = self.m
        return (
            self.pairs * (self.side(self.bc, 1) * m.earlier(self.side(self.bc, 0))).sum(m.states) * m.earlier(x)
        ).sum(m.keys)

    def of(self, y):
        self.y = y.equals(self.query * self.side(self.raised, 1) * self.sums(self.x) + self.skip * self.x)
        self.y.onward = self.by_heads
        return self.y

    def evaluated(self, a, axes):
        array = self.F.late.evaluate(a, axes := flat(axes))
        plain = array.buffer.each == axes[0].is_card and array.buffer.n == array.size
        return array if plain else self.F.program.sum(self.F.buffer("scan/fold", "field", axes), array)

    def named(self, name, a, axes, moves=None, opens=None, onward=None, reads=None):
        """With reads a call makes its values."""
        a = Virtual(
            "scan/" + name,
            a,
            flat(axes),
            self.F.buffer("scan/" + name, "field", axes) if reads else self.evaluated(a, axes),
        )
        if reads:
            with self.F.tag("scan"):
                self.F.program.call("scan_" + name, {}, self.F.arrays(reads), {"out": a.array})
        a.moves, a.opens_for, a.onward, a.weighed = moves, opens, onward, True
        return a

    def by_heads(self, claim):
        m = self.m
        on_channels, others = parted(claim, m.channels)
        x = self.named("x", (on_channels * self.x).sum(m.channels), self.words, "rows", "values")
        rest = self.evaluated((on_channels * self.y).sum(m.channels) - self.skip * x, self.words)
        reads = {"in": rest} | {name: self.lists[name] for name in ("query", "floor")}
        sums = self.named(
            "divided", self.sums(x), self.words, None, "inner", lambda claim: self.by_states(claim, x), reads
        )
        weighed = self.named("weighed", others * sums, self.words, "entries", "entries")
        return total(self.query * self.side(self.raised, 1) * weighed) + total(others * self.skip * x)

    def by_states(self, claim, x):
        m = self.m
        on_members, others = parted(claim, m.members)
        reads = {name: self.lists[name] for name in ("key", "query", "floor")} | {
            "x": x,
            "bc": self.bc,
            "weights": self.evaluated(on_members, m.members),
        }
        states = (on_members * self.pairs * m.earlier(x * self.side(self.bc, 0))).sum(m.keys, m.members)
        states = self.named(
            "states",
            states,
            (m.T, m.group, m.states),
            "inner",
            "rows",
            lambda claim: self.by_keys(claim, x, on_members),
            reads,
        )
        c = Virtual("scan/c", self.side(self.bc, 1), states.axes, self.bc.array.at(either=1))
        c.opens_for, c.onward, self.rows = "rows", self.of_c, {}
        return total(others * states * c)

    def folded(self, on_states):
        """Both B and C under the weights that their product left on the states."""
        m, key = self.m, frozenset(on_states.terms[0].factors)
        if key not in self.rows:
            self.rows[key] = self.named("bc", (on_states * self.bc).sum(m.states), self.raised.axes, "values", "powers")
        return self.rows[key]

    def of_c(self, claim):
        on_states, others = parted(claim, self.m.states)
        return total(others * self.only(1) * self.folded(on_states))

    def by_keys(self, claim, x, on_members):
        m = self.m
        on_states, rest = parted(claim, m.states)
        on_queries, others = parted(claim._replace(factors=(claim.factors[0], *rest.terms[0].factors)), m.position)
        reach = (on_queries * self.windows).sum(m.position).at({m.keys: m.position})
        reach = self.named(
            "reach",
            reach,
            self.words,
            "values",
            "powers",
            reads={"query": self.lists["query"], "weights": self.evaluated(on_queries, m.position)},
        )
        keys = self.named("keys", others * on_members * self.key * reach, self.words, "rows", "values")
        b = (self.only(0) * self.raised * self.folded(on_states)).sum(m.which)
        return total(keys * x * self.named("b", b, m.by_token(m.group), "rows", "values"))


def of_scan(leaf):
    return isinstance(leaf, Form) and hasattr(leaf.table, "of_scan")


class ScanOrder(Order):
    def to_sums(self):
        return super().to_sums() or self.more("entries")

    def more(self, tag, taken=()):
        self.substitute(lambda leaf: getattr(leaf, "opens_for", None) == tag)
        return [(term, cut) for term in self.all() if term not in taken and (cut := self.scan_cut(tag, term))]

    def move(self, tag, moves, *more):
        super().move(tag, moves + self.more(tag, [term for term, _ in moves]), *more)
        if after := {"rows": "values", "values": "powers"}.get(
            tag
        ):  # x, B and C then follow their tables' other claims.
            self.substitute(lambda leaf: getattr(leaf, "opens_for", None) == after)
            self.substitute(lambda leaf: role(leaf) == "cell")

    def scan_cut(self, tag, term):
        secrets = secrets_of(term.factors)
        (first, variables), words = secrets[0], [f for f in secrets if of_scan(f[0])]
        if named := [f for f in secrets if getattr(f[0], "moves", None)]:
            return tag == named[0][0].moves and variables_of(named)
        if tag == "inner" and words and secrets[1:]:
            return border(term, secrets[:1]) if role(first) == "value" else variables_of(words)
        if tag == "powers" and words[1:]:
            return product_cut(term.factors)[1]
        if tag == "rows" and words and (awkward(term) or self.terms.hidden(term.factors)):
            return live(variables)
        if (
            tag == "rows"
            and not secrets[1:]
            and (first.name.endswith("_bias") and self.terms.hidden(term.factors) or "scan_margins." in first.name)
        ):
            return tuple(v for v in variables if v not in ("slot", "span", "pos"))
        if tag == "rows" and secrets[1:] and all(isinstance(leaf, Weight) for leaf, _ in secrets):
            return border(term, secrets[1:])
