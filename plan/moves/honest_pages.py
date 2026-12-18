# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover lays the pieces in their pages, and leaves the rest 0. See spec/HIDING.md, section 6."""

from functools import cache

from plan.moves import rules
from plan.moves.algebra import Work
from plan.moves.pages import twice
from plan.moves.rules import is_bit
from plan.moves.syntax import LEVEL, ONE, Claim, equal, product, tie
from plan.moves.tables import own_variables, with_rows
from plan.pages import Region


@rules.rule
def withinAt(C, M, a, d, p, rows, lo, hi):
    old = rules.withinPick(C, M, a, d, p, rows, lo, hi)
    return (
        [*old.needs, twice(M, d, p), equal(M(d, p).sum(p), ONE)],
        old.gives,
        C,
        M,
        a,
        d,
        p,
        p.moved(LEVEL),
        rows,
        lo,
        hi,
    )


class HonestPages:
    @cache
    def in_pages(self, t):
        """For each kind, the equation for the region's reference at its pages."""
        T, v, x = self.reference(t), self.axes(t), self.labels(t.labels)
        every, bits, body, laid = self.by_address(t)
        [made] = self.makes(T, v.all, body) if t.real else [T]
        if t.real:
            self.holds(is_bit(T(*v.all)), [made, x.twice, bits])
        entry, found = T((v.side, x.page, v.a), *v.all[1:]), {}
        for piece, y, (label, own) in zip(t.members, x.pieces, laid):
            found[piece] = self.holds(equal(entry * label, label * own), [made, y.L, x.twice, every])
        return found | {t.blank: self.holds(equal(entry * x.blank), [made, x.is_blank, x.twice, every])}

    @cache
    def only_alive(self, t):
        v, T = self.axes(t), self.reference(t)
        entry, live, [table] = (
            T(v.digits, *v.all[1:]),
            self.piece_of(t).live,
            (x for x in self.F.tables if x.handle is t),
        )
        zero = [
            self.holds(equal(*Work([-x.terms[1]]).run(), x.terms[0]), adding=[(x,)])[0]
            for x in self.only_where_live(table)
        ]
        claim, parts = equal(entry * live((v.j1, v.j2)), entry), {
            x: tuple(w.moved(LEVEL) for w in self.vars(axes))
            for x, axes in ((v.j1, table.j1), (v.a, table.along), (v.j2, table.j2))
        }
        if not live.tops[0]:
            claim, parts = equal(T(*v.all) * live(0), T(*v.all)), {v.p: (v.side, *parts[v.a])}
        fine = self.holds(Claim(x.at(parts) for x in claim.terms), [live, *zero])
        return self.holds(
            claim, adding=[(*fine, -product(tie(*pair) for pair in parts.items()).sum(*sum(parts.values(), ())))]
        )

    def true_pieces(self, tick, t, to_T):
        s = tick.state
        for kind in (*t.members, t.blank) if isinstance(t, Region) else ():
            wide, source = s.kinds[kind], t.source if t.whole else t
            by = [wide, *to_T, *([*t.unfolding, self.within_pages(source).runs] if t.whole else [])]
            if kind is t.blank:
                wide.bits = wide.true = self.holds(equal(wide.claim.terms[0]), by + self.in_pages(source)[source.blank])
                continue
            v, near, own = self.axes(kind), self.near(kind), kind.source if t.whole else kind
            T = self.gathered_copy(kind) if t.whole else self.reference(kind)
            by += (
                *self.in_pages(source)[own],
                self.piece_of(own).total,
                *self.only_alive(own),
                (padded := with_rows(T, wide.shape[2])),
            )
            wide.true = [
                *self.holds(
                    rules.same(wide, padded, own_variables(wide)),
                    by + ([T, self.picks[own], self.picks[own].N] if t.whole else []),
                ),
                padded,
            ]
            wide.bits = self.holds(is_bit(wide.claim.terms[0]), [*wide.true, is_bit(T(*v.all))])
            if t.whole:
                self.holds(near.claim, [*self.makes(near, v.all, T(*v.all)), *wide.true])
                live, source_live = (
                    self.entry_claims(x, X).live for x, X in ((kind, near), (own, self.reference(own)))
                )
                drawn = self.at_draws(kind, near, v.all[:2], lambda _, p, c: ([], source_live(p)))
                self.keeps_rules(
                    kind,
                    T,
                    self.holds(equal(live(v.p), *drawn), [live, source_live, self.picks[own], self.picks[own].N.total]),
                )
            else:
                self.is_twin(kind, wide.true)
                if t.real:
                    self.holds(T.claim, by[-4:-1])

    def pages_are_clean(self, t, total, claim):
        s = self.tick_of[t].state
        for x in total, claim:
            self.holds(x, [y for kind in (*t.members, t.blank) for y in (s.G[kind], *s.kinds[kind].true)])

    def page_is_clean(self, t, total):
        s = self.tick_of[t].state
        self.holds(total, [s.G[t], *s.kinds[t].true, *self.entry_claims(t, self.reference(t)).zeros])

    def within_picks(self, C, M, a, d, p, *more):
        if not hasattr(M, "hot"):
            return super().within_picks(C, M, a, d, p, *more)
        rule = withinAt(C, M, a, d, p, *more)
        for need, known in zip(rule.needs[-2:], M.hot):
            self.holds(need, [known])
        return self.by_rule(rule)
