# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The witness is promised to have idle entries in the tables that aren't there. See spec/MIXED.md, section 2."""

from functools import cache, cached_property

from plan.moves import rules
from plan.moves.rules import is_bit
from plan.moves.statement import definitions
from plan.moves.syntax import ONE, Claim, Var, constants, equal, tie, variables
from plan.moves.tables import own_variables, with_rows
from plan.moves.tenants import ON_LIMBS, is_tenant
from plan.tensors import size


class HonestTenants:
    @cached_property
    def seconds_of(self):
        """By table of second entries, the witness's, and what unfolds it to them."""
        return {}

    def lay_seconds(self, copy, M):
        found = super().lay_seconds(copy, M)
        self.seconds_of[copy.beside.handle] = self.reference(self.seconds(copy).handle), [
            *found[1:],
            self.one_hot(M)[1],
        ]
        if is_tenant(x := copy.beside.handle):
            self.promise_idle(x, self.seconds_of[x][0], size(self.seconds(copy).slots))
        return found

    def idle_at(self, x, N, slots):
        (p, c, _, lane), (slot, plane), away = (
            own_variables(N),
            variables(any_slot=slots, plane=x.width),
            self.there(x, False),
        )
        return equal(away * N(p, c, (slot, plane), lane), away * self.idle_planes(x.tenancy.idle)[0](plane))

    @cache
    def promise_idle(self, x, N, slots):
        claim, limbs, (bit, side, idle) = self.idle_at(x, N, slots), self.leaf(self.F.engine.bits), x.tenancy
        (_, entry), plane = claim.terms[0].fs, Var("plane", x.width)
        away, gap = [ONE] * (not side) + [(2 * side - 1) * ON_LIMBS[1] * limbs(bit, 0, 1)], [
            ONE._replace(fs=(entry,)),
            *(-tie(plane, n) for n, on in enumerate(idle) if on),
        ]
        self.promised |= dict.fromkeys([promise := Claim(a * b for a in away for b in gap), *definitions([limbs], [])])
        return self.holds(claim, [self.tenancy, self.tenancy.plain, self.idle_planes(idle)[0]], [(promise, -ONE)])[0]

    @cache
    def is_idle(self, x):
        """Of the reference, in all rows."""
        [t], T, v, away = (
            (t for t in self.F.tables if t.handle is x),
            self.reference(x),
            self.axes(x),
            self.there(x, False),
        )
        N, slots = self.natural(t, T), x.slots * (x.shape[2] if t.abreast != size(t.slots) else 1)
        if t.aside:
            [known] = self.holds(
                self.idle_at(x, N, slots),
                lambda: [*self.seconds_of[x][1], self.idle_at(x, W := self.seconds_of[x][0], W.shape[2] // x.width)],
            )
        elif t.on_copy:
            twin = self.natural(t, self.near(x))
            [known] = self.holds(
                self.idle_at(x, N, slots),
                [
                    (rules.same(twin, N, N.claim.free), 1) if N is not T else self.same(x),
                    self.promise_idle(x, twin, slots),
                ],
            )
        else:
            known = self.promise_idle(x, N, slots)
        if N is not T:
            place, claim = variables(its_p=N.shape[0], new_j2=x.shape[2]), self.idle_at(x, T, x.slots)
            fine = self.holds(
                Claim(u.at({v.p: place}) for u in claim.terms),
                [N],
                [
                    (
                        known,
                        -ONE,
                        {Var("p", N.shape[0]): place[0], Var("any_slot", slots): (place[1], Var("any_slot", x.slots))},
                    )
                ],
            )
            [known] = self.holds(claim, adding=[(*fine, -tie(v.p, place).sum(*place))])
        used, idle = Var("used", x.slots * x.width), self.idle_rows(x, x.R)
        parts = Var("any_slot", x.slots), Var("plane", x.width)
        cover = [(self.in_ranges(v.row, [used.size, x.R - used.size]), -away * T(*v.all))] if used.size < x.R else []
        return self.holds(
            equal(away * T(*v.all), away * idle(v.row)),
            [idle, *self.entry_claims(x, T).zeros],
            [*cover, (known, -tie(v.row, parts).sum(*parts))],
        )[0]

    def true_pieces(self, tick, t, to_T):
        super().true_pieces(tick, t, to_T)
        if not hasattr(t, "tenants"):
            return
        s, S, source, vs = tick.state, self.tenancy, t.draws[0].table if t.whole else t, self.axes(t).all
        laid = (
            self.makes(T := self.reference(t), vs, *self.housed(t, vs))
            if t.real and not t.whole
            else [self.reference(source)]
        )
        if t.real and not t.whole:
            self.holds(is_bit(T(*vs)), [*laid, *self.bits_of_tenants(t)])
        t.true = [
            *to_T,
            *(t.unfolding if t.whole else ()),
            *laid,
            *sum(map(self.own_picks, t.tenants * bool(t.whole)), []),
            *S.facts,
        ]
        for x, own in zip(t.tenants, source.tenants):
            wide, near, e, v, bit = (
                s.kinds[x],
                self.near(x),
                self.lodging(x),
                self.axes(x),
                {S.cover.free[0]: x.tenancy.bit},
            )
            T = self.gathered_copy(x) if t.whole else self.reference(x)
            idle = (
                self.holds(
                    equal(self.there(x, False) * T(*v.all), self.there(x, False) * self.idle_rows(x, x.R)(v.row)),
                    [
                        T,
                        self.is_idle(own),
                        self.one_hot(self.picks[own])[1],
                        self.idle_rows(own, x.R),
                        self.idle_rows(x, x.R),
                    ],
                )
                if t.whole
                else [self.is_idle(x)]
            )

            def same(leaf, other, by):
                claim = rules.same(leaf, other, own_variables(other))
                fine = Claim(u.at({v.p: e.vs}) for u in claim.terms)
                self.holds(
                    fine,
                    [*by, *idle, self.idle_rows(x, x.R), self.idle_rows(x, tick.rows), *[T] * bool(t.whole)],
                    [(S.cover, -fine.terms[1], bit)],
                )
                return self.holds(claim, adding=[(fine, -tie(v.p, e.vs).sum(*e.vs))])

            wide.true = [*same(wide, padded := with_rows(T, tick.rows), [wide, padded, *t.true]), padded]
            wide.bits = self.holds(is_bit(wide.claim.terms[0]), [*wide.true, is_bit(T(*v.all))])
            if t.whole:
                self.holds(near.claim, [*(made := self.makes(near, v.all, T(*v.all))), *wide.true])
                self.holds(is_bit(near(*v.all)), [*made, is_bit(T(*v.all))])
                self.keeps_rules(x, T)
            else:
                self.is_true(x, wide.true)
            if t.real and not t.whole:
                twin = self.virtual(x, self.reference(t), x.R, x.name)
                self.holds(T.claim, [twin], [(*same(twin, T, [twin, *laid, *S.facts]),)])
            for past in self.past(x):
                rows, r = past.terms[0], x.R - x.slots * x.width
                u = next(w for w in past.free if w not in v.all) if len(past.free) > 3 else None
                cover = [(self.in_ranges(u, [r, u.size - r]), -rows)] if u and 0 < r < u.size else []
                self.holds(
                    past,
                    [
                        *wide.true,
                        (rules.same(near, T, v.all), 1) if t.whole else self.same(x),
                        *self.entry_claims(x, near).zeros,
                    ],
                    cover,
                )
            [self.sizes[near]] = self.by_rule(rules.bitWithin(near, v.all))

    def is_blank(self, t, B, taken, total):
        vs, only = B.claim.free, self.only_tenants(t)
        self.holds(only, t.true)
        self.holds(total, self.holds(equal(B(*vs)), [B, taken], [(only, -ONE)]))

    def is_vacant(self, w, leaf, claim, goal, b):
        (flat, groups), (card, row, *rest) = self.flattened(w), leaf.claim.free
        whole = Claim(u._replace(fs=u.fs[:-1]) * flat(*flat.claim.free) for u in claim.terms)
        self.holds(
            whole,
            [flat, b, constants(*ON_LIMBS)],
            [(goal, flat.claim.terms[1]._replace(fs=flat.claim.terms[1].fs[:-1]))],
        )
        self.holds(
            claim,
            [*self.holds(equal(leaf(card, row, *rest), flat((card, row), *rest)), [flat, self.leaf(w)])],
            [(whole, -ONE, dict(zip(flat.claim.free, [(card, row), *rest])))],
        )
