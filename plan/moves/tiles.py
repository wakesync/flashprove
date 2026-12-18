# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Weights in tiles (spec/HIDING.md, section 6). A tensor has 2^bits places, which its labels find among a region's tiles."""

from functools import cache, partial
from types import SimpleNamespace

from plan.moves.syntax import ONE, Var, aff, bit, define, equal, product, tie, variables
from plan.moves.tensors import flat_index
from plan.moves.weights import eq_at
from plan.program import log2
from plan.tensors import Term, Weight


def total(t):
    return t.sum(*t.free)


def widened(t, wide):
    """With zeros up to the ends of longer variables."""
    own = [v for v in wide if v in t.free and v != wide[v]]
    return (product(tie(wide[v], v) for v in own) * t).sum(*own)


class Tiled:
    @cache
    def region(self, region):
        """Its first row, its .rows on (card, place, word), and its labels."""
        c = region.handle
        first = sum(int(r.rows) for r in c.long_rows.regions[: c.long_rows.regions.index(region)])
        card, row, place, word, at = variables(
            card=self.cards,
            row=int(region.rows),
            place=region.places,
            word=c.long_rows.width,
            any_place=int(region.rows) * region.places,
        )
        x = SimpleNamespace(
            first=first,
            rows=define(
                region.name,
                [card, at, word],
                (tie(at, (row, place)) * self.long_rows(c)(card, first + row, (place, word))).sum(row, place),
            ),
        )
        if region.bits:
            s, k, side, x.tile = variables(
                tensor=len(region.shapes),
                bit=max(s.bits for s in region.shapes) - region.bits,
                side=2,
                tile=at.size >> region.bits,
            )
            hot, number = (
                self.run_of_words(*self.p.told.at[f"{region.name}/{name}"][:2]) for name in ("tensor", "number")
            )
            x.hot, x.number = lambda n: hot(x.tile.size * aff(n) + x.tile), lambda n, e: number(
                x.tile.size * (2 * aff(n) + e) + x.tile
            )
            lacked = {
                n: own.bits - region.bits + Var("lacked", k.size + region.bits - own.bits)
                for n, own in enumerate(region.shapes)
                if own.bits < region.bits + k.size
            }
            x.tensor, x.bits, x.side, x.lacked = s, k.size, side, lacked
            x.past = dict(
                zip(lacked, self.tidy(*(equal(x.hot(n) * x.number(b, side), x.hot(n)) for n, b in lacked.items())))
            )
        return x

    @cache
    def label_of(self, s):
        """On (tile, number), 1 if the tile is that one of the tensor."""
        x, digits = self.region(s.region), [Var(f"bit {k}", 2) for k in range(s.bits - s.region.bits)]
        n, factors = Var("number", 2 ** len(digits)), [
            x.hot(s.region.shapes.index(s)),
            *(x.number(k, d) for k, d in enumerate(digits)),
        ]
        return define(f"label of {s.name}", [x.tile, n], (tie(n, tuple(digits[::-1])) * product(factors)).sum(*digits))

    @cache
    def places_of(self, s):
        x, (card, at, word) = self.region(s.region), variables(card=self.cards, own_place=2**s.bits, word=s.width)
        if not s.region.bits:
            return define(s.name, [card, at, word], x.rows(card, s.first + at, word))
        (_, n), low = self.label_of(s).claim.free, Var("low", 2**s.region.bits)
        return define(
            s.name,
            [card, at, word],
            (tie(at, (n, low)) * self.label_of(s)(x.tile, n) * x.rows(card, (x.tile, low), word)).sum(x.tile, n, low),
        )

    def entry_in_tiles(self, s, names, read, pad=0):
        """read(card, place, word) at these indices. One of a shared axis gives the card, and one of a cut axis a place and a word."""
        names, around, card = dict(names), ONE, names.get(s.card, 0)
        if s.shared in names:
            card, names[s.share] = own = variables(its_card=self.cards, share=s.share.size)
            around = tie(names[s.shared], own).sum(*own)
        if s.high and s.high not in names:
            names[s.high], low = own = variables(its_place=int(s.high.size), in_place=s.width // s.low)
            around, names[s.cut] = around * (tie(names[s.cut], own) * self.masks(s.high.size, own[0])).sum(*own), low
        rest = [a for a in s.columns if a not in s.above and a != s.cut and a in names]
        word = pad + s.low * aff(names.get(s.cut, 0)) + flat_index(rest, map(names.get, rest))
        return around.inside(read(card, sum((2 ** s.at[a] * aff(names[a]) for a in s.places), aff(0)), word))

    def masks(self, n, index):
        return product(self.masks_on([n], [index]))

    def pieces_of(self, w):
        return [
            s for s in w.commitment.handle.long_rows.pieces[w.part] if self.own_region(w.commitment.handle, s.region)
        ]

    def own_region(self, c, region):
        """Finds c's region by name, since tensors that are fetched again get new regions."""
        [own] = (r for r in c.long_rows.regions if r.name == region.name)
        own.handle = c
        return own

    def body(self, leaf, names, near, read=None):
        if isinstance(leaf, Weight) and leaf.tiled:
            return [s.scale * self.entry_in_tiles(s, names, self.places_of(s)) for s in self.pieces_of(leaf)]
        return super().body(leaf, names, near, read)

    # Three sum-checks

    def on_tile_claim(self, claim):
        claim.held = self.take_term(claim.term)

    def padded_part(self, summand, names, wide, secret, factors, old, by):
        """All variables run on as far as later weights reach, and the public operands are 0 there."""
        dims = {
            wide.get(v, v): summand.own.get(a, summand.r.size - summand.shift - log2(self.cards)) + summand.shift
            for a, v in names.items()
            if v
        }
        public = [
            widened(
                self.under(
                    self.term(Term(1, [f]), names),
                    self.masks_on([a.size for a in names if a in f[1]], [v for a, v in names.items() if a in f[1]]),
                ),
                wide,
            )
            for f in summand.weights
        ]
        return self.summand(
            summand, dims, public, [secret], old=old, by=[*by, *self.folded(summand.weights, [Term(1, factors)])]
        )

    def over_columns(self, claim, s):
        w, names, wide = claim.w, self.naming((*claim.w.axes, *claim.first.own)), {}
        for leaf, how in claim.made.items():
            self.meanings[leaf] = (
                partial(lambda old, *index: self.factor(old, index), how)
                if hasattr(how, "axes")
                else lambda how=how: self.masks(how, 0)
            )
        if "pad" in names:
            self.meanings[claim.first.given[-1][0]] = partial(tie, 0)
        if s.cut:
            wide[names[s.cut]] = Var("wide", int(s.high.size) * s.width // s.low if s.high else 2 ** log2(s.cut.size))
        kept, pad = {a: names[a] for a in (*w.axes[: bool(w.card)], *claim.first.own)}, next(
            (2**at * names[a] for a, at in claim.first.own.items() if a not in w.axes), 0
        )
        on_rows = product(
            [
                *(self.term(Term(1, [f]), names) for f in claim.rows),
                *(self.masks(a.size, names[a]) for a in s.places if a in names),
            ]
        )
        index, vs = {a: wide.get(v, v) for a, v in names.items()}, [wide.get(v, v) for v in kept.values() if v]
        terms = [y.scale * on_rows * self.entry_in_tiles(y, index, self.places_of(y), pad) for y in self.pieces_of(w)]
        claim.sums = define("by column", vs, *(t.sum(*(v for v in t.free if v not in vs)) for t in terms))
        by = [claim.sums, self.leaf(w), *self.folded(claim.rows + claim.line, [claim.term])]
        claim.part = self.padded_part(claim.first, kept, wide, claim.sums(*vs), claim.first.given, [claim.held], by)

    def over_own_places(self, claim, own, on_word):
        """The claim's term parts into one for each piece."""
        part, [word], new = claim.part, on_word.free, []
        for s, summand in own:
            names = self.naming((s.card, *s.places))
            coef, *eqs = summand.given[len(claim.rows)], *summand.given[len(claim.rows) + 1 + bool(s.digit) :]
            self.meanings[coef[0]] = part.coef
            for (leaf, axes), (old, before) in zip(summand.given, claim.rows):
                if leaf is not old:
                    self.meanings[leaf] = lambda *index, s=s, old=old, axes=axes, before=before: self.factor(
                        old,
                        [
                            (
                                s.share.size * aff(index[0]) + dict(zip(axes, index)).get(s.share, 0)
                                if a == s.shared
                                else dict(zip(axes, index)).get(a, 0)
                            )
                            for a in before
                        ],
                    )
            for leaf, (a,) in eqs:
                v = self.var(a)
                self.meanings[leaf] = lambda i, v=v, t=(
                    eq_at(part.point[claim.at[a] :], v) if a in s.above else part.eq(v) if claim.w.card else tie(v, 0)
                ): t.at({v: i})
            X = self.places_of(s)
            s.by_place = define("by place", X.claim.free[:2], (on_word * X(*X.claim.free[:2], word)).sum(word))
            new.append(
                (
                    s,
                    summand,
                    names,
                    total(
                        self.under(
                            self.term(Term(1, summand.given), names),
                            self.masks_on([a.size for a in names], names.values()),
                        )
                        * self.entry_in_tiles(s, names, lambda *at: s.by_place(*at[:2]))
                    ),
                )
            )
        eqs = {
            x: None for t in (part.terms[0], on_word, *(t for *_, t in new)) for x in t.leaves if hasattr(x, "point")
        }
        for (s, summand, names, _), old in zip(
            new, self.trade(part.terms, [t for *_, t in new], by=[claim.sums, *(s.by_place for s, _ in own), *eqs])
        ):
            wide = {names[a]: Var(f"wide {n}", 2 ** log2(a.size)) for n, a in enumerate(s.places)}
            secret = self.entry_in_tiles(
                s, {a: wide.get(v, v) for a, v in names.items()}, lambda *at: s.by_place(*at[:2])
            )
            yield s, s.by_place, self.padded_part(summand, names, wide, secret, summand.given, [old], [])

    def weights_on_tiles(self, x, region, coefs, ks):
        """The sum of the tensors' coefficients x eq(their numbers) on their tiles, as a leaf; and for each tensor, the claim that gives its share."""
        factors = [
            define("factor of a label", [x.tile], (bit(k, 0, x.side) * x.number(n, x.side)).sum(x.side))
            for n, k in zip(range(x.bits), ks)
        ]
        shares, every = {}, product(f(x.tile) for f in factors)
        for s in dict.fromkeys(s for s, _ in coefs):
            i, L = region.shapes.index(s), self.label_of(s)
            n, bits = L.claim.free[1], s.bits - region.bits
            ones = [self.show(equal(x.hot(i) * f(x.tile), x.hot(i)), [f, x.past[i]], expand=2) for f in factors[bits:]]
            short = self.show(
                equal((eq_at(ks, n) * L(x.tile, n)).sum(n), x.hot(i) * product(f(x.tile) for f in factors[:bits])),
                [L, *eq_at(ks, n).leaves, *factors],
            )
            shares[s] = self.show(equal(short.terms[0], x.hot(i) * every), ones, [(short, -ONE)])
        C = define("coefficients", [x.tensor], *(tie(x.tensor, region.shapes.index(s)) * coef for s, coef in coefs))
        on = define("on tiles", [x.tile], (C(x.tensor) * x.hot(x.tensor) * every).sum(x.tensor))
        on.layers = on, C
        return on, shares

    def over_rows(self, c, region, summand, parts, on_word):
        x, ks, [word], card = self.region(region), parts[0][2].point, on_word.free, Var("card", self.cards)
        (row, high, low), on_card, old = (
            variables(**{a: int(summand.sizes.get(a, 1)) for a in ("row", "high", "low")}),
            eq_at(ks[len(ks) - log2(card.size) :], card),
            [],
        )
        rows = define("by place", vs := x.rows.claim.free[:2], (on_word * x.rows(*vs, word)).sum(word))
        for s, Y, part in parts:
            if region.bits:
                L = self.label_of(s)
                new = (
                    eq_at(ks[region.bits :], n := L.claim.free[1])
                    * L(x.tile, n)
                    * eq_at(ks, low)
                    * rows(card, (x.tile, low))
                )
            else:
                new = eq_at(ks, at := Y.claim.free[1]) * rows(card, s.first + at)
            eqs = {
                y: None
                for t in (part.terms[0], new)
                for y in t.leaves
                if hasattr(y, "point") and y not in on_card.leaves
            }
            old += self.trade(part.terms, [total(part.coef() * on_card * new)], by=[Y, self.places_of(s), rows, *eqs])
        if region.bits:
            on, shares = self.weights_on_tiles(x, region, [(s, part.coef()) for s, _, part in parts], ks[region.bits :])
            old = self.trade(
                old,
                [total(on(x.tile) * eq_at(ks, low) * on_card * rows(card, (x.tile, low)))],
                by=[*shares.values(), *on.layers],
            )
            public = [on((row, high)), eq_at(ks, low)]
        else:
            on = define(
                "on places",
                [i := Var("i", row.size * low.size)],
                *(
                    (tie(i, s.first + at) * part.coef() * eq_at(ks, at)).sum(at)
                    for s, Y, part in parts
                    for at in Y.claim.free[1:]
                ),
            )
            old = self.trade(old, [total(on(i) * on_card * rows(card, i))], by=[on])
            public = [on((row, low)), tie(high, 0)]
        return self.rows_part(
            c, summand, x.first, (card, row, high, low), [*public, on_card], on_word, old, [rows, x.rows]
        )

    def rows_part(self, c, summand, first, vs, public, on_word, old, by):
        (card, row, high, low), [word] = vs, on_word.free
        secret = (on_word * self.long_rows(c)(card, first + row, (high, low, word))).sum(word)
        part = self.summand(
            summand,
            dict(zip(("card", "row", "high", "low"), vs)),
            [t for t in public if t != ONE],
            [secret],
            old=old,
            by=by,
        )
        part.rows = first + row
        return part

    def on_tiled_columns(self, plain, closing, old, claims, flat):
        claims = [(claim, self.pieces_of(claim.w)[bool(s.digit)]) for claim, s in claims]
        parts, x = {c: self.column_parts(c, own) for c, own in plain.items()}, self.kept(closing[0])
        first, flat = self.old_columns(x, old), {y: self.flat_columns(s, y) for s, y in flat.items()}
        for claim, s in claims:
            if not s.digit:
                self.over_columns(claim, s)
        some = first or [*flat.values(), *(claim.part for claim, _ in claims)][0]

        summands, long = (yield "tiled_places", plain)["summands"], closing[0].long_rows
        vs = card, place, word = variables(card=self.cards, place=long.across // long.width, word=long.width)
        on_word, by_claim = eq_at(some.point, word), {
            claim: [(s, y) for (own, s), y in zip(claims, summands) if own is claim] for claim, _ in claims
        }
        placed = [y for claim, own in by_claim.items() for y in self.over_own_places(claim, own, on_word)]

        note = yield "tiled_rows", plain
        new = {
            c: [
                (
                    self.flat_rows(c, s, chunk, flat[chunk], on_word)
                    if chunk
                    else self.over_rows(c, region, s, [y for y in placed if y[0].region is region], on_word)
                )
                for s, (old, _, chunk) in note["new"].items()
                for region in c.long_rows.regions
                if region.name == old.name
            ]
            for c in closing
        }
        places = {c: self.place_part(c, s, parts[c], vs, on_word) for c, s in zip(plain, note["others"])}
        second = self.old_places(x, note["old"], first, vs, on_word)

        values = (yield "weight_values", plain)["values"]
        last = second or sum(new.values(), [])[0]
        self.new_weights(x, vs, on_word, last.eq(card) * eq_at(last.point, place), some.eps[0], first, second)
        yield "laid", values[closing[0]].buffer
        for c, array in values.items():
            if c in plain:
                self.to_values(c, array, places[c])
                continue
            (k, r, value), row = self.said_values(c, array), Var("any row", c.rows * self.cards)
            W = define(
                "weights on rows",
                [row],
                *(
                    (tie(row, part.rows) * part.coef() * part.eq(*part.rows.weights())).sum(*part.rows.weights())
                    for part in new[c]
                ),
            )
            eqs = {
                y: None
                for part in new[c]
                for v in part.dims
                if v not in (card, *part.rows.weights())
                for y in part.eq(v).leaves
            }
            self.trade(
                [t for part in new[c] for t in part.terms],
                [total(W((k, r)) * value)],
                by=[W, x.said[c], self.long_rows(c), x.weights, *eqs, *eq_at(last.point, place).leaves],
            )
