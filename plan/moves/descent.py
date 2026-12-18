# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Follows plan/terms.py and secret.py, which move a function's terms down to its tables and weights."""

from collections import Counter
from functools import cache, cached_property, partial

from plan.cuts import below, secrets_of
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import ONE, Claim, Var, aff, define, equal, product, tie, variables
from plan.moves.tensors import children, coefficients, flat_index, in_limbs, leaves_of
from plan.moves.weights import moved_to
from plan.program import log2
from plan.tensors import Map, Tensor, Term, Virtual, size


@cache
def ingredients(leaf):
    """All that an array of the folder was made from."""
    return frozenset(parts := leaves_of(leaf.made_of)).union(*map(ingredients, parts))


def reach(leaves, goes_on):
    found = dict.fromkeys(filter(goes_on, leaves))
    for leaf in (todo := list(found)):
        todo += (new := [x for x in children(leaf) if x not in found and goes_on(x)])
        found.update(dict.fromkeys(new))
    return list(found)


class Descent:
    expected, constants = None, ()

    @cached_property
    def waiting_terms(self):
        """The planner's terms that the equation holds."""
        return Counter()

    @cached_property
    def like_terms(self):
        """A sum of like terms -> these. The planner may drop it again, so they are traded only once it is used."""
        return {}

    @cached_property
    def twice(self):
        """A map -> the claim that two entries of one of its rows multiply to 0, unless they are the same entry."""
        return {}

    @cached_property
    def varying(self):
        """A table -> the claims on its varying forms."""
        return {}

    def folded(self, factors, terms):
        """The folder's arrays that must be unfolded to see these factors as a product of those in the terms."""
        old = set(leaves_of(terms))
        return list(
            map(
                self.leaf,
                reach([leaf for leaf, _ in factors], lambda x: x.made_of and (x not in old or old & ingredients(x))),
            )
        )

    def take_term(self, term):
        if not self.waiting_terms[term]:
            old = self.like_terms.pop(term)
            return self.trade(
                list(map(self.take_term, old)), [self.term(term)], by=self.folded(term.factors[-1:], old)
            )[0]
        self.waiting_terms[term] -= 1
        return self.term(term)

    def terms_to_near(self):
        self.waiting_terms += Counter()
        terms = [
            term for term in self.waiting_terms.elements() if any(leaf.reads & self.ticking for leaf, _ in term.factors)
        ]
        self.trade(
            *([self.term(term, near=near) for term in terms] for near in (False, True)),
            by=self.to_near(Tensor((), terms)),
        )

    def expect(self, old, by=()):
        """The planner's next terms are these terms of the equation."""
        assert self.expected is None
        self.expected = old, list(by)

    def on_terms(self, new, given, plain):
        if self.expected is None:  # A form's constant comes with the claim.
            assert not any(secrets_of(term.factors) for term in new)
            self.constants = [*self.constants, *new]
            return
        (old, by), self.expected = self.expected, None
        by += map(self.leaf, reach(leaves_of(given), lambda x: isinstance(x, Virtual) and not x.array))
        shorter = [term for term, other in zip(new, plain) if len(term.factors) < len(other.factors)]
        self.trade(
            old,
            list(map(self.term, new)),
            by=by + [self.hot(x) for x in leaves_of(shorter) if isinstance(x, Map) and size(x.source) > 1],
        )
        self.waiting_terms.update(term for term in new if secrets_of(term.factors))

    def hot(self, link):
        if link not in self.twice:
            M = self.data_of(link)
            d, p, q = variables(d=M.shape[0], p=M.shape[1], q=M.shape[1])
            [self.twice[link]] = self.law([], [equal(M(d, p) * M(d, q), tie(p, q) * M(d, p))])
        return self.twice[link]

    # Joining

    def on_rule(self, rule, weights):
        names = self.naming(rule.axes)
        self.expect(
            self.join(
                Claim(self.tensor(self.where_it_holds(rule))),
                *(self.term(Term(1, [f]), names) for f in weights.factors),
            )
        )

    # Steps without a message

    def on_folded_constant(self, made, term):
        self.trade([self.term(term)], [self.term(Term(1, [made]))], by=self.folded([made], [term]))

    def on_alike(self, term, parts):
        self.like_terms[term] = parts

    def on_collected(self, terms):
        self.expect(list(map(self.take_term, terms)))

    def on_substitute(self, claim, terms):
        """A tensor with its own way onward only moves brackets, so both sides unfold to the stored tensors below it."""
        leaf = claim.factors[0][0]
        more = (
            reach(
                children(leaf) + leaves_of(terms),
                lambda x: isinstance(x, Virtual) and not (x.array and x in below(leaf)),
            )
            if leaf.onward
            else []
        )
        self.expect([self.take_term(claim)], [*map(self.leaf, [leaf, *more]), *self.newly_given()])

    def on_jointly(self, terms, claims):
        leaf = claims[0].factors[0][0]
        more = reach(leaves_of(terms), lambda x: isinstance(x, Virtual) and x not in below(leaf))
        self.expect(
            list(map(self.take_term, claims)), [*map(self.leaf, [leaf, *leaf.opens, *more]), *self.newly_given()]
        )

    def on_shrunk(self, terms, claim):
        leaf = claim.factors[0][0]
        old = [claim, *leaf.definition.terms]
        self.expect(
            [self.take_term(claim)], [self.leaf(leaf), *self.folded([f for term in terms for f in term.factors], old)]
        )

    @cached_property
    def given_by(self):
        """What unfolds the arrays that a tensor's own way onward has made."""
        return []

    def newly_given(self):
        by, self.given_by = self.given_by, []
        return by

    def on_given(self, leaf):
        self.given_by.append(self.leaf(leaf))

    def on_unit(self, leaf, left, right, plus):
        def meaning(*index):
            by = dict(zip(leaf.axes, index))
            return (
                tie(*(flat_index(axes, map(by.get, axes)) + n for axes, n in ((left, 0), (right, int(plus)))))
                if left
                else ONE
            )

        self.meanings[leaf] = meaning

    def on_digits(self, spans, digits, exists=None):
        """eq at a point is the product of eq on the index's digits. If these can spell more, 'exists' is 1 where they spell an index."""
        (low, high), whole = digits, self.meanings[spans]
        m = log2(low.axes[0].size)
        for leaf, ks in (low, whole.point[:m]), (high, whole.point[m:]):
            self.meanings[leaf] = eq_leaf(ks, leaf.axes[0].size) if ks else lambda *_: ONE
        parts = [self.meanings[leaf] for leaf in digits if leaf.axes[0].size > 1]
        if exists is None:
            self.given_by += [whole, *parts]
            return
        (a, b), (i, j), wide = (
            self.vars(exists.axes),
            variables(i=whole.shape[0], j=size(exists.axes)),
            eq_leaf(whole.point, size(exists.axes)),
        )
        self.meanings[exists] = define("exists", [a, b], tie(i, (a, b)).sum(i))
        apart = equal(wide(j) * tie(j, (a, b)), parts[0](b) * parts[1](a) * tie(j, (a, b)))
        self.given_by += [
            self.meanings[exists],
            self.show(equal(whole(i), wide(i)), [whole, wide]),
            self.show(apart, [wide, *parts]),
        ]

    def on_weights_claim(self, claim, weights):
        leaf = claim.factors[0][0]
        a, b = (self.term(Term(1, [f]), self.naming(leaf.axes)) for f in weights)
        self.claim_weights(
            leaf, a, b, [self.take_term(claim)], self.folded(weights, [claim]), in_limbs(leaf) and self.on_limbs(leaf)
        )

    def claim_weights(self, leaf, a, b, old, by, on_limb, rides=None):
        same, (card, row, _) = self.in_commitment(leaf, names := self.naming(leaf.axes))
        lines = leaf.columns[: len(leaf.columns) - len(leaf.line)]
        line, col = (flat_index(axes, map(names.get, axes)) for axes in (lines, leaf.line))
        a, b = (
            self.under(x, self.masks_on([axis.size for axis in axes], map(names.get, axes)))
            for x, axes in ((a, leaf.axes[: len(leaf.rows + lines)]), (b, leaf.axes[len(leaf.rows + lines) :]))
        )
        self.resume(
            (partial(self.ride_rows, rides) if rides else self.claim_rows)(
                leaf.commitment.handle,
                leaf.part,
                a if leaf.card else (same * a).sum(*self.vars(leaf.rows)),
                b,
                old,
                (card, aff(row) * size(lines) + line, col),
                size(lines),
                on_limb,
                by=[self.leaf(leaf), *by],
            )
        )

    @cache
    def flat(self, term, axes, v):
        """A term on these axes, as one on a variable that runs over them all."""
        vs = self.vars(axes)
        return (
            term.at({vs[0]: v})
            if len(vs) == 1
            else define("flat", [i := Var("flat", v.size)], (tie(i, vs) * term).sum(*vs))(v)
        )

    def on_form_claim(self, claim, weights, taken):
        form, old = claim.factors[0][0], self.take_term(claim)
        t, names = form.table, self.naming(form.table.axes)
        under = [
            self.under(self.term(Term(1, [f]), names), self.masks_on([a.size for a in axes], map(names.get, axes)))
            for f, axes in zip(weights, (t.j1 + t.j2 + t.slots, t.along, t.lanes))
        ]
        self.form_claim(form, old, under, taken, lambda: self.folded(weights, [claim]))

    def form_claim(self, form, old, weights, taken, further):
        t, (theta, *others) = form.table, weights
        v, names, plane = self.axes(t.handle), self.naming(t.axes), self.plane_of(form)
        flats = [self.flat(w, axes, x) for w, axes, x in zip(others, (t.along, t.lanes), (v.a, v.lane))]
        z, (j1, j2, slot) = self.row_values(t.handle, taken, *flats), map(self.vars, (t.j1, t.j2, t.slots))
        by = [
            self.leaf(form),
            z,
            *further(),
            *(x for w, flat in zip(others, flats) for x in flat.leaves if x not in w.leaves),
        ]
        if t.abreast != size(t.slots):
            return self.claim_cut_anew(form, theta, others, flats, z, old, by)
        if t.abreast != t.handle.slots:  # the copy of such a table
            slot, j1 = self.vars(t.j1[:1]), self.vars(t.j1[1:])

        def under(on_plane, plane, constant):
            """The claim for a form with these coefficients."""
            return [
                (theta * on_plane * z(names[t.card], j1, j2, aff(slot) * t.width + plane)).sum(
                    *self.vars([t.card]), *j1, *j2, *slot, plane
                ),
                product([theta, *others, constant]).sum(*self.vars(t.axes)),
            ]

        constants, self.constants = self.constants, ()
        if form.varying and self.p.nothing and not t.varying.coefs.reads:
            (_, *chunk, planes), source = t.varying.axes, self.leaf(coefficients(t))
            plane = Var("its plane", planes.size - 1)
            on_bits, constant = under(
                self.told_planes(source)(*(at := (~min(form.coefs), *map(names.get, chunk))), 1 + plane),
                plane,
                source(*at, 0),
            )
            self.trade(
                self.trade([old], [on_bits, constant], by=[*by, self.told_planes(source)])[1:],
                list(map(self.term, constants)),
                by=[source, *by],
            )
        elif form.varying:
            self.varying.setdefault(t, []).append((~min(form.coefs), under, old, by))
        else:
            on_bits, constant = under(on_plane := self.plane_weights(form, plane), plane, self.constant_of(form))
            self.trade(
                [old],
                [on_bits] * bool(form.coefs) + [constant] * bool(form.c0),
                by=by + [x for x in on_plane.leaves if x.claim],
            )

    @cache
    def told_planes(self, source):
        """The tape reads these, however many they are."""
        leaf = define("coefficients", source.move[2], source(*source.move[2]))
        leaf.shown, leaf.veiled = True, False
        return leaf

    def number(self, x):
        return x * ONE

    def constant_of(self, form):
        return self.number(form.c0)

    def recut(self, t):
        return [self.natural(t, self.near(t.handle))] * 2

    def claim_cut_anew(self, form, theta, others, flats, z, old, by):
        """The term passes through one variable for j2 and the slot, of which the table and the engine have different digits."""
        v, plane, (X, laid) = self.axes((t := form.table).handle), self.plane_of(form), self.recut(t)
        groups, k, on_plane = (
            [*map(self.vars, ([t.card], t.j1, t.j2 + t.slots))],
            Var("any slot", size(t.j2 + t.slots)),
            self.plane_weights(form, plane),
        )
        on_slot = define("on slots", [v.card, v.j1, k], *moved_to(theta, [v.card, v.j1, k], groups))
        on_bits = (
            on_slot((v.side, v.c), v.j1, k)
            * on_plane
            * product(flats)
            * X(v.digits[:3], v.c, t.width * k + plane, v.lane)
        )
        new = [on_bits.sum(*on_bits.free)] * bool(form.coefs) + [
            product([theta, *others, self.constant_of(form)]).sum(*self.vars(t.axes))
        ] * bool(form.c0)
        self.trade([old], new, by=[on_slot, *by, *(x for x in on_plane.leaves if x.claim)])
        if form.coefs:
            on_z = on_slot(v.card, v.j1, (v.j2, v.slot)) * on_plane * z(v.card, v.j1, v.j2, t.width * v.slot + plane)
            self.trade(new[:1], [on_z.sum(*on_z.free)], by=[laid, z])

    # Sum-checks

    def on_moves(self, rows, planned):
        parts = []
        for (s, folds, at), (term, cut, groups) in zip(rows, planned):
            names, distinct = self.naming(cut), {fold: group for group, fold in folds.items()}
            dims = {names[v]: at[v] + s.shift if v in at else s.r.size - log2(v.size) for v in cut if v.size > 1}
            operands, twins = {}, []
            for fold, group in distinct.items():
                if (
                    x := self.term(Term(1, group), names)
                ) in operands.values():  # Equal folds that the planner keeps apart have a mask each.
                    twins.append(define("equal fold", x.free, x))
                    x = twins[-1](*x.free)
                operands[fold] = x
            public, hidden = (
                [self.term(Term(1, [f]), names) for f in s.weights if (f in s.hidden) == is_hidden]
                for is_hidden in (False, True)
            )
            secret = [operands[folds[g]] for g in groups if g in folds] + hidden
            parts.append(
                self.summand(
                    s,
                    dims,
                    self.live_operands(public, secret),
                    secret,
                    old=[self.take_term(term)],
                    by=self.folded(s.weights, [term]) + twins,
                )
            )
            parts[-1].naming, parts[-1].twins = names, twins
        for (s, *_), part in zip(rows, parts):
            for i in range(len(part.secret)):
                fields = yield "moved", s
                self.meanings[fields["coef"]] = partial(entry_of, part.coefs[i], [])
                for leaf, (v,) in fields["point"]:
                    self.meanings[leaf] = part.weights(part.naming[v])
                self.expect([part.terms[i]], part.twins)

    def on_varying(self, t, s):
        """The claims on a table's varying forms are the product of the coefficients and of values that are linear in its bits."""
        (forms, *chunk, planes), claims = t.varying.axes, self.varying.pop(t)
        i, j, n, plane = variables(
            **{
                "the form": forms.size,
                "the chunk": size(chunk),
                "the number": planes.size,
                "its plane": planes.size - 1,
            }
        )
        own_chunk, source = self.vars(t.j1) if chunk else (), self.leaf(coefficients(t))
        coefs = define(
            "coefficients",
            [i, j, n],
            (tie(j, self.vars(chunk)) * source(i, *self.naming(chunk).values(), n)).sum(*self.vars(chunk)),
        )
        if not s:  # The verifier reads these, however many they are.
            coefs.shown, coefs.veiled = True, False

        def under(weights):
            return [
                x
                for form, terms, *_ in claims
                for x in terms(weights(form, own_chunk, 1 + plane), plane, weights(form, own_chunk, 0))
            ]

        old, by, weights = [claim[2] for claim in claims], [coefs, *(x for *_, more in claims for x in more)], coefs
        if s:
            values = define("values", [i, j, n], *under(lambda *index: product(map(tie, (i, j, n), index))))
            part = self.summand(
                s, {"form": i, "j1": j, "plane": n}, [], [coefs(i, j, n), values(i, j, n)], old=old, by=[values, *by]
            )
            coef, *points = (yield "varied", t)["weights"]
            self.meanings[coef] = partial(entry_of, part.coefs[0], [])
            for leaf, v in zip(points, [i, *[j] * bool(chunk), n], strict=True):
                self.meanings[leaf] = lambda *index, v=v, axes=leaf.axes: part.eq(v).at({v: flat_index(axes, index)})
            self.expect(part.terms[:1], [coefs, source])
            weights = define("weights", [i, j, n], part.coefs[1] * part.eq(i, j, n))
            old, by = part.terms[1:], [values, weights]
        self.trade(old, under(weights), by=by)


def entry_of(term, vs, *index):
    return term.at(dict(zip(vs, index)))
