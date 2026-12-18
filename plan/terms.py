# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The terms of the verifier's equation that come from a function's rules (PROTOCOL.md, section 3).

Terms wait until a tick needs them. Then sum-checks move them down, many in one instruction,
until the engine can take them.
"""

from collections import Counter
from contextlib import contextmanager, nullcontext
from copy import copy
from functools import cache
from math import inf, prod

from plan import cuts, order, slopes
from plan.copies import unmade
from plan.cuts import canonical, classes, secrets_of, split, weights_of, with_secrets
from plan.equation import Summand
from plan.folds import (
    Folder,
    digits,
    expanded,
    fold_time,
    is_vector,
    live,
    local_room,
    local_size,
    substitute,
    variables_of,
)
from plan.large import Large
from plan.program import log2, row_major
from plan.rationals import times
from plan.rooms import flat, held_by, is_roomy, masks_of, meet, switched_by, switches, usual
from plan.tensors import (
    Axis,
    Form,
    Implicit,
    Map,
    Masks,
    Ones,
    Public,
    Term,
    Virtual,
    Weight,
    among,
    confined,
    has_masks,
    holds_draws,
    joined_axes,
    names_masks,
    own_sizes,
    size,
    sizes,
    spread,
    union,
    unmasked,
)
from plan.tiles import Claim

MOST_OPERANDS = 8  # of a summand
SHARED = 2**13  # In a one-time schedule, terms name their common fold of so long a constant; in toys of half that.


def public(array, *axes):
    return Public(axes, array=array.reshape(**sizes(axes[array.per_card :]))), axes


def title(term):
    return " x ".join(leaf.name.replace("/", ".") for leaf, _ in secrets_of(term.factors))


def unseen(term, begun):
    """Its masks that no loop meets. Claims on tiles read theirs, and the first entry of those named in 'begun' is live."""
    fixed = [f for f in term.factors if isinstance(f[0], Map) and not f[0].source]
    others = [f for f in term.factors if f not in fixed]
    axes = [(a.size, a.size > 1 or getattr(leaf, "tiled", False)) for leaf, _ in others for a in leaf.axes]
    on, own = switches(n for n, seen in axes if seen), own_sizes(others)
    return {m.unit or m for n, seen in axes if not seen for m in masks_of(n)} - on or any(
        (m.unit or m) not in on and (i or m.name not in begun)
        for leaf, variables in fixed
        for a, v, i in zip(leaf.target, variables, leaf.indices())
        for m in masks_of(a.size) - masks_of(own.get(v))
    )


class Terms:
    aligned = 2**24  # Cuts of up to so many entries take their rounds from the others.

    def __init__(self, program, engine, balance=False):
        self.p, self.engine, self.balance = program, engine, balance
        self.folder = Folder(program)
        self.terms = {}  # secret factors -> the terms that have just these
        self.met = set()  # the rules that have joined
        self.fresh = set()  # vectors of coins, and of eq at coins, from this tick
        self.points = {}  # table -> such vectors by axis, with which its latest such claim weighs places and lanes
        self.last_call, self.at_hand = 0, set()  # the line of the model's latest call, and the buffers used since
        self.moves, self.read = [], set()
        self.begun = set()  # names of masks whose first entry the one-time program shows to be 1
        self.packed = {}  # weights, laid out by live sizes
        self.large = Large(self, engine.settings.large if engine and not program.once else 0)

    def add(self, terms):
        plain = [unmasked(t) if self.p.nothing else t for term in terms for t in expanded(term)]
        for term in self.p.note("terms", list(map(canonical, plain)), given=terms, plain=plain):
            if not size(term.variables):
                raise ValueError(f"{term} has an empty axis")
            if self.folder.masked and unseen(term, self.begun):
                raise ValueError(f"{term} has a mask on a single entry")
            secrets = secrets_of(term.factors)
            if not secrets:
                self.end(term)
                continue
            self.terms.setdefault(secrets, []).append(term)
            if len(secrets) == 1 and isinstance(form := secrets[0][0], Form):
                axes = live(form.table.along + form.table.lanes)
                vectors = [
                    (leaf, vs)
                    for leaf, vs in term.factors[1:]
                    if set(vs).intersection(axes) and not isinstance(leaf, Masks)
                ]
                if all(leaf in self.fresh for leaf, _ in vectors) and sorted(vs[0] for _, vs in vectors) == sorted(
                    axes
                ):
                    self.points[form.table] = {vs[0]: leaf for leaf, vs in vectors}

    def hidden(self, factors):
        """Whether the verifier can't evaluate these public factors yet."""
        return holds_draws(factors) or self.large.within(factors)

    def end(self, term):
        parts = list(map(canonical, unmade(term, self.large.opens))) if self.hidden(term.factors) else [term]
        if parts != [term]:
            self.p.note("waits", term, parts=parts)
        for term in parts:
            if self.large.within(term.factors):
                self.large.add(term)
            elif self.hidden(term.factors):
                self.engine.on_draws.add(
                    lambda term=term: [
                        self.expect_use(use, term)
                        for leaf, _ in term.factors
                        if leaf.draw_of
                        for use in leaf.draw_of.use(self.folder, term)
                    ]
                )
            elif self.p.once and any(leaf.bulk >= SHARED >> self.p.header["toy"] for leaf, _ in term.factors):
                made = self.folder.evaluate([term], ())
                self.engine.constant(self.laid(self.p.note("folded_constant", made, term=term), ()))
            else:
                self.engine.constant(self.array([term], ()))

    def array(self, terms, axes):
        """The sum of the terms, on these axes. Each card sees its own part if the first is theirs."""
        return self.laid(self.folder.evaluate(terms, axes), axes)

    def laid(self, factor, axes):
        card = axes[0] if axes and axes[0].is_card else None
        a = self.folder.view(factor, card)
        return a.reshape(**{v: a.axes.get(v, v.size) for v in axes[bool(card) :]})

    def evaluate(self, tensor, axes, view=False, unmet=False):
        """With 'unmet' the array may lack masks of these axes, since the caller lays them on, or only the prover reads it."""
        among(axes, [a for a in tensor.axes if a.size > 1 or a in axes])
        unmet or has_masks(tensor.terms, axes)
        names_masks(tensor, axes)
        if (
            self.folder.masked
            and not tensor.reads
            and any(unseen(t, self.begun) for term in tensor.terms for t in expanded(term, axes, fully=True))
        ):
            raise ValueError(f"{tensor.terms} have a mask on a single entry")
        found = self.array(tensor.terms, axes)
        if not (view or tensor.reads) and masks_of(found.size) - held_by(found.buffer):  # Only the view has them.
            found = self.p.sum(tuple(found.axes), found)
        self.p.frozen.add(found.buffer)
        return found

    # Joining

    def coins(self, *axes):
        vector = public(self.engine.eq_coins(i=size(axes)), *axes)
        self.fresh.add(vector[0])
        return vector[0]

    def join(self, rule, point):
        """Adds the rule, weighed by a fresh coin and a vector for each axis. Those that point lacks are drawn."""
        axes = [a for a in rule.axes if a.size > 1]
        point.update({a: self.coins(a.sized(int(a.size))) for a in axes if a not in point})
        if not self.fresh.issuperset(own := [point[a] for a in axes]) or len({*own}) < len(own):
            raise ValueError("a rule needs fresh coins of its own on each axis")
        self.met.add(rule)
        weights = Term(1, ((self.coins(), ()), *((point[a], (a,)) for a in axes)))
        if hasattr(rule, "paged") and self.engine.settings.read_at_join:
            for leaf in (x for x, _ in weights.factors if x not in self.read and x.array.buffer.name.startswith("coins.")):
                self.read.add(leaf)
                self.p.sum(self.p.field("joined"), leaf.array)
                self.p.lines[-1].must = "pv"
        holds = getattr(rule, "holds", None) or joined_axes(rule.axes, rule.terms, meet)
        terms = [
            confined(term.times(weights), holds, holds) for term in self.p.note("rule", rule, weights=weights).terms
        ]
        self.expect_zero(terms, "rule on " + ", ".join(map(title, terms)))
        self.add(terms)

    def point_for(self, rule, beside):
        """Coin vectors for a rule: those of a term beside it with the same factors, so that they share folds,
        or those of a claim on its table, whichever saves more."""
        terms = [t for term in rule.terms for t in expanded(term, rule.axes)]
        leaves = {leaf for term in terms for leaf, _ in term.factors}
        forms = [f for term in terms for f in term.factors if isinstance(f[0], Form) and f[0].table in self.points]
        form, variables = max(forms, key=lambda f: cuts.point_time(f[0].table), default=(None, ()))
        if alike := [term for term, secrets in beside if not leaves.isdisjoint(secrets)]:
            term = max(alike, key=lambda term: sum(size(leaf.axes) for leaf, _ in term.factors if leaf in leaves))
            if not form or cuts.point_time(form.table) < sum(
                cuts.read_time(leaf) for leaf, _ in secrets_of(term.factors) if leaf in leaves
            ):
                return {leaf.axes[0]: leaf for leaf, _ in reversed(term.factors) if leaf in self.fresh and leaf.axes}
        if form:
            return {v: vector for a, v in zip(form.axes, variables) if (vector := self.points[form.table].get(a))}

    def middle(self, a):
        """Where a whole tensor's axes part into rows and columns."""
        labels = [cuts.blocks(a)[axis] for axis in a.axes]
        return min(
            range(1, len(a.axes)),
            key=lambda i: (size(a.axes[1:i]) + size(a.axes[i:])) * (16 if labels[i - 1] == labels[i] else 1),
        )

    def thirds(self, a):
        """Its axes but the card's: runs of rows, a run, and columns. A long axis is cut into runs if the second are None."""
        most, rows = self.engine.settings.ring, a.axes[1:]
        if run := getattr(a, "period", None):
            i, j = rows.index(run[0]), rows.index(run[-1]) + 1
        else:
            for widest in 4 * most, 16 * most:  # An axis with a room can't be cut.
                j = max(self.middle(a) - 1, min((j for j in range(len(rows)) if size(rows[j:]) <= widest), default=0))
                i = min(i for i in range(j + 1) if size(rows[i:j]) <= most // 2)
                if size(rows[:i]) <= most or not is_roomy(size(rows)):
                    break
            if (
                j - i > 1 and is_roomy(size(rows[j - 1 : j])) and not getattr(a, "reach", None)
            ):  # This axis may number runs, if they get fewer so.
                start = min(k for k in range(j) if size(rows[k : j - 1]) <= most // 2)
                if size(rows[:start]) * size(rows[j - 1 : j]) < size(rows[:i]):
                    return (*rows[:start], rows[j - 1]), rows[start : j - 1], rows[j:]
        few = most // (
            2 if most % int(size(rows[i:j])) else 16
        )  # A cut across such axes would give the verifier dense weights.
        return (
            (rows[:i], rows[i:j], rows[j:])
            if run or size(rows[:i]) <= max(size(rows[i:j]), few) or is_roomy(size(rows))
            else (rows[:j], None, rows[j:])
        )

    def runs_of(self, a, high, low):
        """With their parts, and the distance of a run's rows."""
        if low and high and a.axes.index(high[-1]) > a.axes.index(low[-1]):
            return size(high), size(high[-1:])
        return low is not None and is_roomy(size(a.axes)) and (size(high), None)

    def join_wholes(self, wholes):
        parts, short = [self.thirds(a) for a, _ in wholes], self.engine.settings.ring // 4
        on_card, weights = self.engine.whole_by_ring(
            [
                (
                    a.array.reshape(row=a.array.size // size(columns), col=size(columns)),
                    short if low is None else size(low),
                    2**bits,
                    getattr(a, "reach", None),
                    self.runs_of(a, high, low),
                )
                for (a, bits), (high, low, columns) in zip(wholes, parts)
            ]
        )
        self.p.note("ring", [a for a, _ in wholes], parts=parts, short=short, **self.engine.last_whole)
        for (a, _), (high, low, columns), (w3, w2, w1) in zip(wholes, parts, weights):
            if low is None:
                w3, w2, low = (
                    self.p.sum("run i", w3.rename(i="run"), w2).reshape(i=w3.size * short).slice("i", 0, size(high)),
                    self.p.const(1),
                    (),
                )
            factors = public(w3, *high), public(w2, *low), public(w1, *columns)
            self.add(
                [Term(1, ((self.p.note("whole", a, factors=factors), a.axes), public(on_card, a.axes[0]), *factors))]
            )

    # A tick

    def settle(self, tables, commitments, rules, wholes, past=()):
        """Steps 2 and 3 of a tick. Afterwards no term reads these tables or weights, or the stored tensors in past."""
        self.fresh, self.points = set(), {}  # Earlier coins precede root A, so no rule may use them.
        if wholes:
            self.join_wholes(wholes)
        self.at_hand = {buffer for line in self.p.lines[self.last_call :] for buffer in line.reads["p"]}
        self.at_hand.update(leaf.array.buffer for leaf in past)
        closing, past = {*tables, *commitments}, set(past)

        @cache
        def needed(secrets):
            return any(leaf.reads & closing or past & (cuts.below(leaf) | {leaf}) for leaf, _ in secrets)

        self.move_down(rules, needed)
        for secrets, own in [*self.terms.items()]:
            if secrets[0][0].collects and own[1:] and not secrets[1:]:
                self.add(self.p.note("collected", self.add_alike(self.take([*own]), variables_of(secrets))))
        self.folder.forget()

    def move_down(self, rules, needed):
        """Joins the rules, and moves all terms whose secret factors are needed."""
        rules = [
            (rule, [t for term in rule.terms for t in expanded(term, rule.axes) if needed(secrets_of(t.factors))])
            for rule in rules
        ]
        moves, common = [], {}
        while (terms := [t for secrets, own in self.terms.items() if needed(secrets) for t in own]) or rules or moves:
            due, groups = order.ready(rules, terms, [term for term, _ in moves], self.engine.settings.together)
            beside = due and with_secrets(term for term in terms if not order.on_table(term))
            for item in due:
                rules.remove(item)
                self.join(item[0], self.point_for(item[0], beside) or common)
            for group in groups:
                moves += self.advance(self.take(group))
            if not due and not groups:
                more = order.followers(moves, terms, self.at_hand, self.folder.reuse)
                self.sumcheck(moves + list(zip(self.take(more), more.values())))
                moves = []
        self.folder.forget()

    def take(self, terms):
        for term in terms:
            self.terms[secrets := secrets_of(term.factors)].remove(term)
            if not self.terms[secrets]:
                del self.terms[secrets]
        return terms

    def advance(self, terms):
        """Takes like terms one step on. Returns (term, cut) for those that need a sum-check."""
        secrets = secrets_of(terms[0].factors)
        leaf, fewer = secrets[0][0], terms

        def block(v):
            holders = tuple(v in variables for _, variables in secrets)
            return (holders, v.is_card and sum(holders) == 1) if secrets[1:] else cuts.blocks(leaf)[v]

        for variables in classes(variables_of(secrets), block):
            fewer = self.add_alike(fewer, variables, 2**22)
        if isinstance(leaf, Virtual) and leaf.jointly:
            self.add(self.p.note("jointly", leaf.jointly(fewer), claims=fewer))
            return []
        if secrets[1:]:
            together = leaf.lazy and len(fewer) > 1  # Their claims on the lazy product can then be added.
            return [
                (
                    term,
                    cuts.with_lanes(
                        term, cuts.product_cut(term.factors, together)[1] or cuts.product_cut(term.factors)[1]
                    ),
                )
                for term in fewer
            ]

        if leaf.follows:
            saving, mend, fewer = 0, [], self.add_alike(fewer, (leaf.card, *cuts.home(leaf).along))
        elif isinstance(leaf, Virtual):
            saving, mend = cuts.savings(fewer, self.at_hand)
            saving = inf if leaf.gathers and leaf.array else saving
        else:
            saving, mend = inf if isinstance(leaf, (Weight, Implicit)) else 0, [
                term for term in fewer if cuts.awkward(term)
            ]
        if fewer[1:] and saving > cuts.round_time(leaf):
            ways = [(*cuts.claims_cut(claims, self.folder.reuse), claims) for claims in (fewer, terms)]
            time, cut, claims = min(ways, key=lambda way: way[0])
            if time < saving:
                return (
                    self.advance(self.add_alike(claims, leaf.axes))
                    if cut is None
                    else [(claim, cut) for claim in claims]
                )
        drawn = [term for term in fewer if term not in mend and self.hidden(term.factors) and cuts.last_fold(leaf)]
        for term in fewer:
            if term not in mend + drawn:
                self.hand_on(term)
        return [(term, cuts.claims_cut([term], self.folder.reuse)[1]) for term in mend] + [
            (term, cuts.drawn_cut(term, self.hidden)) for term in drawn
        ]

    def add_alike(self, terms, variables, limit=inf):
        """Adds up terms whose weights differ only on these variables, where that takes at most limit entries."""
        groups, sums, orders = {}, [], {}
        for term in terms:
            weights = [
                (has, orders.setdefault(frozenset(Counter(factors).items()), factors))
                for has, factors in weights_of(term)
            ]
            others = sorted(
                (id(leaf), vs) for has, factors in weights if not has.issubset(variables) for leaf, vs in factors
            )
            groups.setdefault((secrets_of(term.factors), *others), []).append((term, weights))
        for group in groups.values():
            first, own = group[0]
            common = [w for w in own if not w[0].issubset(variables) or all(o.count(w) == 1 for _, o in group)]
            unlike = [[w for w in weights if w[0].issubset(variables) and w not in common] for _, weights in group]
            axes = tuple(v for v in variables if any(v in has for weights in unlike for has, _ in weights))
            if len(group) == 1 or local_room(axes) > limit:
                sums += [term for term, _ in group]
                continue
            parts = [Term(term.coef, sum((fs for _, fs in weights), ())) for (term, _), weights in zip(group, unlike)]
            if (
                self.p.nothing
            ):  # A part without a weight on an axis counts everywhere, not only where the others are live.
                parts = [
                    Term(
                        x.coef,
                        x.factors
                        + tuple((Ones(v.base.sized(int(v.size))), (v,)) for v in axes if v not in x.variables),
                    )
                    for x in parts
                ]
            factors = sum((fs for _, fs in common), secrets_of(first.factors))
            sums.append(
                self.p.note(
                    "alike", Term(1, (*factors, self.folder.evaluate(parts, axes))), parts=[term for term, _ in group]
                )
            )
        return sums

    def hand_on(self, claim):
        """Replaces a stored tensor by its definition, or gives a claim on a table or weights to the engine."""
        leaf, weights, made = claim.factors[0][0], weights_of(claim), []
        assert isinstance(leaf, Virtual) or not self.hidden(claim.factors), f"a claim on {leaf} holds drawn places"

        def factors_on(axes, scaled):
            return sum((fs for has, fs in weights if has.intersection(axes) or scaled and not has), ())

        def on(axes, scaled=False):
            made.append(self.folder.evaluate([Term(claim.coef if scaled else 1, factors_on(axes, scaled))], axes))
            a, own = self.laid(made[-1], axes), sizes(leaf.axes)
            if any(masks_of(n) - masks_of(a.axes.get(v, n)) for v, n in own_sizes(made[-1:]).items()):
                raise ValueError(f"a weight on {leaf} has a mask that its array lacks")
            a = a.but(axes={v: meet(n, own[v]) for v, n in a.axes.items()})
            if any(
                min(m.room, (m.unit or m).room) > 1 for v, n in a.axes.items() for m in masks_of(n) - masks_of(own[v])
            ):  # It weighs only a part of what is live.
                return self.p.sum(
                    self.p.zero(self.p.field("wider", a.per_card, **{v: own[v] for v in a.axes})), a, add=True
                )
            held = {m for m in held_by(a.buffer) if len(a.axes) < 2 or (m.unit or m).room == 1}
            if any(masks_of(n) - masks_of(own[v]) - held for v, n in a.axes.items()):
                raise ValueError(f"a weight on {leaf} would lose its mask")
            self.p.trusted.update((a.buffer, m) for v, n in a.axes.items() for m in masks_of(n) - masks_of(own[v]))
            inner = any(is_roomy(step) and not is_roomy(a.strides[v]) for v, step in row_major(a.axes).items())
            if inner:
                key = repr((a.view(a.axes), [sorted(m.name for m in masks_of(n)) for n in a.axes.values()]))
                return self.packed.get(key) or self.packed.setdefault(key, self.p.copy(tuple(a.axes), a))
            return a

        if isinstance(leaf, Virtual):
            terms = leaf.onward(claim) if leaf.onward else substitute(claim, 0)
            self.expect_zero([Term(times(claim.coef, -1), claim.factors), *terms], f"store of {leaf}")
            self.p.note("substitute", claim, terms=terms)
            self.add(terms)
        elif isinstance(leaf, Implicit):
            arrays = [on(axes, scaled=not i) for i, axes in enumerate(leaf.groups)]
            self.p.note("implicit_claim", claim, weights=made)
            leaf.take(*arrays)
        elif isinstance(leaf, Weight) and leaf.tiled:
            self.engine.claim_tiles(leaf.commitment.handle, self.p.note("tile_claim", Claim(self, claim)))
        elif isinstance(leaf, Weight):
            rows = leaf.axes[: len(leaf.axes) - len(leaf.line)]
            fill = self.p.filled if self.p.nothing and type(leaf.array.buffer.n) is int else lambda x: x
            if masks_of(leaf.array.buffer.n) and not self.p.toy:
                raise ValueError(f"{leaf} has masks, and no tiles")
            a, b = fill(on(rows, scaled=True)), fill(on(leaf.line))
            a, cut, by_column = flat(self.p, a, "row"), (leaf.card, *leaf.line), None
            if (
                leaf.card
                and (folded := self.folder.reuse((claim.factors[0], *factors_on(rows, True)), cut))[0][0] is not leaf
                and not leaf.on_limb  # That sum has lost the limbs.
            ):
                by_column = flat(self.p, fill(self.array([Term(claim.coef, folded)], cut)), "col")
            self.engine.claim_rows(
                leaf.commitment.handle,
                leaf.part,
                a if leaf.card else a.share("row", self.p.cards),
                flat(self.p, b, "col"),
                by_column,
                leaf.on_limb and self.p.const(leaf.on_limb).rename(i="limb"),
            )
            self.p.note("weights_claim", claim, weights=made)
        else:
            t = leaf.table
            if max(leaf.coefs, default=0) >= t.width:
                raise ValueError(f"{leaf} has a plane past its table's")
            if leaf.varying and {t.varying.axes[0], t.varying.axes[-1]} & {*claim.variables}:
                raise ValueError(f"a rule on {leaf} has an axis of its coefficients")
            total = spread(
                Term(claim.coef, claim.factors[1:]), [a for a in leaf.axes if not any(a in has for has, _ in weights)]
            )
            total = confined(total, leaf.axes, leaf.axes)
            if leaf.c0:
                self.add([Term(times(total.coef, leaf.c0), total.factors)])
            if self.engine.is_paged(t.handle):
                return self.claim_pages(claim, on, factors_on, made)
            theta = t.on_slots(on((t.card, *t.j1, *t.j2, *t.slots), scaled=True))
            planes = self.p.const([leaf.coefs.get(i, 0) for i in range(t.width)], plane=t.width)
            if told := leaf.varying and self.p.nothing and not t.varying.coefs.reads:
                planes = self.told_planes(claim)
            taken = self.engine.claim(
                t.handle, [theta, planes], (wa := on(t.along)).reshape(a=wa.size), on(t.lanes).reshape(lane=32)
            )
            if self.balance and not leaf.varying:
                self.expect_zero([claim, Term(-1, (claim.factors[0], *made))], f"claim on {leaf}", True)
            self.p.note("form_claim", claim, weights=made, taken=taken)
            if leaf.varying and not told:
                t.secret_claims.append((~min(leaf.coefs), theta, taken))

    @contextmanager
    def only(self, side):
        """Nothing that is made here is remembered."""
        kept = self.folder.known, self.packed
        self.folder.known, self.packed = map(dict, kept)
        with self.p.only(side):
            yield
        self.folder.known, self.packed = kept

    def claim_pages(self, claim, on, factors_on, made):
        """The class's program gets the weights on the chunks only once cards, slots and planes are at a point."""
        p, leaf = self.p, claim.factors[0][0]
        t, axes = leaf.table, (leaf.table.card, *leaf.table.j1, *leaf.table.j2, *leaf.table.slots)
        assert not (leaf.varying and t.varying.coefs.reads)
        if [(a, masks_of(a.size)) for a in t.chunk] != [(a, masks_of(a.size)) for a in t.j1 + t.j2]:
            raise ValueError(f"the chunk of {t} differs from its place")
        wa, wl = on(t.along), on(t.lanes).reshape(lane=32)
        plane, coefs = Axis("plane", t.width, kept=True), [leaf.coefs.get(i, 0) for i in range(t.width)]
        planes = self.told_planes(claim, "model") if leaf.varying else p.const(coefs, plane=t.width)
        with self.only("model"):
            theta = t.on_slots(on(axes, scaled=True))
        taken = self.engine.claim(t.handle, [theta, planes], wa.reshape(a=wa.size), wl, side="model")
        p.note("form_claim", claim, weights=[made[2], *made[:2]], taken=taken)

        def on_chunks(on_card, on_row):
            rows, parts = on_row.split("row", **sizes(t.slots), plane=t.width), [
                Term(1, ((Public((plane,), coefs), (plane,)),))
            ]
            on = plane
            if leaf.varying:  # Number 0 is the constant.
                form, *_, on = t.varying.axes
                parts, padded = t.varying.coefs.at({form: ~min(leaf.coefs)}).terms, p.zero(
                    p.field("weights", **sizes(t.slots), plane=on.size)
                )
                p.copy(padded.slice("plane", 1, on.size - 1), rows.slice("plane", 0, on.size - 1))
                rows = padded
            rows = Public((*t.slots, on), array=rows.rename(plane=on)), (*t.slots, on)
            weights = Term(claim.coef, (*factors_on(axes, True), rows, public(on_card, t.card)))
            with self.only("class"):
                terms = [
                    confined(
                        weights.times(x.refreshed(t.varying.axes[1:] if leaf.varying else [plane])), t.chunk, t.chunk
                    )
                    for x in parts
                ]
                a = self.array(terms, t.chunk)
                return p.copy(tuple(a.axes), a).reshape(**t.handle.chunks)

        taken.on_chunks = [*getattr(taken, "on_chunks", ()), on_chunks]
        p.note("page_claim", claim, taken=taken, wa=wa, wl=wl)

    def told_planes(self, claim, side=None):
        """A varying form's coefficients are words. Its constant joins at once, and the others weigh chunks and planes."""
        p, leaf = self.p, claim.factors[0][0]
        t, (form, *chunk, plane) = leaf.table, leaf.table.varying.axes
        among(leaf.axes, chunk)
        coefs = t.varying.coefs.at({form: ~min(leaf.coefs)})
        for term in coefs.at({plane: 0}).terms:
            term = Term(claim.coef, claim.factors[1:]).times(term.refreshed(chunk))
            self.add([confined(spread(term, [a for a in leaf.axes if a not in term.variables]), leaf.axes, leaf.axes)])
        out = p.zero(p.field("planes", **sizes(chunk), plane=t.width))
        with self.only(side) if side else nullcontext():
            values, own = self.evaluate(coefs, (*chunk, plane), True, True), sizes(leaf.axes)
            if any(masks_of(n) - masks_of(own.get(v)) for v, n in values.axes.items()):
                raise ValueError(f"the coefficients of {leaf} have a mask that it lacks")
            p.sum(
                out.slice("plane", 0, plane.size - 1),
                values.rename(**{plane: "plane"}).slice("plane", 1, plane.size - 1),
                add=True,
            )
        return out.reshape(**t.handle.chunks, plane=t.width)

    # The move

    def sumcheck(self, moves, layout=None):
        """One sum-check for all the moves (term, cut). Like axes get the same rounds, so that claims come out alike."""
        layouts, planned, rows = {}, [], []
        where, moves = "/".join(self.p.tags), [
            (self.switched(term, cut) if self.p.nothing else term, in_order(term, cut)) for term, cut in moves
        ]
        reads = [(g, cut) for term, cut in moves for g in split(term.factors, cut) if g[0][0].array and digits(g[0][0])]
        for folds in classes(reads, lambda fold: fold[0][0][0]):
            tensor = Term(1, folds[0][0][:1])
            with self.p.tag("folds/" + title(tensor)):
                if rest := self.folder.read_together(folds):
                    self.moves.append((fold_time(tensor.factors, rest), where, title(tensor), rest))
                self.folder.add_together(folds)
        for term, cut in sorted(moves, key=lambda move: -local_size(move[1])):
            self.moves.append((cuts.move_time(term, cut, self.folder.reuse), where, title(term), cut))
            self.at_hand.update(leaf.array.buffer for leaf, _ in term.factors if leaf.array)
            groups = cuts.thinned(lightened(cuts.paired(split(term.factors, cut), cut), cut), cut)
            if self.p.nothing and sum(bool(g[0][0].reads) for g in groups) + bool(self.hidden(term.factors)) > 1:
                groups = [self.narrowed(g, term, cut) if g[0][0].reads and g[1:] else g for g in groups]
            with self.p.tag("folds/" + title(term)):
                for g in (g for g in groups if g[0][0].reads and g[1:]):
                    self.folder.fold(g, cut)
            planned.append((term, cut, groups))
        for n, (term, cut, groups) in enumerate(planned):  # Whole forms are unpacked last, since they stay.
            with self.p.tag("folds/" + title(term)):
                folds = {g: self.folder.fold(g, cut) for g in groups if g[0][0].reads}
                for g in [g for g in folds if self.p.nothing and len(groups) > 1 and not g[1:]]:
                    if (less := self.narrowed(g, term, cut)) != g and sum(x in folds for x in groups) + bool(
                        self.hidden(term.factors)
                    ) > 1:
                        (leaf, variables), own = folds.pop(g), own_sizes(less)
                        leaf = copy(leaf)
                        leaf.axes = tuple(a.sized(own[v]) for a, v in zip(leaf.axes, variables))
                        leaf.array = leaf.array.but(
                            axes={a: meet(n, sizes(leaf.axes)[a]) for a, n in leaf.array.axes.items()}
                        )
                        folds[less], groups = (leaf, variables), [less if x == g else x for x in groups]
                        folds, planned[n] = {x: folds[x] for x in groups if x in folds}, (term, cut, groups)
                weights = self.folder.reduce([f for g in groups if g not in folds for f in g], cut, term.coef)
                at = layouts.setdefault(
                    (cut, *sizes(cut).values()),
                    layout(cut) if layout else rounds_of(cut, layouts if local_size(cut) <= self.aligned else {}),
                )
                if (
                    self.p.thrifty
                    and not layout
                    and 8 * local_size(cut) > self.aligned
                    and all(isinstance(g[0][0], Form) and not g[1:] for g in folds)
                ):
                    at = rounds_of(
                        cut, {}
                    )  # These claims go no further, and integers multiply fastest in the order of their memory.
                operands = [folds[g] for g in groups if g in folds]
                for g, (leaf, variables) in folds.items() if self.p.nothing else ():
                    own, laid = (
                        own_sizes(g),
                        self.folder.view((leaf, variables), variables[0] if leaf.card else None).axes,
                    )
                    assert all(
                        masks_of(n) == masks_of(own[v]) for v, n in laid.items()
                    ), f"the fold of {g} is live elsewhere"
                rows.append(
                    (
                        self.summand(weights, operands, cut, at, self.takes_slopes(term, weights, operands, at, moves)),
                        folds,
                        at,
                    )
                )
        if not rows:
            return
        self.folder.call_for_folds()
        for (summand, *_), (term, *_) in zip(rows, planned) if self.balance else ():
            if self.plain([term]):
                self.expect_total(summand, term)
        self.engine.sumcheck([summand for summand, _, _ in self.p.note("moves", rows, planned=planned)])
        r, made = rows[0][0].r, rows[0][0].point

        @cache
        def eq(start, n, axis):
            vector = public(
                slopes.lane_weights(self.p, made) if start == "lanes" else made.eq(start, i=int(n)), axis.sized(int(n))
            )[0]
            vector.rounds = made, start
            self.fresh.add(vector)
            return vector

        for summand, folds, at in rows:
            distinct = {fold: factors for factors, fold in folds.items()} | {f: (f,) for f in summand.hidden}
            for coef, ((_, variables), factors) in zip(summand.coefs, distinct.items(), strict=True):
                point = [
                    (
                        eq(
                            (
                                "lanes"
                                if v == summand.lanes
                                else at[v] + summand.shift if v in at else r.size - log2(v.size)
                            ),
                            v.size,
                            v.base,
                        ),
                        (v,),
                    )
                    for v in variables
                    if v.size > 1
                ]
                self.p.note("moved", summand, coef=(coef := public(coef))[0], point=point)
                if self.balance and not summand.lanes and self.plain([Term(1, factors)]):
                    with self.only("model") if self.hidden(factors) else nullcontext():
                        terms = [
                            t
                            for x in [Term(1, (*factors, *point))]
                            for t in (unmade(x, self.large.opens) if self.hidden(factors) else [x])
                        ]
                        self.expect_at_point(
                            summand, [*dict.fromkeys(summand.secret)][[*distinct.values()].index(factors)], terms
                        )
                self.add([Term(1, (*factors, coef, *point))])

    def expect_use(self, use, term):
        if self.balance:
            with self.p.tag("use"), self.only("model"):
                value = self.p.sum("", use.table.take("offset", use.part(use.toss.offsets)), *use.weights)
                self.p.check(self.p.send(self.p.sum(value, self.array([term], ()), scale=-1, add=True)))
        return use

    def plain(self, terms):
        return not any(isinstance(leaf, Form) and leaf.varying for leaf in order.leaves(terms))

    def expect_at_point(self, summand, a, terms):
        with self.p.tag("after " + title(terms[0])):
            for axis in [x for x, n in a.axes.items() if n > 1]:
                a = self.p.sum(
                    tuple(x for x in a.axes if x != axis),
                    a,
                    summand.point.eq(summand.at[axis], **{axis: int(a.axes[axis])}),
                )
            value = self.p.sum("", a, *[summand.eq_card] * a.per_card, each=False)
            self.p.check(self.p.send(self.p.sum(value, self.array(terms, ()), scale=-1, add=True)))

    def expect_total(self, summand, term):
        with self.p.tag("before " + title(term)):
            arrays = [a for a, _, e in summand.operands for _ in range(e)]
            while arrays[6:]:
                arrays = [self.p.sum(tuple(arrays[0].axes | arrays[1].axes), *arrays[:2]), *arrays[2:]]
            self.p.check(
                self.p.send(self.p.sum(self.p.sum("", *arrays, each=False), self.array([term], ()), scale=-1, add=True))
            )

    def narrowed(self, group, term, cut):
        """A factor of a product leaves a term of its own, so it must be 0 where the product is."""
        own, variables = own_sizes(term.factors), [v for v in variables_of(group) if v in cut]
        return confined(Term(1, group), [v.sized(own[v]) for v in variables], variables).factors

    def switched(self, term, cut):
        """The term, with its switches also on the factors that have none of the variables that carry them."""
        for group in (g for g in split(term.factors, cut) if g[0][0].reads):
            own, variables = own_sizes(term.factors), variables_of(group)
            lacks = switches(own.values()) - switches(
                [*own_sizes(group).values(), *(own[v] for v in variables if v in cut)]
            )
            for v in [v for v in variables if v in cut and v.size > 1 and not v.is_card][: bool(lacks)]:
                ones = [
                    (Ones(v.base.sized(switched_by(unit, int(v.size)))), (v,))
                    for unit in sorted(lacks, key=lambda unit: unit.name)
                ]
                term = self.p.note("alike", Term(term.coef, (*term.factors, *ones)), parts=[term])
        return term

    def takes_slopes(self, term, weights, folds, at, moves):
        """Whether it is a large product of two whole integer arrays, and no claim on their table follows it over its lanes."""
        axes = sorted(live(at), key=at.get)
        if (
            self.p.is_late
            or size(axes) < self.engine.settings.slopes
            or len(axes) < 2
            or (at[axes[0]], axes[0].size) != (0, 32)
        ):
            return False
        arrays, tables = [
            f for f in folds + weights if axes[0] in f[1] and (not is_vector(f) or self.hidden([f]))
        ], order.homes(order.leaves([term]))
        followed = any(
            axes[0] in cut and order.is_claim(t) and order.table_of(t.factors[0][0]) in tables for t, cut in moves
        )
        return (
            len(arrays) == len(set(arrays)) == 2
            and not followed
            and all(
                0 < digits(f[0]) <= 3 and self.folder.view(f, f[0].card and f[1][0]).strides.get(v) == size(axes[:i])
                for f in arrays
                for i, v in enumerate(axes)
            )
        )

    def summand(self, weights, folds, cut, at, sloped=False):
        """The same product with few operands and few dims."""
        card = next((v for v in cut if v not in at), None)
        dense = []
        while large := [f for f in weights if not is_vector(f)]:
            axes = tuple(v for v in cut if v in max((variables for _, variables in large), key=size))
            within = [f for f in weights if set(live(f[1])) <= set(axes)]
            dense.append(self.folder.multiply(within, axes))
            weights = [f for f in weights if f not in within]
        own = own_sizes(folds + dense + weights)
        assert all(
            masks_of(own_sizes([f])[v]) == masks_of(own_sizes(folds)[v]) for f in folds for v in f[1]
        ), f"{folds} differ in what is live"
        if any(
            (m.unit or m).room > 1
            for f in folds
            if not all(getattr(x, "padded", False) for x in f[0].reads)
            for v in f[1]
            for m in masks_of(own[v]) - masks_of(own_sizes([f])[v])
        ):
            raise ValueError(f"a sum-check would end at a mask that {folds} lack")
        strides = [self.folder.view(f, card).strides for f in folds + dense]
        # In a product of integers, the entries below the first variable with a weight are summed before it.
        first = (
            min((at[v] for v in variables_of(weights) if v in at), default=0)
            if self.p.thrifty and folds[1:] and digits(folds[0][0])
            else None
        )
        if (
            self.p.is_late and len(set(folds)) > 1 and size(at) > 2**17
        ):  # The prover takes a product of parts as rows of many columns.
            first = min(
                at.values(),
                key=lambda start: size(v for v in at if at[v] < start) + 256 * size(v for v in at if at[v] >= start),
            )
        dims, below = [], 1  # Runs of variables that count as one in every operand, the last bound first.
        for v in sorted(at, key=at.get):
            n, low = (size(dims[0]), dims[0][-1]) if dims else (0, v)
            follows = (
                dims
                and n == 2 ** (at[v] - at[low])
                and not is_roomy(prod(own.get(x, x.size) for x in dims[0]))
                and all(s.get(v, 0) == n * s.get(low, 0) for s in strides)
            )
            if (
                follows
                and at[v] not in (first, sloped * slopes.ROUNDS)
                and n * v.size <= 2**18
                and not any(below <= edge < below * usual(v.size) for edge in (2**6, 2**14))
            ):
                dims[0] = (v, *dims[0])
            else:
                dims.insert(0, (v,))
            below *= usual(v.size)
        order = [(card,) if card else (), *dims]
        for axes in order:  # One vector for each dim; numbers go with the card's.
            if within := [f for f in weights if set(live(f[1])) <= set(axes)]:
                dense.append(self.folder.multiply(within, axes))
                weights = [f for f in weights if f not in within]
        while (
            len(dense) + len(set(folds)) > MOST_OPERANDS
        ):  # The cards' factor goes before a few slots'.
            a, b, *dense = sorted(
                dense,
                key=lambda f: (
                    sloped and f[1] == dims[-1],
                    max(size(f[1]), self.p.cards * (sloped and f[1] == dims[0])),
                ),
            )
            if first and self.p.is_late and size(at) > 2**24 and dims[0] in (a[1], b[1]):
                for i in (i for i, f in enumerate(dense) if f[1] == order[0]):
                    (dense[i], b), a = sorted((a, b), key=lambda f: f[1] == dims[0]), dense[i]
            dense.append(self.folder.multiply([a, b], tuple(v for v in union(*order) if v in a[1] + b[1])))

        for i, f in enumerate(dense):  # A hidden weight leaves a term, so it must be 0 where the others are.
            if self.hidden([f]) and (
                ones := confined(Term(1, (f,)), [v.sized(own[v]) for v in f[1]], f[1]).factors[1:]
            ):
                dense[i] = self.folder.multiply([f, *ones], live(f[1]))

        @cache
        def view(factor):
            a = self.folder.view(factor, card)
            own = [axes for axes in dims if axes[-1] in a.axes]
            return a.but(
                axes={d[-1]: prod(a.axes.get(v, v.size) for v in d) for d in own},
                strides={d[-1]: a.strides[d[-1]] for d in own},
            )

        hidden = [f for f in dense if self.hidden([f])]
        summand = Summand(
            [view(f) for f in dense if f not in hidden],
            list(map(view, folds + hidden)),
            {d[-1]: at[d[-1]] for d in dims},
        )
        summand.weights, summand.hidden, summand.lanes = dense, hidden, sloped and dims[-1][0]
        return summand

    # For people

    def expect_zero(self, terms, name, cheap=False):
        """With balance set, the proof shows that the terms cancel."""
        if (self.balance is True or cheap) and self.plain(terms):  # Any other value tests only the moves.
            with self.p.tag(name):
                self.p.check(self.p.send(self.p.sum("", self.array(terms, ()))))

    def report(self, most=40):
        lines = [
            f"{time / 1e9:8.2f} ms  {tag}: {names} over {' '.join(cut)}"
            for time, tag, names, cut in sorted(self.moves, reverse=True)
        ]
        return "\n".join(
            [f"{len(lines)} moves, about {sum(move[0] for move in self.moves) / 1e9:.0f} ms:", *lines[:most]]
        )


def in_order(term, cut):
    """The card first, and the others as in the largest secret."""
    largest = max((variables for _, variables in secrets_of(term.factors)), key=size)
    card = next((v for v in cut if v.is_card), None)
    return tuple(sorted(cut, key=lambda v: (v != card, largest.index(v) if v in largest else -1)))


def lightened(groups, cut):
    """Where small weights share a variable with two other folds, they take its public factors."""

    def has(group):
        return {v for v in live(variables_of(group)) if v in cut}

    small, *others = sorted((g for g in groups if g[0][0].reads), key=lambda g: size(has(g)))
    crowded = {v for v in has(small) if not v.is_card and sum(v in has(g) for g in others) > 1}
    taken = [g for g in groups if not g[0][0].reads and set() < has(g) <= crowded and isinstance(small[0][0], Weight)]
    return [sum(taken, g) if g is small else g for g in groups if g not in taken]


def rounds_of(cut, layouts):
    """The first round of each variable but the card: as in the other layouts if there is room, else in order from the last."""
    variables = [v for v in reversed(cut[1:] if cut and cut[0].is_card else cut)]
    at, taken = {}, set()

    def place(v, start):
        rounds = set(range(start, start + log2(v.size)))
        if v not in at and not rounds & taken:
            at[v] = start
            taken.update(rounds)

    others = [{v.base: start for v, start in layout.items()} for layout in layouts.values()]
    for other in sorted(others, key=lambda other: not all(v.base in other for v in variables)):
        for v in variables:
            if v.base in other:
                place(v, other[v.base])
    for v in variables:
        for start in range(max(taken, default=0) + 2):
            place(v, start)
    return at
