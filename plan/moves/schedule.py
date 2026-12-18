# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Rounds, claims and the one equation, as the kernel sees them.

Callers reason forward, from claims that will join the equation. The kernel works backward, so ordering.py
places each step of such reasoning just before the first of its premises joins.
"""

from bisect import bisect, insort
from collections import Counter, defaultdict
from functools import cache
from itertools import islice
from operator import length_hint
from types import SimpleNamespace

from plan.moves import later, rules
from plan.moves.algebra import MODULUS, NOTHING, Cell, Plain, Work, chain, nothing
from plan.moves.later import Later
from plan.moves.syntax import (
    FIELD,
    GIVEN,
    ONE,
    Claim,
    Law,
    Leaf,
    List,
    Label,
    Reason,
    Var,
    aff,
    define,
    in_field,
    product,
    props,
    some,
    tie,
    vec,
)

EQUATION, BUNDLED = "the equation", Counter()  # at least how often each term lies in a bundle


def is_defined(x):
    if isinstance(x, Claim) and not x.field:
        for f in x.terms[0].fs:
            if f.leaf:
                return f.leaf.claim == x


def is_point(w):
    return len(w.fs) == 1 and hasattr(w.fs[0].leaf, "point")


def in_bits(w):
    return (-w.leaves[0].claim.terms[1]).at(dict(zip(w.leaves[0].claim.free, w.fs[0].args))) if is_point(w) else w


def exchange(cells, old, new, by=(), adding=(), expand=0, kind=Work):
    """Among these cells the old terms give way to the new ones."""
    work = kind(by=by, expand=expand)
    work.cells, work.todo = cells, find(cells, old)
    work.todo += [work.use(nothing(), t)[1] for t in new]
    return work.finish(adding)


def exchange_later(cells, old, new, by=(), adding=(), expand=0, kind=Work):
    """The cells change at once."""
    return Later(kind, tuple(old), by, adding, expand, replace(cells, find(cells, old, True), new[::-1]), tuple(new))


def replace(cells, old, terms):
    """Takes cells out, and puts terms in front. Returns the old places."""
    places, rest = dict.fromkeys(old), iter(cells)
    found = [len(cells) - 1 - length_hint(rest) for _ in islice(filter(places.__contains__, rest), len(old))]
    assert len(found) == len(old), f"not held:{Claim(cell.term for cell in old)}"
    for at in found[::-1]:
        places[cell := cells.pop(at)], cell.term = at, None
    cells[:0] = map(Cell, terms)
    return [*places.values()]


@cache
def holders(bundle):
    found = defaultdict(list)
    for i, t in enumerate(bundle.terms):
        for leaf in t.leaves:
            found[leaf].append(i)
    return found


def restated(old, new, by=(), kind=Work):
    """The same for the first terms of a claim."""
    return Later(kind, tuple(old), by, places=range(len(old)), new=tuple(new))


def candidates(cells, terms):
    """The cells that hold one of these terms, in their order."""
    wanted = {cell for t in terms for cell in Cell.holding.get(t, ())}
    return list(islice(filter(wanted.__contains__, cells), len(wanted)))


def find(cells, terms, sure=False):
    """If it is sure that they are there, single holders need no search."""
    if sure and len(own := [cell for t in terms for cell in Cell.holding.get(t, ())]) == len({*own}) == len({*terms}):
        if [cell.term for cell in own] == [*terms]:
            return own
    holders = {}
    for cell in candidates(cells, terms)[::-1]:
        holders.setdefault(cell.term, []).append(cell)
    assert all(
        len(holders.get(t, ())) >= n for t, n in Counter(terms).items()
    ), f"not held:{Claim(t for t in terms if t not in holders)}"
    return [holders[t].pop() for t in terms]


class Schedule:
    """Each branch of a program has one, for its side of the kernel. What the branches share is in the dictionary 'common'."""

    looked = False
    trades = [], 1  # the step of record()'s last move on the equation, and how many trades it holds

    def __init__(self, side=0, common=None, now=0):
        self.now = now  # the round whose coins are drawn next
        self.side, self.common, self.where, self.goals, self.counted = (
            side,
            {} if common is None else common,
            "",
            {},
            Counter(),
        )
        self.rounds, self.certs, self.kinds = (self.shared(key, list) for key in ("rounds", "certs", "kinds"))
        self.known, self.reasons = self.shared("known", dict), self.shared(
            "reasons", dict
        )  # claim or debt -> its Reason
        self.data, self.tables, self.laws = (self.shared(key, dict) for key in ("data", "tables", "laws"))
        self.own = self.shared("own", lambda: [Leaf("mask", ())])
        self.bundles, self.last_merge, self.further_goals = [], 0, []
        self.owing, self.coming = self.shared("owing", list), self.shared("coming", dict)
        self.known[NOTHING] = Reason([], [NOTHING], None, [("collect", 0, 0)], "")
        self.law([], [MODULUS])
        self.cells, self.met = [Cell(0 * ONE)], set()
        self.add("start", Claim([0 * ONE]))

    def shared(self, key, make):
        """The first branch that asks makes it."""
        if key not in self.common:
            self.common[key] = make()
        return self.common[key]

    def next_in(self, *key):
        self.counted[key] += 1
        return *key, self.counted[key]

    # Rounds and messages

    def round(self, n):
        while len(self.rounds) <= n:
            self.rounds.append(
                SimpleNamespace(entries=[], counts=[], labels=[], made=[], watch=[], owners=[], work=None)
            )
        return self.rounds[n]

    def add(self, *entry, round=None):
        """An entry for ordering.py, which goes just before the draw of that round."""
        self.round(self.now if round is None else round).entries.append(((self.side, self.where), *entry))

    def draw(self, work):
        self.round(self.now).work = work
        self.now += 1

    def label(self, count, round, key=None):
        """Without a key, the branches' labels of a round are the same in their order."""
        counts = self.round(round).counts
        number = self.shared(
            (round, key) if key else self.next_in("label", round),
            lambda: counts.append(count) or Label(self.rounds[round].labels, key),
        )
        assert counts[number] == count, "the branches differ in a label"
        return round, number

    def made(self, name, shape, k, how):
        """A leaf that the draw makes from the strings of the label k."""
        if not (leaf := next((leaf for leaf, *same in self.rounds[k[0]].made if same == [k[1], how]), None)):
            self.rounds[k[0]].made.append((leaf := Leaf(name, shape, shown=True), k[1], how))
        leaf.round = k[0]
        if how[0] in ("bits", "lanes"):
            self.learns(rules.within(leaf, 0, 1))
        return leaf

    def watch(self, round, *fact):
        if fact not in (x := self.round(round)).watch:
            x.watch.append(fact)
            x.owners.append(self.side)
        elif x.owners[i := x.watch.index(fact)] != self.side:
            x.owners[i] = None

    def fix(self, kind, leaf, *fields):
        """All branches have the same messages in the same order."""
        leaf, same = self.shared(
            self.next_in("message", self.now), lambda: self.add("fix", leaf, (kind, leaf, *fields)) or (leaf, fields)
        )
        assert same == fields, f"the branches differ in {leaf}"
        return leaf

    def send(self, name, *shape):
        return self.fix("send", leaf := Leaf(name, shape, shown=True), leaf.tops)

    def oracle(self, name, n, rows):
        return self.fix("commit", Leaf(name, (n, rows)), n, rows)

    def query(self, f, M, s, i, r):
        leaf = self.fix("query", Leaf(f"columns of {f}", (s.size, r.size), shown=True), f, M, s, i, r)
        leaf.claim = rules.picked(leaf, M(s, i), f, s, i, [r])
        return leaf

    def ghost(self, leaf, fact, reads):
        leaf.move, leaf.reads = ("ghost", fact), reads
        return leaf

    # Reasoning

    def is_known(self, x):
        if x in self.coming:
            self.catch_up()
        return x in self.known or x in GIVEN or is_defined(x)

    def has_reason(self, x):
        return self.coming.get(x) == [self.side] or self.is_known(x) or (self.side, x) in self.reasons

    def in_turn(self, gives, step, *args):
        """What is known depends on searches that may still run (later.py). So these steps wait, in their order."""
        self.owing.append((step, *args))
        self.coming.update(dict.fromkeys(gives, [self.side]))
        Later.on or self.catch_up()

    def catch_up(self):
        later.wait()
        self.coming.clear()
        owing, self.owing[:], on, Later.on = self.owing[:], [], Later.on, False
        for step, *args in owing:
            step(*args)
        Later.on = on

    def afterwards(self, step, *args):
        def take(field, *then):
            now, (self.side, self.where) = (self.side, self.where), then
            with in_field(field):
                step(*args)
            self.side, self.where = now

        self.in_turn((), take, FIELD[-1], self.side, self.where)

    def look_ahead(self):
        self.looked = True
        later.hand_out(4)

    def end_waiting(self):
        Later.on = False
        self.catch_up()

    def learns(self, *things):
        self.in_turn(things, self.known.update, dict.fromkeys(things))

    def because(self, needs, gives, rule=None, steps=None):
        self.in_turn(gives, self.file_reason, needs, gives, rule, steps and [chain(steps)], self.where, self.side)
        return gives

    def file_reason(self, needs, gives, rule, steps, where, side, lucky=False):
        sure = all(map(self.is_known, needs)) and not (lucky or rule and rule[0] in rules.LUCKY)
        reason = Reason(list(needs), gives, rule, steps, where)
        for x in gives:
            if not self.is_known(x):
                (self.known if sure else self.reasons).setdefault(x, reason)
                if not sure:  # Another branch may have another reason.
                    self.reasons.setdefault((side, x), reason)

    def show(self, claim, by=(), adding=(), expand=0):
        """The claim follows from these equations (algebra.py)."""
        if not (self.has_reason(claim) or claim in by):
            with in_field(claim.field):
                work = Later(Work, claim.terms, by, adding, expand, goal=claim)
            if claim not in work.used:
                self.because(work.used, [claim], steps=work.steps)
        return claim

    def infer(self, rule, **how):
        """Returns what the rule gives. With the arguments of show(), it also shows the claims that the rule needs."""
        for x in rule.needs if how else ():
            if isinstance(x, Claim):
                self.show(x, **how)
        return self.because(rule.needs, rule.gives, rule.words)

    def law(self, needs, gives):
        """A fact that the function's author owes. The kernel takes it on trust."""
        self.laws[law := Law(props(needs), props(gives))] = None
        return self.infer(rules.law(law, {}))

    def weigh(self, claim, *weights, keep=(), bare=False):
        """Gives the claim up for its sum under the weights, over all variables but those to keep. Returns that, term for term.
        A weight is a coin, a vector of coins, eq at a point, or a live term. The last one with a variable sums it.
        eq is a leaf only once its coins are drawn. A bare result has its factors instead."""
        for w in (w for w in filter(is_point, weights) if len(w.free) > 1):
            return self.weigh_flat(claim, weights, w, keep, bare)
        steps, terms, rounds, summed, given, weights = [], claim.terms, [], {}, weights, sorted(weights, key=is_point)

        def step(words, around):
            nonlocal terms
            assert not any(
                v in t.bound for t in terms for v in (*around.vars, *around.bound)
            ), f"{around} meets a bound variable of {claim}"
            steps.append(words)
            summed.update(dict.fromkeys(around.bound))
            terms = [around.inside(t) for t in terms]

        for i, w in enumerate(weights):
            f, later = w.fs[0], {*keep, *(v for other in weights[i + 1 :] for v in other.free)}
            vs = [v for a in f.normal.args for _, v in a.ms if v.top]
            if is_point(w):
                vs = vs or list(f.vars)
                rounds += [k[0] for k in f.leaf.point]
                step(("point", *vs, List(f.leaf.point)), in_bits(f.leaf(*vs)).sum(*vs))
            elif f.leaf or len(w.fs) > 1:
                step(("scale", w), w)
            else:
                rounds.append((k := f.head[1])[0])
                if (
                    vs
                    and later.isdisjoint(vs)
                    and f.args[0].sub({v: aff(0) for v in f.vars if not v.top}).normal() == aff(vs)
                ):
                    step(("weigh", List(vs), k), vec(k, vs).sum(*vs))
                else:
                    step(("times", k, some(f.args[0] if f.args else None)), w)
        for v in (v for v in Claim([*terms, *weights]).free if v not in keep and v not in summed):
            assert not v.top, f"no weight sums {v}"
            step(("point", v, []), ONE.sum(v))
        neat = [(product(map(in_bits, given) if bare else given) * t).sum(*summed) for t in claim.terms]
        changed = [i for i, t in enumerate(terms) if t != neat[i]]
        self.add("steps", claim, steps, [], Claim(terms), round=min(rounds))
        if changed:
            work = restated(
                terms[: changed[-1] + 1],
                neat[changed[-1] :: -1],
                [w.fs[0].leaf for w in weights if hasattr(w.fs[0].leaf, "point")],
                getattr(claim, "restated", Work),
            )
            drawn = [k[0] + 1 for w in weights for k in getattr(w.fs[0].leaf, "point", ()) if not bare]
            self.add(
                "steps", Claim(terms), [chain(work.steps)], work.used, Claim(neat), round=max([min(rounds), *drawn])
            )
        return Claim(neat)

    def weigh_flat(self, claim, weights, w, keep, bare):
        """A point binds one variable, and w has its digits."""
        [f], vs = w.fs, w.free
        i = Var("all digits", f.args[0].most + 1)
        flat = Claim((tie(i, f.args[0]) * t).sum(*vs) for t in claim.terms)
        self.show(claim, adding=[(flat, -ONE, {i: f.args[0]})])
        self.holds(flat, adding=[(claim, -tie(i, f.args[0]).sum(*vs))])
        old = self.weigh(flat, *(f.leaf(i) if x is w else x for x in weights), keep=keep, bare=bare)
        summed = [v for v in Claim([*claim.terms, *weights]).free if v not in keep]
        new = Claim((product(map(in_bits, weights) if bare else weights) * t).sum(*summed) for t in claim.terms)
        work = restated(old.terms, new.terms[::-1])
        self.add(
            "steps",
            old,
            [chain(work.steps)],
            work.used,
            new,
            round=max(k[0] + (not bare) for x in filter(is_point, weights) for k in x.leaves[0].point),
        )
        return new

    def merge(self, a, b, k):
        """Two claims as one. Each term of b has the coin k, and none of a."""
        self.add("merge", a, b, k, both := Claim(a.terms + b.terms), round=k[0])
        return both

    def live(self, claim, steps, result, used=(), round=None):
        """Steps from one claim that is known to be false to another. The claim 1 = 0 is always at hand."""
        self.add("live", claim, steps, used, result, round=round)
        return result

    # For the honest prover's plan (honest.py)

    def holds(self, *what, **how):
        return []

    fills = says = makes = solves = unused = encodings = last_rows = uniform_rows = last_checks = start_sumcheck = (
        coefficients
    ) = holds
    sums_of_u = copy_claim = last_copy = tells = own_claims = equal_products = equal_marked = ties = holds
    sieved = sieved_bits = chain_fits = advises = ring_fits = from_areas = holds
    by_rule = true_powers = true_words = parities_of = binary_total = binary_round = binary_opening = binary_digits = (
        closes
    ) = number_fits = holds
    open_coefficients = says_openly = holds
    true_samples = samples_hold = true_cells = pages_are_clean = page_is_clean = holds

    # The equation

    def join(self, claim, *weights, fresh=None):
        """Adds the weighed claim to the equation and returns its terms there. The weight 'fresh', by default the first coin,
        has a coin that the equation hasn't met. It may have been drawn already, but not before the last sum-check or the coin of the last join.
        """
        k = (fresh or next(w for w in weights if not w.fs[0].leaf)).fs[0].head[1]
        assert k[0] >= self.last_merge, "a claim joins under a coin that is older than the last one's"
        assert k not in self.met, "the equation has met this coin"
        bare = [w.leaves[0] for w in weights if is_point(w)] * any(
            is_point(w) and w.leaves[0].point[-1][0] >= k[0] for w in weights
        )
        given, claim, self.last_merge = claim, self.weigh(claim, *weights, bare=bool(bare)) if weights else claim, k[0]
        self.add("merge", EQUATION, claim, k, EQUATION, round=k[0])
        self.cells += map(Cell, claim.terms)
        self.met.update(f.head[1] for t in claim.terms for f in t.fs if not f.leaf)
        if bare:
            return self.trade(
                claim.terms,
                [(product(weights) * t).sum(*Claim([*given.terms, *weights]).free) for t in given.terms],
                by=bare,
                kind=Plain,
            )
        return list(claim.terms)

    def held(self, *leaves):
        """The equation's terms that have one of these leaves. Those without a secret leaf are nobody's to trade."""
        misses = (wanted := set(leaves)).isdisjoint
        return [cell.term for cell in self.cells if not misses(cell.term.leaves)] + [
            bundle.terms[i]
            for bundle in self.bundles
            if not misses(bundle.read)
            for i in sorted({i for leaf in wanted & bundle.read for i in holders(bundle)[leaf]})
        ]

    def trade(self, old, new, **how):
        """The equation's old terms give way to new ones of the same sum, as in show(). A claim can't serve here once it has joined."""
        self.unpack(old)
        self.record(exchange_later(self.cells, old, new, **how))
        return new

    def unfold(self, terms, *by):
        return self.trade(terms, Work(terms, by).run(), by=by)

    def on_equation(self):
        work = Work()
        work.cells = self.cells
        return work

    def record(self, work):
        """A move costs the kernel a pass over the equation. A one-time program's is long, so a run of its trades makes one move."""
        if not work.steps:
            return
        last, (steps, count) = self.round(self.now).entries[-1:], self.trades
        if self.p.once and count < min(len(self.cells) // 64, 64) and last and any(x is steps for x in last[0]):
            steps[0], self.trades = ("both", *steps, chain(work.steps)), (steps, count + 1)
            self.in_turn((), last[0][4].update, work.used)
        else:
            self.trades = [chain(work.steps)], 1
            self.add("steps", EQUATION, self.trades[0], work.used, EQUATION)

    def pack(self, name, cells):
        """Many terms become one."""
        work, leaf = self.on_equation(), define(name, [], *(terms := [cell.term for cell in cells]))
        work.steps.append(("use", leaf.claim, List(), 0, ONE))
        work.used[leaf.claim], gone = None, []
        for left, at in zip(range(len(cells), 0, -1), replace(self.cells, cells, leaf.claim.terms[:1])):
            work.steps.append(("collect", 1, left + at - bisect(gone, at)))
            insort(gone, at)
        self.record(work)
        leaf.terms, leaf.counts, leaf.read = terms, set(terms), set(leaf.reads)
        return leaf

    def spread(self, leaf):
        work, [cell] = self.on_equation(), find(self.cells, [leaf()])
        work.collect(work.use(leaf.claim, -ONE, n=0)[0], cell)
        self.record(work)

    def unpack(self, terms):
        if not any(map(BUNDLED.get, terms)):
            return
        lacking = set(Counter(terms) - Counter(cell.term for cell in candidates(self.cells, terms)))
        for bundle in self.bundles[::-1] if lacking else ():
            if not lacking.isdisjoint(bundle.counts):
                self.bundles.remove(bundle)
                BUNDLED.subtract(bundle.terms)
                self.spread(bundle)

    def absorb(self):
        """The terms without a secret become one leaf, which is the machine's -phi."""
        return self.pack("public", [cell for cell in self.cells if cell.term.shown])

    def end_equation(self):
        """Returns the equation as a claim like any other. Its first term is the public one."""
        while self.bundles:
            self.spread(self.bundles.pop())
        self.absorb()
        self.add("steps", EQUATION, [], [], claim := Claim(cell.term for cell in self.cells))
        self.cells = []
        return claim
