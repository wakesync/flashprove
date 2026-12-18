# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The masked sum-check (spec/MACHINE.md, section 6) in the kernel's steps."""

from functools import cache
from itertools import batched, product as choices
from types import SimpleNamespace

from plan.moves.algebra import Cell, without
from plan.moves.schedule import BUNDLED, EQUATION, exchange, find
from plan.moves.slopes import Slopes, lane_weights
from plan.moves.syntax import (
    LEVEL,
    ONE,
    Claim,
    List,
    Term,
    Var,
    Variable,
    bit,
    by_field,
    coin,
    constants,
    define,
    equal,
    ones,
    product,
    single,
    some,
    tie,
    variables,
)
from plan.program import PRIME, ceil_div, log2
from plan.slopes import DEGREE, ROUNDS


@cache
def eq_leaf(ks, size):
    i = Var("i", size)
    leaf = define("eq", [i], product(bit(k, b, i) for b, k in enumerate(ks)))
    leaf.point = ks
    return leaf


@by_field
def ranking(k, D, E, more):
    """On (rank, mask). A message has one mask with the weight 1, and its others rank lower. Each term gives a run of ranks."""
    steep = (ROUNDS + 1) * (E > D)
    j, t = (Var(word, steep * E + (k + 1 - steep) * D + more) for word in "jt")
    blocks = [
        (first, step, *variables(i=n, m=n)) for first, step, n in ((0, E, steep), (steep * E, D, k + 1 - steep)) if n
    ]
    runs, terms = [more][:more], [(tie(j, i) * tie(t, t.size - more + i)).sum(i) for i in map(Var, "i", [more][:more])]
    for e in reversed(range(E)):
        for first, step, i, m in (block for block in blocks[:: 1 if e else -1] if e < block[1]):
            both = tie(j, sum(runs) + (i if e else m)) * tie(t, first + step * i + e)
            terms = (
                [both.sum(i), *terms]
                if e
                else [*terms, (both * define("turned", [m, i], tie(m + i, i.top))(m, i)).sum(m, i)]
            )
            runs.append(i.size)
    leaf = define("ranking", [j, t], *terms)
    leaf.runs = runs
    return leaf


class Masks:
    """The mask polynomial's share of each message, as weights on the masks in the order of their rank."""

    def __init__(self, ks, D, E, last, mask):
        self.ks, k, self.D, self.more = ks, len(ks), D, last - D  # The last round's further masks rank lowest.
        self.reach = [k] * D + [ROUNDS] * (E - D) + [0]  # for each power, the variables that have it
        self.first = [self.more + sum(n + 1 for n in self.reach[e + 1 : E]) for e in range(E)]  # and its first rank
        self.j, t, e = variables(j=self.first[0] + k + 1, t=self.first[0] + k + 1, e=max(1, D - 1))
        self.order = ranking(k, D, E, self.more)
        self.sigma = define("sigma", [self.j], (self.order(self.j, t) * mask(t)).sum(t))
        self.up, self.down = constants(*(2**m for m in range(k + 1))), constants(*(2 ** (k - m) for m in range(k + 1)))
        self.products = [None]  # of the coins from round i on, by round
        self.bands = [(D - 1, e, [None])] + (
            [(E - 1, Var("e", E - D), [None])] if E > D else []
        )  # the powers top - e, with the coins' totals by round
        for a, r in enumerate(ks[:-1]):
            i, h = variables(i=a + 1, h=max(1, a))
            self.products.append(
                define(
                    "products",
                    [i],
                    tie(i, a) * coin(r),
                    *[(tie(i, h) * coin(r) * x(h)).sum(h) for x in self.products[1:][-1:]],
                )
            )
            for top, e, totals in self.bands:
                totals.append(
                    define(
                        "powers",
                        [e],
                        *(tie(e, top - n) * coin(r, n) for n in range(top - e.top, top + 1)),
                        *[x(e) for x in totals[1:][-1:]],
                    )
                )

    def share(self, a, n):
        """Of the coefficient of X^n in round a; round -1 is the total. Its leaf has .pieces (rank, weight, variables)."""
        later = len(self.ks) - a - 1
        i, m, h, y = variables(
            i=max(1, a), m=max(1, self.reach[n if later else 0] - a), h=max(1, later), y=max(1, self.more)
        )
        if n > self.D and not later:
            pieces = [(n - 1 - self.D, ONE)]
        elif n:
            pieces = [(self.first[n - 1] + a, ONE)] + ([(self.first[n - 1] + i, self.products[a](i), i)] if a else [])
            pieces += [(self.first[n] + a + 1 + m, self.up(m), m)] if a < self.reach[n] else []
        else:
            pieces = [(self.first[0] + later, ONE)] + [(self.first[0] + h, self.down(a + 1 + h), h)] * (later > 0)
            pieces += [(y, 2 ** (later - 1) * ONE, y)] if later and self.more else []
            for top, e, totals in (band for band in self.bands if a < self.reach[band[0]]):
                m = Var("m", self.reach[top] - a)
                at, ones_left = (self.reach[top] + 1) * e + (self.first[top] + a + 1 + m), constants(
                    *((2 * m.top - x) * 2**x // 2 for x in range(m.size))
                )
                pieces += [(at, ones_left(m), e, m)] * (m.top > 0 < top) + (
                    [(at, self.up(m) * totals[a](e), e, m)] if a > 0 < top else []
                )
        leaf = define("share", [self.j], *((tie(at, self.j) * w).sum(*vs) for at, w, *vs in pieces))
        leaf.pieces = pieces
        return (leaf(self.j) * self.sigma(self.j)).sum(self.j)


class Part:
    """A product of operands, summed over the variables in 'at', which has their first rounds, and over those in 'kept', which no round binds.

    After the sum-check the equation holds .terms: for each distinct secret operand, its entry of .coefs x .eq(v) for each of
    its variables x the operand. With kept variables nothing is masked, and the one term is .coefs[0] x all operands at the point.
    """

    lanes, bare = None, False  # with slopes; without masks

    def __init__(self, at, public, secret, kept):
        self.at, self.kept, self.secret = at, tuple(kept), list(dict.fromkeys(secret))
        self.masked, self.dims = len(secret) > 1 and not kept, [v for v in at if v.top]
        self.operands, self.definitions, self.common, named = (
            [],
            [],
            {},
            {},
        )  # Parts may share 'common', and so their folds.
        for j, t in enumerate([*public, *secret]):
            assert set(t.free) <= {*at, *kept}, f"{t} has variables beside {[*at, *kept]}"
            if t not in named:
                named[t] = t.at({v: 0 for v in at if not v.top})
                if t.coef != 1 or t.bound or len(t.fs) != 1 or t.fs[0].kind not in ("leaf", "vec"):
                    self.definitions.append(define("operand", vs := named[t].free, named[t]))
                    named[t] = self.definitions[-1](*vs)
            self.operands.append(
                SimpleNamespace(
                    term=t, named=named[t], secret=j >= len(public), dims=[v for v in self.dims if v in t.free]
                )
            )

    def coins(self, v):
        return self.point[self.at[v] : self.at[v] + log2(v.size)]

    def weights(self, v):
        return lane_weights(self.coins(v)) if v is self.lanes else eq_leaf(self.coins(v), v.size)

    def eq(self, *vs):
        return product(self.weights(v)(v) for v in vs if v.top)

    def at_point(self, t):
        vs = [v for v in self.at if v in t.free]
        return (self.eq(*vs) * t).sum(*vs)


class Sumchecks(Slopes):
    def part(self, rounds, at, public, secret, old=None, kept=(), **how):
        """Trades the equation's old terms, by default this very product, for a Part."""
        part, main = Part(at, public, secret, kept), {}
        part.names = {v: Var(f"y{i}", v.size) for i, v in enumerate(kept)}
        part.plain = {v: Var(f"x{i}", v.size) for i, v in enumerate(part.dims)}
        part.last = next((v for v in part.dims if at[v] + log2(v.size) == rounds), None)
        for j, x in enumerate(
            part.operands
        ):  # Each operand gets variables of its own, named so that none has to be renamed later.
            x.own = {
                v: Var(f"last{j}", v.size) if v is part.last else part.plain[v].moved(LEVEL * (j + 1)) for v in x.dims
            }
            main = x.own | main
        part.how = {at[v] + b: (b, main[v].aff) for v in part.dims for b in range(log2(v.size))}
        assert len(part.how) == sum(log2(v.size) for v in part.dims) and max(part.how, default=0) < rounds, at
        part.main, names = main, part.names | main
        part.held = Term(1, tuple(names.values()), tuple(f for x in part.operands for f in x.named.at(names).fs))
        self.trade(
            [product([*public, *secret]).sum(*kept, *at)] if old is None else old,
            [part.held],
            **how | {"by": [*part.definitions, *how.get("by", ())]},
        )
        return part

    def summand(self, s, dims, public, secret, **how):
        """The same for a Summand of the planner. dims maps its axes, and "card", to a variable or a tuple of them; or variables to their rounds."""
        at, rounds = {}, s.r.size
        for axis, vs in dims.items():
            first, vs = (
                (vs, axis)
                if isinstance(axis, Variable)
                else (rounds - log2(self.cards) if axis == "card" else s.at.get(axis, 0), vs)
            )
            for v in reversed(vs if isinstance(vs, tuple) else [vs]):
                at[v], first = first, first + log2(v.size)
        if "only" in s.sizes:
            at[only := Var("only", 2)], public = s.at["only"], [tie(Var("only", 2), 0), *public]
        if getattr(s, "waits", 0):  # Spelled operands are masked, and their terms are left behind.
            assert len(waits := [t for t in public if not t.shown or len(public) == len(s.waits)]) == len(
                s.waits
            ), f"{public} for {s.operands}"
            how["old"] = how.get("old") or [product([*public, *secret]).sum(*at)]
            public, secret = [t for t in public if t not in waits], [*secret, *waits]
        part = self.parts[s] = (self.sloped_part if s.lanes else self.part)(rounds, at, public, secret, **how)
        theirs = sorted(
            s.at[axis] + b
            for a, _, e in s.operands
            for axis, n in a.axes.items()
            if a.strides[axis]
            for b in list(range(log2(n))) * e
        )
        ours = sorted(at[v] + b for t in (*public, *secret) for v in t.free for b in range(log2(v.size)))
        assert [
            a for a in ours if a < rounds - s.per_card * log2(self.cards)
        ] == theirs, f"the operands differ from {s.operands}"
        return part

    def on_sumcheck(self, summands, masks, degree, line):
        self.sumcheck(
            parts := [self.parts.pop(s) for s in summands],
            masks,
            summands[0].r.size,
            degree,
            line.fields["work"],
            line.fields.get("fill"),
            line.fields.get("last"),
            fills=line.fields.get("fills"),
        )
        for s, part in zip(summands, parts):
            if n := len(getattr(s, "waits", ())):
                del part.terms[-n:], part.coefs[-n:], part.secret[-n:]
                part.coef = lambda first=part.coefs[0]: first
        for s in summands:
            self.signal(s)

    def message(self, name, n, fill, work):
        """Returns its n elements. With a fill it comes in turns, and the last turn's draw is the caller's."""
        elements = []
        while len(elements) < n:
            if elements:
                self.draw(work)
            elements += map(self.send(name, fill or n), range(fill or n))
        return elements[:n]

    def sumcheck(self, parts, masks, rounds, D, work, fill=0, last=None, along=None, fills=None):
        """Returns the coins of the rounds. Each part also gets them as .point, with .eps and the leaf .inverse of their product."""
        if masks is None:
            return self.bare_sumcheck(parts, rounds, D, work)

        def mask(index):
            return self.array(masks, i=index)

        sloped = [part for part in parts if part.lanes]
        degrees = [DEGREE if sloped and a < ROUNDS else D for a in range(rounds - 1)] + [last or D]
        eps, *ks = (
            self.label(1, self.now + sum(ceil_div(n, fill or n) for n in degrees[:a])) for a in range(rounds + 1)
        )
        ks, self.last_merge = tuple(ks), ks[-1][0] + 1
        self.unpack(held := [part.held for part in parts])
        for part, cell in zip(parts, find(self.cells, held)):
            part.cell, part.point, part.eps = cell, ks, eps
        riding = self.park({part.cell for part in parts})
        [rider] = find(self.cells, [riding()])
        self.start_rounds(parts, rider, ks)
        self.on_all(("times", eps, "none"), coin(eps))

        U, hidden = Masks(ks, D, DEGREE if sloped else D, degrees[-1], mask), [
            (part, t) for part in parts if part.masked for t in part.secret
        ]
        total = Claim(
            [U.share(-1, 0) * ones(ks), -self.message("mu", 1, fills[0] if fills else fill, work)[0] * ones(ks)], ks
        )
        self.add("merge", total, EQUATION, eps, EQUATION)
        self.cells[:0] = map(Cell, total.terms)
        self.draw(work)

        pads = define("xi", [u := Var("u", max(1, len(hidden)))], mask(U.j.size + u))
        xi = {key: pads(u) for u, key in enumerate(hidden)}
        self.start_sumcheck(masks, U, pads, total)
        for a, k in enumerate(ks):
            for part in sloped if a == ROUNDS else ():
                self.end_slopes(part)
            for part in parts if k == ks[-1] else ():
                self.before_last_round(part, xi)
            message = dict(
                zip(
                    [0, *range(2, degrees[a] + 1)],
                    self.message(
                        "round", degrees[a] + (along[0] if along else 0), fills[a + 1] if fills else fill, work
                    ),
                )
            )
            if along:
                along[1](a, *message[0].leaves, degrees[a])
            sent = [(n, t * ones(ks[a + 1 :])) for n, x in message.items() for t in (x, -U.share(a, n))]
            self.coefficients(ks[a:], sent)
            self.add("steps", EQUATION, [("round", sent)], [], EQUATION)
            self.cells += [Cell(x) for n, t in sent for x in (-coin(k, n) * t, (1 if n else 2) * coin(k) * t)]
            self.draw(work)

        steps, sigma, of_mask = (
            self.on_equation(),
            U.sigma(U.j),
            [cell for cell in self.cells if U.sigma in cell.term.leaves],
        )
        weights = define(
            "weights of masks", [U.j], *(Term(cell.term.coef, (), without(cell.term.fs, sigma.fs)) for cell in of_mask)
        )
        folded, *twins = steps.use(weights.claim, sigma.sum(U.j), n=LEVEL)
        for twin, cell in zip(twins, of_mask):
            steps.collect(twin, cell)
        self.record(steps)
        own = {cell for part in parts for cell in part.cells}
        self.pack("public", [cell for cell in self.cells if cell.term.shown and cell not in own])
        inverse = self.dismount(rider, riding, [eps, *ks])
        self.unfold([folded.term], U.sigma)

        values = self.message("masked values", len(hidden), fills[-1] if fills else fill, work)
        said = {
            (part, t): Claim([part.values[t], *padding(xi[part, t], ks[-1]), -values[u]])
            for u, (part, t) in enumerate(hidden)
        }
        for claim in said.values():
            self.says(claim)
        for part, old in [(part, [cell.term for cell in part.cells]) for part in parts]:
            self.end_part(part, old, inverse, said)
        if hidden:
            self.unfold([cell.term for cell in self.cells if pads in cell.term.leaves], pads)
            self.draw(work)
        self.trace.append((self.where, ks, self.absorb(), [part.coef for part in parts]))
        return ks

    def bare_sumcheck(self, parts, rounds, D, work):
        """The same without masks."""
        ks = tuple(self.label(1, self.now + a) for a in range(rounds))
        self.last_merge = ks[-1][0] + 1
        self.unpack(held := [part.held for part in parts])
        for part, cell in zip(parts, find(self.cells, held)):
            part.cell, part.point, part.eps, part.bare = cell, ks, None, True
        riding = self.park({part.cell for part in parts})
        [rider] = find(self.cells, [riding()])
        self.start_rounds(parts, rider, ks)
        for a, k in enumerate(ks):
            for part in parts if k == ks[-1] else ():
                self.before_last_round(part, {})
            message = zip([0, *range(2, D + 1)], self.message("bare round", D, 0, work))
            sent = [(n, x * ones(ks[a + 1 :])) for n, x in message]
            self.open_coefficients(ks[a:], sent)
            self.add("steps", EQUATION, [("round", sent)], [], EQUATION)
            self.cells += [Cell(x) for n, t in sent for x in (-coin(k, n) * t, (1 if n else 2) * coin(k) * t)]
            self.draw(work)
        own = {cell for part in parts for cell in part.cells}
        self.pack("public", [cell for cell in self.cells if cell.term.shown and cell not in own])
        inverse = self.dismount(rider, riding, ks)
        told = [(part, t) for part in parts if part.masked for t in part.secret]
        values = self.message("bare values", len(told), 0, work)
        said = {(part, t): Claim([part.values[t], -values[u]]) for u, (part, t) in enumerate(told)}
        for claim in said.values():
            self.says_openly(claim)
        for part, old in [(part, [cell.term for cell in part.cells]) for part in parts]:
            self.end_part(part, old, inverse, said)
        if told:
            self.draw(work)
        self.trace.append((self.where, ks, self.absorb(), [part.coef for part in parts]))
        return ks

    def park(self, own):
        """All other terms ride along as one."""
        bundles = {bundle() for bundle in self.bundles}
        loose = [cell for cell in self.cells if cell not in own and not cell.term.shown and cell.term not in bundles]
        BUNDLED.update(cell.term for cell in loose)
        self.bundles += [
            self.pack("bundle", some) for some in batched(loose, 48)
        ]  # A small one is quick to open again.
        riding = self.pack("riding", [cell for cell in self.cells if cell not in own])
        riding.shown = False  # It stays apart even if it is public.
        return riding

    def dismount(self, rider, riding, ks):
        inverse = self.invert(ks)
        self.on_all(("scale", inverse()), inverse())
        self.trade([rider.term], [riding()], by=[inverse])
        self.spread(riding)
        return inverse

    def on_all(self, step, around):
        self.add("steps", EQUATION, [step], [], EQUATION)
        for cell in self.cells:
            cell.term = around.inside(cell.term)

    def invert(self, ks):
        """The leaf's claim says that it cancels these coins."""
        leaf = define("inverse", [], (coins := define("coins", [], ones(ks))).power(PRIME - 2))
        self.add("invert", leaf, coins, leaf.claim)
        leaf.claim = equal(leaf() * ones(ks), ONE)
        return leaf

    def start_rounds(self, parts, rider, ks):
        work = self.on_equation()
        for part in parts:
            part.ties = []
            for j, x in enumerate(part.operands):
                for main, own in ((part.main[v], own) for v, own in x.own.items() if own is not part.main[v]):
                    fs, at = part.cell.term.fs, len(part.ties) + j
                    work.copy(part.cell, main.aff, own, (*fs[:at], fs[at].sub({main: own.aff}), *fs[at + 1 :]))
                    part.ties += single(("tie", log2(own.size)), main, own).fs
        how = {part.cell: part.how for part in parts} | {rider: {}}
        work.steps += [("start", k, [some(how[cell].get(a)) for cell in self.cells]) for a, k in enumerate(ks)]
        rider.term = ones(ks[::-1]) * rider.term
        for part in parts:
            bound, operands = part.cell.term.bound, part.cell.term.fs[len(part.ties) :]
            bits = [
                bit(k, b, own) for x in part.operands for v, own in x.own.items() for b, k in enumerate(part.coins(v))
            ]
            rest = tuple(t.fs[0] for t in bits) + ones(k for a, k in enumerate(ks) if a not in part.how).fs + operands
            work.apply(part.cell, ("order", List(bound), List((*part.ties, *rest))), Term(1, bound, rest))
            work.steps += [("rw", 0, "untie")] * len(part.ties)
        self.record(work)

    def before_last_round(self, part, xi):
        """Each operand becomes a leaf that has the coins so far. The masked ones then get their pads."""
        work, ks, part.values, part.folds, part.padded = self.on_equation(), part.point, {}, {}, ()

        def fold(leaf, values, n):
            body, t = (-leaf.claim.terms[1]).instance(values, n), part.cell.term
            cell, twin = work.use(leaf.claim, Term(1, without(t.bound, body.bound), without(t.fs, body.fs)), values, n)
            work.order(twin, t.bound, twin.term.fs)
            work.collect(twin, part.cell)
            part.cell = cell

        for j, x in reversed(list(enumerate(part.operands))):
            last, kept = [part.last] * (part.last in x.dims), [part.names[v] for v in part.kept if v in x.named.free]
            if x.term not in part.folds:
                bits = product(
                    bit(k, b, part.plain[v]) for v in x.dims for b, k in enumerate(part.coins(v)) if k != ks[-1]
                )
                body = (bits * x.named.at(part.names | part.plain)).sum(
                    *(part.plain[v] for v in x.dims if v is not part.last)
                )
                part.folds[x.term] = part.common.get(body) or part.common.setdefault(
                    body, define("fold", kept + [part.plain[v] for v in last], body)
                )
            fold(part.folds[x.term], {part.plain[v]: x.own[v].aff for v in last}, LEVEL * (j + 1))
            own = [x.own[v] for v in last]
            part.values[x.term] = (
                product(bit(ks[-1], log2(v.size) - 1, v) for v in own) * part.folds[x.term](*kept, *own)
            ).sum(*own)
        part.missing = define(
            "other coins", [], ones([*[part.eps] * (not part.bare), *(k for a, k in enumerate(ks[:-1]) if a not in part.how)])
        )
        fold(part.missing, {}, LEVEL)
        part.factor, part.cells = part.missing() * ones(ks[-1:] * (not part.last)), [part.cell]
        part.public = part.factor * product(part.values[x.term] for x in part.operands if not x.secret)
        secrets = [x.term for x in part.operands if x.secret and part.masked and not part.bare]
        if len(secrets) > 3:
            return self.pad_in_leaves(part, secrets, xi, work)
        for n, t in enumerate(secrets):
            for before in choices(*([part.values[u], *padding(xi[part, u], ks[-1])] for u in secrets[:n])):
                pad = product([part.public, *before, xi[part, t], *map(part.values.get, secrets[n + 1 :])])
                work.steps.append(("pad", ks[-1], pad))
                self.cells[:0] = map(Cell, padding(pad, ks[-1]))
                part.cells += self.cells[:2]
        self.record(work)

    def pad_in_leaves(self, part, secrets, xi, work):
        """A value and its pad are one term, since X^2 - X is minus the product of both weights of a bit. So a long product stays one term."""
        k, a, term = part.point[-1], Var("pad", 2), part.cell.term
        for n, t in enumerate(secrets):
            fold = part.folds[t]
            [v] = fold.claim.free or [Var("no last", 2)]
            values = [fold(v)] if fold.shape else [tie(v, b) * fold() for b in range(2)]
            G = define(
                "padded",
                [a, v],
                *(tie(a, b) * x for b in range(2) for x in values),
                -tie(a, 0) * tie(v, 2 ** (top := log2(v.size) - 1)) * xi[part, t],
            )
            pad = product(
                [part.public, *part.padded, xi[part, t], *(later := [*map(part.values.get, secrets[n + 1 :])])]
            )
            part.padded += ((G(a, v) * bit(k, 0, a) * bit(k, top, v)).sum(a, v),)
            self.cells[:0] = map(Cell, padding(pad, k))
            more = exchange(
                self.cells, [term, *padding(pad, k)], [term := product([part.public, *part.padded, *later])], by=[G]
            )
            work.steps += [("pad", k, pad), *more.steps]
            work.used |= more.used
        part.cells = find(self.cells, [term])
        self.record(work)

    def end_part(self, part, old, inverse, said):
        part.inverse, part.coef = inverse, define("coef", [], inverse() * (part.factor if part.kept else part.public))
        by = [
            part.coef,
            *(leaf for t, leaf in part.folds.items() if part.kept or t in part.secret),
            *part.eq(*part.dims).leaves,
        ]
        if part.masked:
            claims = [said[part, x.term] for x in part.operands if x.secret]
            self.trade(
                old,
                [part.coef() * product(-c.terms[-1] for c in claims)],
                by=[
                    part.coef,
                    *(
                        [self.show(equal(x, -c.terms[-1]), x.leaves, [(c, -ONE)]) for x, c in zip(part.padded, claims)]
                        or [(c, len(c.terms) - 1) for c in claims]
                    ),
                ],
            )
            part.coefs = [coin(self.label(1, self.now)) for _ in part.secret]
            old = [self.join(said[part, t], eta)[0] for t, eta in zip(part.secret, part.coefs)]
        else:
            part.coefs = [part.coef()]

        def terms(form):
            values = {x.term: part.at_point(form(x)) for x in part.operands}
            values = (
                [product(values[x.term] for x in part.operands).sum(*part.kept)]
                if part.kept
                else map(values.get, part.secret)
            )
            return [coef * value for coef, value in zip(part.coefs, values)]

        old, part.terms = self.trade(old, terms(lambda x: x.named), by=by), terms(lambda x: x.term)
        if old != part.terms:
            self.trade(old, part.terms, by=part.definitions)


def padding(t, k):
    return [coin(k, 2).inside(t), -coin(k).inside(t)]
