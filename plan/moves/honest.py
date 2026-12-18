# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""How the honest prover makes messages and commitments, and why the claims on them hold. Nothing is worked out before plans.py asks."""

from collections import defaultdict
from functools import cache, cached_property, partial
from types import SimpleNamespace

import numpy as np

from plan.moves import rules
from plan.moves.algebra import Work, chain
from plan.moves.folding import FOLD
from plan.moves.later import Guess, either, share_out
from plan.moves.plans import How, Slots, body, encoded
from plan.moves.schedule import Reason
from plan.moves.syntax import (
    ONE,
    Claim,
    Leaf,
    List,
    Term,
    Var,
    coin,
    constants,
    define,
    equal,
    in_field,
    numbered,
    product,
    tie,
    variables,
)


def placed(vs, args, *terms):
    """Terms on vs that put these terms, whose variables are those of the arguments, at the arguments."""
    pairs = [(v, a) for v, a in zip(vs, map(rules.aff, args)) if a.alone is not v]
    return [
        (product(tie(*pair) for pair in pairs) * t).sum(*{v: None for _, a in pairs for _, v in a.ms}) for t in terms
    ]


def fresh(*sizes):
    return tuple(Var(f"index {n}", size) for n, size in enumerate(sizes))


class Honest:
    def __init__(self, *args):
        self.hows, self.truths, self.reverse, self.twins, self.given_acts, self.origins, self.promised, self.tape = (
            {} for _ in range(8)
        )
        self.areas, self.entries, self.rounds_sent, self.slots_of, self.blocks, self.sizes = (
            defaultdict(dict),
            defaultdict(dict),
            {},
            {},
            {},
            {},
        )
        self.answers, self.sealed, self.mask_body, self.own_checks, self.hopes, self.joined = [], [], [], [], [], {}
        self.skips = []
        self.taken = set()
        super().__init__(*args)
        self.solved = self.shared("solved", dict)
        self.holds(Claim([0 * ONE]))

    def held_at_first(self):
        words = [x for x in (self.given, self.guard) if x]
        return [rules.FORMAT, *(claim for x in words for claim in (x.weights.claim, *self.encodings(x.word, x.V)))]

    # Reasons

    def reason(self, claim, by=(), adding=(), expand=0):
        def find():
            with in_field(claim.field):
                found = by() if callable(by) else by
                work = guess and guess.pop().serves(found, adding) or either(claim, found, adding, expand)
            return Reason(list(work.used), [claim], None, work.steps and [chain(work.steps)], self.where)

        guess = []
        if {type(by), type(adding)} <= {list, tuple}:
            find.guess = lambda: guess.append(Guess(claim, by, adding, expand)) or guess[0]
        return cache(find)

    def look_ahead(self):
        super().look_ahead()
        finds = {x: None for b in self.branches for x in b.truths.values() if hasattr(x, "guess")}
        share_out([x.guess() for x in finds], 8)

    def holds(self, claim, *how, **more):
        for b in getattr(self, "branches", [self]):
            b.truths.setdefault(claim, self.reason(claim, *how, **more))
        return [claim]

    def honestly(self, needs, gives, steps):
        self.truths |= dict.fromkeys(gives, lambda: Reason(list(needs), gives, None, steps, self.where))

    def by_rule(self, rule, **how):
        for x in rule.needs if how else ():
            if isinstance(x, Claim):
                self.holds(x, **how)
        found = dict.fromkeys(rule.gives, lambda: Reason(rule.needs, rule.gives, rule.words, None, self.where))
        self.afterwards(lambda: self.truths.update(found)) if rule.words[0] == "cross" else self.truths.update(found)
        return rule.gives

    def show(self, claim, by=(), adding=(), expand=0):
        """A claim that was added once follows from the result."""
        for x, sign in ((*item, ONE)[:2] for item in adding if len(item) < 3):
            if sign in (ONE, -ONE):
                others = [(y, sign * (more[0] if more else ONE), *more[1:]) for y, *more in adding if y != x]
                for b in self.branches:
                    b.reverse.setdefault(x, self.reason(x, by, [(claim, sign), *others], expand))
        return super().show(claim, by, adding, expand)

    def way_forward(self, rule):
        """What the plan needs for the next state of a claim in another field, and why it then knows it."""
        return rule.needs, ("infer", rule.words)

    def makes(self, leaf, vs, *terms):
        for b in self.branches:
            b.hows[leaf] = lambda: body(equal(leaf(*vs), *terms))
        return [equal(leaf(*vs), *terms)]

    @cache
    def stream(self, buffer):
        """The numbers of the program's one line "random" that writes this buffer. Only sealed masks may replace some."""
        (first, *others), sealed = self.writers[buffer], {
            x.buffer for x in getattr(self.F.engine, "whole_program", self.p).sealed.values()
        }
        assert (first.op, first.fields["key"]) == ("random", "proof") and all(
            sealed.intersection(line.reads["p"]) for line in others
        ), buffer.name
        leaf = Leaf(buffer.name, (self.cards if buffer.each else 1, buffer.n))
        leaf.label = first.fields["label"]
        return leaf

    @cached_property
    def writers(self):
        found = defaultdict(list)
        for line in (line for p in {self.p, getattr(self.F.engine, "whole_program", self.p)} for line in p.lines):
            for buffer in line.writes:
                found[buffer].append(line)
        return found

    def random(self, leaf, after=(), tape=None):
        """A vector that the schedule defines takes a slot for each entry. tape(indices) are the terms on streams that it stands for; filler has none."""
        self.tape[leaf] = tape and equal(leaf(*(vs := fresh(*leaf.shape))), *tape(*vs))
        slots = self.slots_of[leaf] = Slots(leaf.shape[0] if leaf.claim else 1)
        slots.after += after
        self.hows[leaf] = lambda: How(
            ("scalars", slots, slots.count - 1) if leaf.claim else ("random", slots, leaf.tops)
        )
        return leaf

    def binary(self, a, width):
        """Returns the leaf of a's bits, that they are bits, and that they spell a."""
        b, k, vs, powers = (
            Leaf("binary", (width, *a.shape)),
            Var("its bit", width),
            fresh(*a.shape),
            constants(*(2**n for n in range(width))),
        )
        self.hows[b] = lambda: How(("binary", a, a.tops, width), [a])
        [spelled] = self.by_rule(rules.spell(b, a, vs, width))
        return (
            b,
            *self.by_rule(rules.binaryBits(b, a, k, vs)),
            *self.holds(equal((powers(k) * b(k, *vs)).sum(k), a(*vs)), [powers], [(spelled,)]),
        )

    # Arrays side by side

    def join_parts(self, leaf, parts, other, gap):
        """parts maps a first index to a leaf, and gap(first, n) makes one for a run that none covers."""
        laid, first = [], 0
        for start, part in [*sorted(parts.items(), key=lambda item: item[0]), (leaf.shape[0], None)]:
            laid += [(first, gap(first, n)) for n in [start - first] if n] + [(start, part)] * bool(part)
            first = start + (part.shape[0] if part else 0)
        return How(
            ("join", other, [(x, Var("part", x.shape[0])) for _, x in laid]),
            [x for _, x in laid],
            [part_of(leaf, *item, other) for item in laid],
        )

    def fills(self, array, index, *terms, whole=None):
        """Returns the claim that the array, which lies in a sheet, has these entries."""
        entry, whole = self.array(array, index), whole or array
        (card, at), sheet = entry.fs[0].args, entry.leaves[0]
        vs = fresh(whole.size, self.cards)
        area = self.areas[sheet].setdefault(whole.offset, Leaf("area", (whole.size, self.cards)))
        laid = placed(vs, [at._replace(c=at.c - whole.offset), card], *terms)
        area.terms = getattr(area, "terms", []) + [
            t.at(idle) if (idle := {v: 0 for v in t.free if not v.top and v not in vs}) else t for t in laid
        ]
        self.hows[area] = lambda: body(equal(area(*vs), *area.terms))
        flat, same = self.transposed(sheet)
        return self.holds(
            equal(entry, *terms),
            lambda: [same, part_of(flat, whole.offset, area, vs[1:]), equal(area(*vs), *area.terms)],
        )

    def from_areas(self, leaf, vs, pieces):
        """The leaf is made from areas alone, since their sheets may hold the masks that hide it. A piece is (an entry of a sheet, the leaf's term on it)."""

        @cache
        def found():
            terms, by = [], {}
            for entry, term in pieces:
                (card, at), sheet = entry.fs[0].args, entry.leaves[0]
                first, (flat, same) = max(x for x in self.areas[sheet] if x <= at.c), self.transposed(sheet)
                terms.append(term((area := self.areas[sheet][first])(at._replace(c=at.c - first), card)))
                by |= dict.fromkeys([same, part_of(flat, first, area, fresh(*area.shape)[1:])])
            return [equal(leaf(*vs), *terms), *by]

        self.hows[leaf] = lambda: body(found()[0])
        self.holds(leaf.claim, found)

    @cache
    def transposed(self, sheet):
        flat, (card, i) = Leaf("areas", sheet.shape[::-1]), sheet.claim.free
        self.hows[flat] = lambda: self.join_parts(
            flat, self.areas[sheet], list(fresh(1, card.size)[1:]), lambda _, n: define("zeros", fresh(n, card.size))
        )
        self.hows[sheet] = lambda: body(equal(sheet(card, i), flat(i, card)))
        return flat, equal(sheet(card, i), flat(i, card))

    def in_pool(self, masks, part, first=0):
        pool = self.leaves[masks.buffer]
        self.areas[pool][masks.offset + first] = part
        return part_of(pool, masks.offset + first, part, [])

    def on_sheet(self, sheet):
        super().on_sheet(sheet)
        c, leaf, (card, row, col) = (
            sheet.commitment,
            self.leaves[sheet.buffer],
            variables(card=self.cards, **sheet.commitment.parts[0].axes),
        )
        for b in self.branches:
            b.transposed(leaf)
            b.committed[c].pieces.append((own := SimpleNamespace(leaf=leaf), (card, (row, col)), card, row, col))
            b.holds(leaf.claim, lambda b=b, own=own: b.rows_of(c)[1] + own.laid)
        for area, array in sheet.dealt:
            pool, j = self.leaves[array.buffer], Var("j", area.size)
            self.hows[pool] = lambda pool=pool, array=array: self.join_parts(
                pool,
                self.areas[pool],
                [],
                lambda at, n: self.random(
                    Leaf("unused masks", [n]), tape=lambda i: [self.stream(array.buffer)(0, at + i)]
                ),
            )
            self.holds(pool.claim, self.fills(area, dict(card=card, i=j), pool((card, j))))

    def on_words(self, c):
        super().on_words(c)
        for w in c.words:
            card, word, row, i = variables(card=self.cards, word=w.width, row=w.rows, i=w.run)
            self.committed[c].pieces.append(
                (self.committed[w], (card, (row, i), word), card, row, w.first + w.width * i + word)
            )
            self.holds(self.words(w).claim, lambda w=w: self.rows_of(c)[1] + self.committed[w].laid)

    # Commitments

    def encodings(self, word, V):
        return [encoded(*x).claims[0] for x in ((word.f, rules.DOMAIN, V), (word.ans, word.z, V, word.code.skip))]

    def on_commit(self, c):
        new = c not in self.committed
        super().on_commit(c)
        if new:
            x, T, cards = self.committed[c], c.code.ways * c.code.tails, self.cards
            (f, ans, z, rows, code), x.pieces = x.word, []
            V = x.rows = x.V if code.len > T else Leaf("empty rows", (T + 1, rows))
            self.hows |= {
                f: lambda: encoded(f, rules.DOMAIN, V),
                ans: lambda: encoded(ans, z, V, code.skip),
                V: lambda: self.rows_of(c)[0],
            }
            last = c.kind == "last commitments"
            self.blocks[f] = (
                [(0, cards, T), (3 * cards, rows - 3 * cards, T)][: 1 + (rows > 3 * cards)] if last else [(0, rows, T)]
            )
            self.answers.append((ans, f, z))
            self.skips.append((1, f, code.skip))
            j, k = variables(j=T, k=max(1, code.len - T))
            x.uniform = last and self.random(
                Leaf("uniform rows", (cards, 2, code.len)),
                tape=lambda card, row, col: [
                    (tie(col, j) * self.stream(c.tail.buffer)(card, T + T * row + j)).sum(j),
                    (tie(col, T + k) * self.stream(c.parts[1].buffer)(card, (row, k))).sum(k),
                ],
            )

    @cache
    def rows_of(self, c):
        """How the rows are made, and for each block the equations that give its entries past the tails."""
        x, blocks, claims, by, first = self.committed[c], [], [], [], 0
        for lo, n, T in self.blocks[x.word.f]:
            vs, parts = fresh(x.rows.shape[0] - T, n), {}
            for own, index, *at in x.pieces * (not lo):
                col, row = x.entry(*at).fs[0].args
                own.part = parts[col.c - T] = define(
                    "part",
                    ws := fresh(col.most - col.c + 1, n),
                    *placed(ws, [col._replace(c=0), row], own.leaf(*index)),
                )
            load = Leaf("load", (v.size for v in vs))
            self.hows[load] = partial(
                self.join_parts, load, parts, list(vs[1:]), lambda _, size, n=n: define("zeros", fresh(size, n))
            )
            for (own, *_), (start, part) in zip(x.pieces, parts.items()):
                own.laid = [part_of(load, start, part, vs[1:]), part]
            card, j, r = variables(card=self.cards, j=c.code.tails, r=n * c.code.ways // self.cards)
            entry = self.stream(c.tail.buffer)(card, lo // self.cards * j.size + rules.aff((r, j)))
            tail = self.random(
                Leaf("tail", (T, n)),
                [load],
                lambda *vs: placed(vs, [(j, card), r] if c.woven else [j, (r, card)], entry),
            )
            blocks.append((n, T, tail, load))
        if x.uniform:
            (card, _, col), row = fresh(*x.uniform.shape), Var("row", 2 * self.cards)
            blocks.insert(
                1,
                (
                    row.size,
                    0,
                    load := define("uniform", [col, row], *placed([row], [(FOLD, card)], x.uniform(card, FOLD, col))),
                    load,
                ),
            )
        for n, T, tail, load in blocks:
            col, row = numbered(load.shape[0] - 1, 0), numbered(n - 1, 1)
            claims += [equal(x.rows(T + col, first + row), load(col, row))]
            by.append([claims[-1], *[load] * bool(load.claim)])
            claims += [equal(x.rows(col := numbered(T - 1, 0), first + row), tail(col, row))] if T else []
            first += n
        return How(("rows", x.rows.shape[0], blocks), [leaf for block in blocks for leaf in block[2:]], claims), *by

    def last_rows(self, end):
        for b in self.branches:
            for sheet, shown in zip(end.sheets if b is self or len(end.sheets) == 1 else b.ending.sheets, end.shown):
                x, vs = b.committed[sheet.commitment], fresh(*shown.shape)
                how, (row, _, col), M = b.rows_of(sheet.commitment)[0], vs, Leaf("first rows", shown.shape[::-2])
                parts = dict(zip((0, how.reads[0].shape[0]), how.reads))
                b.hows[M] = lambda b=b, M=M, parts=parts: b.join_parts(M, parts, [row], None)
                same, cover = equal(M(col, row), x.V(col, row)), b.in_ranges(
                    col, [part.shape[0] for part in parts.values()]
                )
                b.holds(
                    same,
                    [*how.claims[:2], *(part_of(M, *item, [row]) for item in parts.items())],
                    [(cover, -t) for t in same.terms],
                )
                b.slots_of[x.uniform].after.append(M)
                b.joined[shown] = sheet.commitment, [
                    *b.makes(shown, vs, x.uniform(*vs), end.e.at({FOLD: vs[1]}) * M(col, row)),
                    same,
                ]

    def uniform_rows(self, shown, card, G, col, member, by):
        for b in self.branches:
            c, sent = b.joined[shown]
            b.holds(member, [*by, *sent, *b.makes(G, [col, FOLD], b.committed[c].uniform(card, FOLD, col))])

    def last_checks(self, x, checks, card):
        row = Var("both", 2 * self.cards)
        for check, a in zip(checks, (x.columns, x.word.ans)):
            for b in self.branches:
                b.holds(
                    check,
                    lambda b=b: [
                        x.columns,
                        *self.encodings(x.word, x.V),
                        *b.joined[x.shown][1],
                        *b.rows_of(b.joined[x.shown][0])[2],
                    ],
                )
            [i], [around] = a.claim.free[:1] if a.claim else check.free[:1], placed([row], [(FOLD, card)], ONE)
            self.solves(
                Claim([-a(i, self.cards + row), *map(around.inside, check.terms[1:])]),
                check,
                [i, row],
                -around,
                self.cards,
            )

    def solves(self, claim, check, vs, around=-ONE, first=0):
        self.solved[claim.terms[0].leaves[0]] = (
            claim,
            [chain(Work(claim.terms).finish([(check, around)]).steps)],
            vs,
            first,
        )

    def unused(self, c):
        """The promise that the weights are 0 in the rows of a commitment that the branch doesn't use."""
        weights, row = self.given.weights, Var("unused", c.rows * self.cards)
        self.promised[zero := equal(weights(weights.claim.free[0], self.given.first[c] + row))] = None
        return [(weights.claim, 1), zero]

    # Sum-checks

    def stacked_message(self, leaf):
        """Filler takes the entries that no message has."""
        entries = self.entries[leaf]
        if missing := [n for n in range(leaf.shape[0]) if n not in entries]:
            filler = self.random(define("filler", fresh(len(missing))))
            entries |= {n: [filler(m)] for m, n in enumerate(missing)}
        claims = [equal(leaf(n), *entries[n]) for n in range(leaf.shape[0])]
        return How(
            ("stack", [entries[n] for n in range(leaf.shape[0])]),
            {x: None for terms in entries.values() for x in Claim(terms).leaves},
            claims,
        )

    def entry_is(self, message, *terms):
        self.entries[message.leaves[0]][message.fs[0].args[0].c] = list(terms)
        self.slots_of[terms[0].leaves[0]].after += Claim(terms).leaves
        return equal(message, *terms)

    def says(self, claim):
        value, *pads, message = claim.terms
        self.holds(claim, [self.entry_is(-message, *pads, value)])

    def masked(self, message, share, *rest):
        """The claim that the message is the masks' share and the rest."""
        weights, sigma = share.leaves
        entry = self.entry_is(message, *((w * sigma(at)).sum(*vs) for at, w, *vs in weights.pieces), *rest)
        return self.holds(equal(message, share, *rest), [weights, entry])[0]

    def ranks_once(self, order):
        j, t, other = (Var(word, order.shape[0]) for word in ("j", "t", "other"))
        once = equal((order(j, t) * order(other, t)).sum(t), tie(j, other))
        if once not in self.truths:
            by = [order]
            for turned in order.reads:
                m, h, k = (Var(word, turned.shape[0]) for word in "mhi")
                by += self.holds(
                    equal((turned(m, k) * turned(h, k)).sum(k), tie(m, h)),
                    [turned],
                    [(self.in_ranges(m, [1] * m.size), tie(m, h))],
                    m.size,
                )
            self.holds(once, by, [(self.in_ranges(j, order.runs), tie(j, other))])
        return once

    def start_sumcheck(self, masks, U, pads, total):
        order, n, pool = U.order, U.j.size, self.stream(masks.buffer)
        t = Var("t", n)
        part = define(
            "masks in order",
            [t],
            (
                order(U.j, t)
                * self.random(U.sigma, tape=lambda j: [(order(j, t) * pool(0, masks.offset + t)).sum(t)])(U.j)
            ).sum(U.j),
        )
        self.holds(U.sigma.claim, [self.in_pool(masks, part), part, self.ranks_once(order)])
        if masks.size > n:
            self.holds(
                pads.claim, [self.in_pool(masks, self.random(pads, tape=lambda u: [pool(0, masks.offset + n + u)]), n)]
            )
        share, mu = (stripped(x, len(U.ks)) for x in total.terms)
        self.holds(total, adding=[(self.masked(-mu, share), product(map(coin, U.ks)))])

    def round_polynomial(self, ks, D):
        k, once = ks[0], coin(ks[0]).fs[0]
        terms = [cell.term for cell in self.cells if [f for f in cell.term.fs if f.head[1] == k] != [once]]
        self.hows[a := Leaf("coefficients", [D + 1])] = lambda: How(
            ("coefs", k, List(ks[1:]), terms, D), Claim(terms).leaves
        )
        return a

    def open_entry(self, message, term):
        """Public leaves decide it."""
        [leaf] = message.leaves
        leaf.open = True
        self.entries[leaf][message.fs[0].args[0].c] = [term]
        return equal(message, term)

    def says_openly(self, claim):
        self.holds(claim, [self.open_entry(-claim.terms[1], claim.terms[0])])

    def open_coefficients(self, ks, sent):
        a = self.round_polynomial(ks, sent[-1][0])
        self.rounds_sent[id(sent)] = a, *(self.open_entry(stripped(x, len(ks) - 1), a(n)) for n, x in sent)

    def coefficients(self, ks, sent):
        a = self.round_polynomial(ks, sent[-1][0])
        sent_terms = [stripped(t, len(ks) - 1) for _, t in sent]
        self.rounds_sent[id(sent)] = a, *(
            self.masked(x, -share, a(n)) for (n, _), x, share in zip(sent[::2], sent_terms[::2], sent_terms[1::2])
        )

    # Clients

    def tells(self, claim, masks):
        (_, message, *terms), t = claim.terms, Var("t", masks.size * self.cards)
        [sent], vs = message.leaves, fresh(self.cards, masks.size)
        source = getattr(masks, "sealed", masks)
        axes = variables(**{f"its {axis}": n for axis, n in source.axes.items()})
        at = source.offset + sum(source.strides[axis] * v for axis, v in zip(source.axes, axes))
        for card in range(self.cards):
            assert self.taken.isdisjoint(
                own := {(source.buffer, n) for n in source.offset + source.card * card + steps(source)}
            ), "a mask serves twice"
            self.taken |= own
        self.sealed.append(
            x := self.random(
                Leaf("sealed masks", sent.shape),
                Claim(terms).leaves,
                lambda card, i: placed([i], [axes], self.stream(source.buffer)(0, source.card * card + at)),
            )
        )
        flat = define("sealed masks", [t], *placed([t], [vs], x(*vs)))
        claim.mask, claim.by = x(*message.fs[0].args), [self.in_pool(masks, flat), flat]
        self.holds(claim, [*self.makes(sent, vs, x(*vs), *placed(vs, message.fs[0].args, *terms)), *claim.by])

    def own_claims(self, said, in_slot, masked, check):
        self.mask_body += [t for t in in_slot(ONE, [said.mask]).terms[1:] if t not in self.mask_body]
        self.own_checks.append(check)
        self.holds(masked, lambda: [self.seal(), *self.one_holder(), *said.by])

    def seal(self):
        self.given_acts[claim := equal(self.mask, *self.mask_body)] = [], ("know", True, "seal")
        return claim

    @cache
    def one_holder(self):
        (a, b), numbers = fresh(self.slots, self.slots), [x for x in self.own if x.name in ("number", "reveal")]
        return [equal(x(a) * y(b), *[tie(a, b) * x(a)] * (x is y)) for n, x in enumerate(numbers) for y in numbers[n:]]

    def small_checks(self):
        checks = super().small_checks()
        self.promised |= dict.fromkeys([*checks, *self.one_holder()] * bool(self.holders))
        self.seal()
        return checks

    def mask_check(self):
        if self.tie:
            return ([], []), []
        mask, (one, *_) = self.mask, self.small_checks()
        tellings = {check: product(map(tie, mask.free, check.terms[0].fs[-1].args)) for check in self.own_checks}
        work = Work([mask, *(rest := [x * t for check, x in tellings.items() for t in check.terms[1:]])])
        work.todo += (cells := work.use(one, mask if rest else -ONE))
        rest_of = cells[-1]
        for turn in self.spread_turns()[:-1]:
            work.cut(rest_of, rest_of.term.bound[-1], turn.bound[0].size)
            cells.append(rest_of := work.todo[-1])
        for cell, v in ((cell, v) for cell in cells[1:] for v in mask.free):  # one telling at a time
            work.copy(cell, v.aff, w := Var("its telling", 2), cell.term.at({v: w}).fs)
            work.cut(cell, w, 1)
        return (List(mask.free), rest), [chain(work.finish((check, -x) for check, x in tellings.items()).steps)]

    def pin(self):
        """The claim that gives the verdict."""
        if self.own[-1].name == "told":
            return (nothing := Claim([self.own[-1]()])), [chain(Work(nothing.terms).finish([(nothing, -ONE)]).steps)]
        if not self.reads:
            return Claim([]), []
        check, verdict = next(x for x in self.own_checks if self.own[-1] in x.leaves), self.own[-1]()
        k = Term(fs=check.terms[-1].fs[:1])
        work = Work(terms := [verdict * k, *check.terms[:-1]]).finish([(check, -ONE), (self.small_checks()[1], k)])
        return Claim(terms), [chain(work.steps)]


def part_of(leaf, first, part, other):
    return equal(leaf(first + (v := Var("part", part.shape[0])), *other), part(v, *other))


def steps(array):
    return sum(
        np.ix_(*(array.strides[axis] * np.arange(n) for axis, n in array.axes.items())), np.zeros((), int)
    ).ravel()


def stripped(t, n):
    return t._replace(fs=t.fs[: len(t.fs) - n])
