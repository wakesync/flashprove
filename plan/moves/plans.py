# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes the honest prover's plan for each branch, and the view. A leaf is made, and a claim shown, just before it is needed. See README.md."""

import sys
from collections import defaultdict, namedtuple

from plan.exact import MASK_BITS
from plan.moves import rules
from plan.moves.algebra import Work, chain
from plan.moves.fields import Long, down, exactly
from plan.moves.later import Guess, wait
from plan.moves.ordering import Ordering
from plan.moves.schedule import EQUATION
from plan.moves.shares import write_lines
from plan.moves.syntax import (
    EXACT,
    GIVEN,
    ONE,
    Claim,
    Gap,
    Leaf,
    List,
    Reason,
    Term,
    Writer,
    equal,
    in_field,
    numbered,
    of_field,
    props,
)
from plan.progress import told

How = namedtuple("How", "words reads claims", defaults=((), ()))
OF_GHOSTS = {"refBits", "nearIs", "setting", "settingAt"}  # The plan makes these ghosts itself.
RANDOM = {"random", "scalars", "words", "elems", "longs", "pairs"}
LUCKY_IN_G = {"byNet", "byRound", "unfolded", "inK"}


class Slots:
    """Random numbers. They come after all that the messages which they cover read."""

    def __init__(self, count=1):
        self.count, self.after, self.first = count, [], None

    def __int__(self):
        return self.first


def body(claim):
    terms = [-t for t in claim.terms[1:]]
    return How(
        ("body", List(a.alone for a in claim.terms[0].fs[0].args), [], List(terms)), Claim(terms).leaves, [claim]
    )


def encoded(f, points, V, skip=0):
    vs = numbered(f.shape[0] - 1, 2), numbered(f.shape[1] - 1, 1), numbered(V.shape[0] - 1, 0)
    if skip:
        return body(rules.answered(skip, f, points, V, *vs))
    return How(("eval", points, V, *vs), [points, V], [rules.evaluated(f, points, V, *vs)])


def leaves_in(x):
    return (
        x.leaves
        if isinstance(x, (Claim, Term))
        else [x] if isinstance(x, Leaf) else [y for item in x for y in leaves_in(item)] if isinstance(x, tuple) else []
    )


def ghost(fact):
    return getattr(fact[1], "T", fact[1])


def computed(move):
    """The leaf of a move that the verifier runs itself, if all that it reads is shown."""
    return (
        move[1]
        if move[0] == "define"
        else ghost(move[1]) if move[0] == "ghost" and (ghost(move[1]).shown or ghost(move[1]).veiled) else None
    )


class Noting(Ordering):
    """Puts notes between the moves: what a side must know to follow the next ones, and what it then has."""

    chosen = False

    def note(self, needs, gives, must=True):
        self.moves.append(
            (
                "note",
                None if self.chosen or not must else self.side,
                [x for x in needs if x != EQUATION],
                gives,
                must,
                self.where,
            )
        )

    def emit(self, move, needs=()):
        super().emit(move, needs)
        if move[0] == "prove" or move[0] == "learn" and move[1][0] not in OF_GHOSTS | {"exact", "third"}:
            self.note(needs, self.gives[id(needs)], False)

    def need(self, things):
        self.gives = getattr(self, "gives", None) or {id(r.needs): r.gives for r in self.s.known.values() if r}
        super().need(things)

    def invert(self, leaf, coins, definition):
        super().invert(leaf, coins, definition)
        self.note([], [leaf.claim], False)

    def pay(self, rule, needs, gives):
        """The kernel follows no debt. So where one is paid by a newer one, a plan goes the other way."""
        olds = (
            [x.debt(self.clock(x)) for x in (*gives, *needs)]
            if (rule[0] == "exact" or rule[:2] == ("third", False))
            and rule[2][:2] in (("shared", "steps"), ("shared", "merge"))
            and type(gives[0]) is not tuple
            else []
        )
        super().pay(rule, needs, gives)
        if new := olds and (self.result if rule[2][1] == "steps" else next(reversed(self.debts))):
            self.moves.append(
                (
                    "forward",
                    self.side,
                    rules.Rule((*rule[:2], (*rule[2][:2], True, *rule[2][3:])), olds, [new.debt(self.clock(new))]),
                    self.where,
                )
            )

    def step_in_field(self, x, steps, used, result):
        self.flush()
        self.result = result
        super().step_in_field(x, steps, used, result)

    def turn(self, equation, claim, settled):
        super().turn(equation, claim, settled)
        self.note([claim.debt(self.clock(claim))], [])

    def steps(self, claim, steps, used, result):
        if getattr(claim, "field", None):
            return super().steps(claim, steps, used, result)
        self.release(claim)
        self.need(used)
        self.note([claim, *used], [result])
        super().steps(claim, steps, used, result)
        self.moves.append(("gained", self.side, result))

    def merge(self, a, b, k, result):
        self.release(a, b)
        self.note([a, b], [result])
        super().merge(a, b, k, result)
        self.moves.append(("gained", self.side, result))

    def choose(self, b, equations, claims):
        for self.side in range(len(b)):
            self.note([equal(x()) for x in b if x is not b[self.side]], claims[1:])
        super().choose(b, equations, claims)
        self.chosen = True

    def hand_over(self, *args):
        super().hand_over(*args)
        self.chosen = True


class Plan:
    def __init__(self, branch, whole):
        self.b, self.whole, self.acts, self.plain = branch, whole, [], 0
        self.reads, self.held, self.open, self.slots = {}, set(branch.held_at_first()), [], []
        self.owed, self.promised = branch.goals | branch.promised, {}
        self.twins, self.hows, self.clocks = {}, {}, {}
        self.witnesses = {leaf.of for x in self.owed for leaf in leaves_in(x)} - whole.public.keys() - whole.fixed
        # They come before the check matrices.
        for T in (
            T
            for T in branch.references.values()
            if self.origin(getattr(T, "natural", T)) in self.witnesses or hasattr(T, "at_first")
        ):
            self.make(T)

    def act(self, *words):
        self.acts.append((self.plain, "act", words))
        self.plain = 0

    def origin(self, leaf):
        return self.b.origins[leaf] if self.b.origins.get(leaf) in self.witnesses else leaf

    def follow(self, move):
        kind, x = move[:2]
        if kind == "gained":  # The kernel stops following a claim once a move of any side changes it.
            if x == self.b.side and move[2] in self.held and len(self.whole.holders[move[2]]) > 1:
                steps = Work(move[2].terms).finish([(move[2], -ONE)]).steps
                self.act("know", any(leaf in self.b.own for leaf in move[2].leaves), ("prove", move[2], [chain(steps)]))
            return
        if kind == "forward":
            return x == self.b.side and self.go_forward(*move[2:])
        if kind == "note":
            if move[4] and x in (None, self.b.side):
                self.open = [move[5]]
                for claim in move[2]:
                    self.ensure(claim)
            if self.held.issuperset(move[2]):
                self.held.update(move[3])
            return
        leaf = ghost(x) if kind == "ghost" else x
        if (
            kind in ("send", "commit")
            or kind in ("define", "ghost")
            and (leaf in self.reads or leaf in self.b.hows or self.origin(leaf) in self.witnesses)
        ):
            self.open = [f"the move {kind} {leaf}"]
            self.make(leaf)
            return ("next", True, 0)
        if kind == "claim" and move[3][0] == "round" and (own := self.b.rounds_sent.get(id(move[3][1]))):
            for claim in own[1:]:
                self.ensure(claim)
            return ("next", False, own[0])

    def go_forward(self, rule, where):
        self.open, [(*_, (_, now, claim))] = [where], rule.gives
        needs, why = self.b.way_forward(rule)
        for x in needs:
            self.ensure(x)
        self.act("know", False, why)
        self.clocks[claim] = now
        self.held.add(claim)

    def over(self, claim):
        return claim.over(self.clocks.get(claim))

    def at_clock(self, claim, now):
        """A claim of another field is held with the time up to which its coins count as drawn."""
        if claim not in self.held and now < claim.over()[1]:
            self.clocks[claim] = now
        self.ensure(claim)
        if (held := self.over(claim)[1]) != now:
            self.infer_in(claim.field, "assume", claim.over(now), [], held)

    def infer_in(self, field, *words):
        with in_field(field):
            self.act("know", False, ("infer", of_field("shared", *words)))

    def passed(self, move, act):
        if act:
            return self.act(*act)
        self.plain += 1
        if move[0] in ("define", "query"):
            self.held.add(claim := equal(move[1](*move[2]), *move[3]) if move[0] == "define" else move[1].claim)
            self.reads[move[1]] = list(claim.leaves)[1:]
        elif move[0] == "draw":
            self.held.update(rules.within(leaf, 0, 1) for leaf, _, how in move[3] if how[0] in ("bits", "lanes"))
            self.held.update(x for leaf, *_ in move[3] for x in getattr(leaf, "debts", ()))
            self.held.update(rules.within(leaf, 0, 2**64 - 1) for leaf, _, how in move[3] if how[0] == "expo")
        elif move[0] == "ghost":
            self.reads[ghost(move[1])] = ghost(move[1]).reads

    def make(self, leaf):
        if (leaf := leaf.of) in self.reads or leaf in self.whole.fixed:
            return
        if leaf in self.whole.public:
            return self.whole.early(leaf)
        if leaf in self.b.hows:
            how = self.b.hows[leaf]()
        elif self.origin(leaf) in self.witnesses:
            how = How(("witness", self.origin(leaf)))
        elif leaf.move and leaf.move[0] == "ghost":
            how = How(("ghost", *leaf.move[1][2:]), leaf.reads)
        else:
            how = body(leaf.claim) if leaf.claim else self.b.stacked_message(leaf)
        assert leaf not in self.open, f"a circle: {self.open}"
        self.open.append(leaf)
        for x in how.reads:
            self.make(x)
        self.open.pop()
        self.hows[leaf] = how
        self.act("own", leaf, how.words)
        self.reads[leaf] = how.words[1].after if how.words[0] in RANDOM else how.reads
        self.slots += [(leaf, how.words[1])] * (how.words[0] in RANDOM)
        self.held.update(how.claims)

    def ensure(self, x):
        if x in self.held:
            return
        assert x not in self.open, f"a circle: {self.open}"
        self.open.append(x)
        for leaf in (leaves := leaves_in(x)):
            self.make(leaf)
        if x not in self.held:
            self.show(x, leaves)
        self.open.pop()

    def show(self, x, leaves):
        b, old, mine = self.b, {leaf: self.origin(leaf) for leaf in leaves}, any(leaf in self.b.own for leaf in leaves)
        self.held.add(x)
        owed = x if [*old] == [*old.values()] else rules.renamed(x, old)
        if (
            owed in self.owed
            and b.hows.keys().isdisjoint(leaves)
            and not (x in GIVEN and all(leaf.shown for leaf in leaves))
        ):
            if self.public_longs(x):
                return self.exact_rule(x, {})
            self.promised |= {} if owed in b.goals else {owed: None}
            twins = {leaf: self.twin(leaf) for leaf in leaves if leaf in self.whole.public}
            self.act(
                "know",
                mine,
                ("rule", props([owed]), [(i, twins.get(j, j)) for j, i in old.items() if i is not j or j in twins]),
            )
            return twins and self.act(
                "know",
                mine,
                ("swap", rules.renamed(x, twins), [(twin, leaf, leaf.move[2]) for leaf, twin in twins.items()]),
            )
        if x in b.twins and len(set(old.values())) == 1:
            return self.act("know", False, ("twin", *leaves, b.twins[x]))
        if x in b.given_acts:
            for y in b.given_acts[x][0]:
                self.ensure(y)
            return self.act(*b.given_acts[x][1])
        if type(x) is tuple and x[0] in ("late", "third") and not x[2][0] and x not in b.truths:
            return self.at_clock(x[2][2], x[2][1])
        self.held.remove(x)
        reason = b.known.get(x) or GIVEN.get(x) or b.reasons.get((b.side, x)) or b.reasons.get(x)
        if x in GIVEN and GIVEN[x].rule[2][0] == "longIs" and GIVEN[x].rule[2][1].id in self.witnesses:
            with in_field(x.field):
                reason = x.field is not EXACT and Reason([exactly(x)], [x], down(exactly(x)).words, None, "")
        if (
            x in b.truths
            or not reason
            or reason.rule
            and (reason.rule[2] if reason.rule[0] in ("exact", "third") else reason.rule)[0]
            in rules.LUCKY | OF_GHOSTS | LUCKY_IN_G
        ):
            assert x in b.truths or x in b.reverse, f"no reason: {self.open}"
            try:
                reason = (b.truths.get(x) or b.reverse[x])()
            except ValueError as error:
                error.add_note(f"in {self.open}")
                raise
        for y in reason.needs:
            self.ensure(y.debt() if reason.rule and getattr(y, "field", None) else y)
        for leaf in leaves_in(tuple(reason.gives)):
            self.make(leaf)
        if reason.rule or not x.field:
            self.act("know", mine, ("infer", reason.rule) if reason.rule else ("prove", x, [chain(reason.steps)]))
        else:
            beside = list(map(self.over, reason.needs))
            self.clocks[x] = max(now for _, now, _ in (self.over(x), *beside))
            self.infer_in(x.field, "steps", False, self.over(x), beside, [chain(reason.steps)])
        self.held.update(reason.gives)

    def twin(self, leaf):
        """Of a public definition that the rules read: the witness's, which is the same."""
        if leaf not in self.twins:
            twin = self.twins[leaf] = Leaf(leaf.name, leaf.shape)
            self.act("own", twin, ("witness", leaf))
            below = {x: self.twin(x) for x in leaf.reads if x in self.whole.public}
            self.act("know", False, ("rule", props([leaf.claim]), [(leaf, twin), *below.items()]))
            own = rules.renamed(leaf.claim, {leaf: twin})
            if below:
                self.act(
                    "know", False, ("swap", rules.renamed(own, below), [(y, x, x.move[2]) for x, y in below.items()])
                )
            steps = (
                Work((same := rules.same(leaf, twin, leaf.move[2])).terms).finish([(leaf.claim, -ONE), (own,)]).steps
            )
            self.act("know", False, ("prove", same, [chain(steps)]))
        return self.twins[leaf]

    def public_longs(self, x):
        return [leaf for leaf in leaves_in(x) if isinstance(leaf, Long) and leaf.of in self.whole.public]

    def exact_rule(self, owed, names):
        """The plan comes to hold it on the public leaves, save those that are renamed."""
        twins = {x: self.long_twin(x) for x in self.public_longs(owed) if x not in names}
        self.act("know", False, ("rule", props([owed]), [(x.of, y.of) for x, y in (twins | names).items()]))
        with in_field(EXACT):
            claim = rules.renamed(owed, names)
            work = Work(claim.terms, [y.same for y in twins.values()]).finish([(rules.renamed(claim, twins), -ONE)])
        self.infer_in(EXACT, "steps", False, claim.over(), [x.over() for x in work.used], [chain(work.steps)])
        self.held.add(claim)
        return claim

    def long_twin(self, x):
        if x not in self.twins:
            twin = self.twins[x] = Long(Leaf(x.name, x.of.shape), x.g)
            self.act("own", twin.of, ("witness", x.of))
            self.reads[twin.of], own = [], self.exact_rule(x.said, {x: twin})
            with in_field(EXACT):
                [twin.same] = self.b.holds(equal(x.said.terms[0], own.terms[0]), adding=[(x.said, -ONE), (own,)])
            self.ensure(twin.same)
        return self.twins[x]

    def number_slots(self, first):
        streams = {
            x for leaf, _ in self.slots if self.b.tape[leaf] for x in self.b.tape[leaf].leaves if hasattr(x, "label")
        }
        assert len({x.label for x in streams}) == len(streams), "two streams share a label"
        level, random = {}, dict(self.slots)
        for start in random:
            todo = [start]
            while todo:
                x = todo[-1]
                reads = [y for y in self.reads.get(x, ()) if y is not x]
                if x not in level:
                    level[x] = None
                    todo += [y for y in reads if y not in level]
                elif level[todo.pop()] is None:
                    assert None not in map(
                        level.get, reads
                    ), f"{x} is covered by what reads it: {[y for y in level if level[y] is None]}"
                    level[x] = max(map(level.get, reads), default=0) + (x in random)
        for leaf in sorted(random, key=lambda x: (x not in self.b.sealed, level[x])):
            random[leaf].first, first = first, first + random[leaf].count
        return first


class Plans:
    """Its .moves are the schedule's, with some public leaves defined earlier."""

    def __init__(self, schedule, ordering, given):
        sys.setrecursionlimit(10**6)
        schedule.planned = self
        wait(Guess)
        ordering.note(ordering.claims, [])
        notes, self.moves, self.fixed, self.s = list(ordering.with_forgetting()), [], set(given), schedule
        self.public, self.holders = {}, defaultdict(set)
        for move in notes:
            for claim in move[2:] if move[0] == "gained" else move[2][0] if move[0] == "assert" else ():
                self.holders[claim].add(move[1] if claim != EQUATION else 0)
        for move in filter(computed, notes):
            if all(x in self.public or (x.shown or x.veiled) and not x.move for x in computed(move).reads):
                self.public[computed(move)] = move
        self.plans = [Plan(branch, self) for branch in schedule.branches]
        for move in told("schedule, step 3 of 5: plans", notes):
            if computed(move) not in self.fixed:
                self.run(move)

    def run(self, move):
        acts = [plan.follow(move) for plan in self.plans]
        if move[0] not in ("note", "gained", "forward"):
            self.moves.append(move)
            self.fixed.update(
                [x for x, *_ in move[3]]
                if move[0] == "draw"
                else (
                    [ghost(move[1])]
                    if move[0] == "ghost"
                    else move[1:2] if move[0] in ("send", "commit", "query", "define") else ()
                )
            )
            for plan, act in zip(self.plans, acts):
                plan.passed(move, act)

    def early(self, leaf):
        for other in leaf.reads:
            if other not in self.fixed:
                self.early(other)
        self.run(self.public[leaf])

    def view(self):
        """What is uniform, the answers, and how the rest follows."""
        b = self.s.branches[0]
        items, answers = [("rows", f, *block) for f, blocks in b.blocks.items() for block in blocks], {
            ans for ans, *_ in b.answers
        }
        sent = [move[1] for move in self.moves if move[0] == "send"]
        for leaf in (x for x in sent if x not in b.solved and x not in answers and not hasattr(x, "open")):
            items += (
                [("told", leaf, *leaf.told)]
                if hasattr(leaf, "told")
                else (
                    [("value", leaf)]
                    if len(leaf.shape) > 1 + leaf.narrow
                    else [
                        (
                            ("residue", leaf, n, leaf.prime, MASK_BITS)
                            if hasattr(leaf, "prime")
                            else ("pair" if hasattr(leaf, "in_G") else "entry", leaf, n)
                        )
                        for n in range(leaf.shape[0])
                    ]
                )
            )
        checks = sorted(b.solved.values(), key=lambda check: -len(check[2]))  # those of columns and answers first
        more = [
            (0, f, z.shape[0] - 2 + ans.narrow) for ans, f, z in b.answers if z.shape[0] > 2 and b.blocks[f][0][0] != 1
        ]  # A folded tree's are counted apart.
        return (
            items,
            b.answers + more + b.skips,
            [
                "sweep",
                *self.made_openly([x for x in sent if hasattr(x, "open")]),
                *(x for check in checks for x in ["sweep"] * (len(check[2]) == 1) + [("check", *check)]),
                "sweep",
            ],
            *b.mask_check(),
        )

    def made_openly(self, messages):
        """Bare messages, each behind the unshown leaves that it reads."""
        plan, seen = self.plans[0], set()

        def made(leaf, first=False):
            if leaf in seen or leaf.shown and not first or not (leaf in plan.hows or leaf.move):
                return
            seen.add(leaf)
            how = plan.hows.get(leaf) or body(equal(leaf(*leaf.move[2]), *leaf.move[3]))
            for x in how.reads:
                yield from made(x)
            yield "made", leaf, how.words

        for leaf in messages:
            yield from made(leaf, True)
        yield from ["sweep"] * bool(messages)

    def write(self, path, schedule, files):
        """If late masks are hoped to be fair, PATH.real.plans has the real prover's plans for the same schedule."""
        for plan in self.plans:
            plan.act("drop", props([]))
        files.callback(self.write_as(files.enter_context(open(f"{path}.plans", "w")), schedule, True))
        if any(hope[0] == "fair" for plan in self.plans for hope in plan.b.hopes):
            files.callback(self.write_as(files.enter_context(open(f"{path}.real.plans", "w")), schedule, False))

    def write_as(self, file, schedule, fair):
        """Returns a function that waits for the end."""
        writer, ids, wait = Writer(file, ()), schedule.ids, lambda: None
        writer.words_seen = schedule.words_seen
        writer.ids, writer.skipped = dict(ids), max(n for n in ids.values() if n < 2**24) + 1 - len(ids)
        first, sizes = self.s.branches[0], [leaf.shape for plan in self.plans for leaf, _ in plan.slots]
        writer.line(
            (
                max(plan.number_slots(2) for plan in self.plans),
                max(map(rules.prod, [*sizes, (first.tails, first.rows)])),
                [props(plan.promised) for plan in self.plans],
            )
        )
        writer.line(self.view())
        ids = dict(writer.ids)  # The view names spare leaves.
        writer.line(first.pin())
        writer.line(len(self.plans))
        for plan in self.plans:
            wait()
            plan.number_slots(2)  # The closing's are shared.
            writer.ids = ids | {leaf: 2**40 + n for n, leaf in enumerate(plan.b.sealed)}
            writer.numbers = {kind: Gap(numbers) for kind, numbers in writer.numbers.items()}
            writer.line((List(plan.b.mask.free), plan.b.mask_body, plan.b.hopes * fair, len(plan.acts)))
            acts = plan.acts if fair else [(*act[:2], without_hope(*act[2])) for act in plan.acts]
            wait = write_lines(writer, acts, "schedule, step 5 of 5: writing plans")
        return wait


def without_hope(kind, *words):
    if kind == "own" and words[1][0] == "fairStack":
        return kind, words[0], words[0].real
    if kind == "know" and words[1][:2] == ("back", "fair"):
        return kind, False, ("back", "made", words[1][2])
    return ("drop", props([])) if kind == "hope" else (kind, *words)
