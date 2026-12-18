# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Turns a schedule's entries into the kernel's moves. A claim is asserted, and a leaf defined, just before its first use. See README.md."""

import sys
from heapq import heapify, heappop, heappush
from collections import Counter, defaultdict

from plan.moves.algebra import chain
from plan.moves.schedule import EQUATION, is_defined
from plan.moves.syntax import (
    GIVEN,
    ONE,
    Chart,
    Claim,
    Law,
    Leaf,
    List,
    Packed,
    Ring,
    Table,
    Term,
    in_field,
    of_field,
    props,
)
from plan.progress import told


class Debts(dict):
    """The newest comes first."""

    def insert(self, _, x):
        self[x] = None

    def __radd__(self, claims):
        return claims + list(reversed(self))


class Claims(list):
    """It counts what it holds, so that a search is short."""

    def __init__(self):
        self.counts, self.hashes = Counter(), []

    def __contains__(self, x):
        return x in self.counts

    def index(self, x):
        return i if self[i := self.hashes.index(hash(x))] == x else super().index(x)

    def count_out(self, *gone):
        for x in gone:
            if (n := self.counts.pop(x)) > 1:
                self.counts[x] = n - 1

    def insert(self, i, x):
        self.counts[x] += 1
        self.hashes.insert(i, hash(x))
        super().insert(i, x)

    def pop(self, i):
        del self.hashes[i]
        self.count_out(x := super().pop(i))
        return x

    __delitem__ = pop

    def __setitem__(self, i, new):
        self.count_out(*self[i] if (many := isinstance(i, slice)) else [self[i]])
        self.counts.update(new if many else [new])
        self.hashes[i] = map(hash, new) if many else hash(new)
        super().__setitem__(i, new)


class Ordering:
    def __init__(self, schedule, branches, given):
        self.s, self.moves, self.where = schedule, [], ""
        self.sides = [(Claims(), Debts(), dict.fromkeys([*x.goals, *x.further_goals]), set()) for x in branches]
        self.fixed, self.learned, self.last_use = set(given), set(), {}
        self.false, self.origins, self.owners = list(schedule.index.choices), {}, {}
        self.makers, lasting = list(range(len(self.false))), set()  # the side of each false claim, or None
        for (side, _), kind, claim, steps, _, result in (
            x for round in schedule.rounds[::-1] for x in round.entries[::-1] if x[1] in ("steps", "live")
        ):
            if side is None or side == 0 and kind == "live" and result in lasting:
                lasting.update([claim] * (kind == "live") + scales(steps))
                self.owners[id(steps)] = None
        self.clocks, self.batch = (
            {},
            None,
        )  # of the open claims in other fields; steps on one of them that aren't written yet
        self.due = defaultdict(dict)  # these claims, by the rounds of their later coins
        self.users, self.givers, self.live_uses = defaultdict(list), defaultdict(list), Counter()
        self.idle = defaultdict(set)  # by side, the reasons on which nothing open leans
        self.firm, self.needed, self.swept = (
            dict.fromkeys(() if schedule.tie else getattr(schedule, "tidied", ()), True),
            {},
            None,
        )
        self.ranks = self.firm and {x: n for n, x in enumerate(schedule.reasons)}
        sys.setrecursionlimit(10**6)  # Each tick's reasons lean on the next one's.
        for reason in dict.fromkeys(schedule.reasons.values()):
            for x in reason.needs:
                self.users[x].append(reason)
            for x in reason.gives:
                self.givers[x].append(reason)
        for _, kind, claim, steps, *_ in (
            entry for round in schedule.rounds for entry in round.entries if entry[1] in ("steps", "live")
        ):
            self.live_uses.update([claim] * (kind == "live") + scales(steps))

        self.now = 0
        self.turn_to(0)
        for leaf in (x for n, x in schedule.index.named.items() if n in (1, 2, 3)):  # The index comes before all else.
            self.define(leaf)
        for self.now, round in enumerate(told("schedule, step 2 of 5: order", schedule.rounds)):
            for (side, self.where), kind, *arguments in round.entries:
                for side in range(len(self.sides) if kind in ("steps", "merge") else 1) if side is None else [side]:
                    self.turn_to(side)
                    getattr(self, kind)(*arguments)
            if round.work is not None:
                self.sweep()
                drawn = self.before_draw(round)
                self.fixed.update(leaf for leaf, *_ in round.made)
                self.define_all(
                    [fact for fact in round.watch if fact[:2] not in (("luck", "ready"), ("luck", "foldOutside"))]
                )  # These name the later answers.
                self.moves.append(move := ("draw", round.work, round.counts, round.made, round.watch))
                self.owners[id(move)] = round.owners
                for x in drawn:
                    self.set_clock(x, self.now + 1, "settled", x.over(self.now))
        self.now, self.where = schedule.now, "the end"
        self.settle()

    def turn_to(self, side):
        self.side, (self.claims, self.debts, self.goals, self.kept) = side, self.sides[side]

    def settle(self, later=lambda x: False):
        for x in self.goals:
            self.keep(x)
            self.sweep(age=-1)
        while reason := next(
            (
                self.s.reasons.get((self.side, x)) or self.s.reasons[x]
                for pile in (self.claims, reversed(self.debts))
                for x in pile
                if x in self.s.reasons and not (later(x) or x in self.needed)
            ),
            None,
        ):
            self.discharge(reason, set())
        self.sweep(0, -1)

    def is_firm(self, x):
        """Whether it rests on the format of words alone."""
        if x not in self.firm:
            self.firm[x], reason = False, self.s.reasons.get(x)
            for y in reason.needs if reason else ():  # A loop, since deep calls through all() have a fixed limit.
                if not (self.s.is_known(y) or self.is_firm(y)):
                    return False
            self.firm[x] = bool(reason) and not all(map(self.s.is_known, reason.needs))
        return self.firm[x]

    def sweep(self, most=200, age=60):
        """Firm claims (is_firm) wait for no coin. Those that nothing has needed for a while are shown at once, and again if they come back."""
        if len(self.needed) > most:
            old = [(-self.ranks[x], x) for x, when in self.needed.items() if when < self.now - age]
            self.swept = old
            heapify(old)
            while old:
                x = heappop(old)[1]
                del self.needed[x]
                self.give(self.s.reasons[x])
            self.swept = None

    def left(self):
        """What is still open and is no check, with the place where it was first needed."""

        def checked(x):
            return isinstance(x, Claim) and not x.field and all(leaf.shown or leaf in self.s.own for leaf in x.leaves)

        return [f"from {self.origins.get(x)}: {x}" for x in self.claims + self.debts if not checked(x)]

    def with_forgetting(self):
        ends = defaultdict(list)
        for x, i in self.last_use.items():
            ends[i].append(x)
        done = []
        for i, move in enumerate(self.moves):
            if done and (move[0] == "draw" or len(done) > 50):
                yield "forget", props(done)
                done = []
            yield move
            done += ends.get(i, ())

    # What a move needs

    def define(self, leaf):
        if leaf not in self.fixed:
            assert leaf.move, f"{self.where} needs {leaf} too early"
            coins = [
                f.head[1]
                for t in (leaf.claim.terms if leaf.claim else ())
                for f in t.fs
                if f.kind in ("vec", "pow", "bit")
            ]
            assert all(k[0] < self.now for k in coins), f"{self.where} needs {leaf} before its coins"
            for other in leaf.reads:
                self.define(other)
            self.fix(leaf, leaf.move)
            if leaf.claim:
                self.last_use[leaf.claim] = len(self.moves) - 1
                for side in *range(len(self.sides)), self.side:
                    self.turn_to(side)
                    self.keep(leaf.claim)

    def define_all(self, x):
        if isinstance(x, (Leaf, Term, Claim, Packed)):
            for leaf in getattr(x, "leaves", [x]):
                self.define(leaf.of)
        elif (
            isinstance(x, (tuple, list))
            and not isinstance(x, (Table, Law, Chart))
            and x[:1] not in (("rw",), ("collect",))
        ):
            for item in x:
                self.define_all(item)

    def emit(self, move, needs=()):
        if move[0] not in ("pay", "learn"):  # A rule also names a table's inner leaves, which never exist.
            self.define_all(move)
        self.last_use.update((x, len(self.moves)) for x in needs if self.s.is_known(x))
        self.moves.append(move)

    def pile(self, x):
        return self.debts if isinstance(x, tuple) or getattr(x, "field", None) else self.claims

    def open(self, x, now=None):
        if x not in self.pile(x):
            if getattr(x, "field", None):
                self.clocks[x] = (
                    now if now is not None else max((k[0] + 1 for k in x.coins if k[0] < self.now), default=0)
                )
                for due in (self.due[k[0]] for k in x.coins if k[0] >= self.now):
                    due[x] = due.pop(x, None)
            self.emit(
                (
                    "assert",
                    self.side,
                    props([x.debt(self.clocks[x]) if x in self.clocks else x]),
                    x in self.goals and x not in self.kept,
                )
            )
            self.pile(x).insert(0, x)
            self.kept.add(x)
            self.origins[x] = self.where
            self.wake(x)

    def wake(self, x):
        for reason in self.givers.get(x, ()):
            if reason in self.idle[self.side]:
                self.idle[self.side].remove(reason)
                for premise in reason.needs:
                    self.wake(premise)

    def keep(self, x):
        if x in self.goals and x not in self.kept:
            self.need([x])
            if self.s.is_known(x):
                self.open(x)
                self.pay(("nothing",), [x], [x])

    def need(self, things):
        for x in things:
            if is_defined(x):
                self.define_all(x)
            elif not self.s.is_known(x):
                self.open(x)
                if self.firm and self.is_firm(x):
                    if self.swept is not None and x not in self.needed:
                        heappush(self.swept, (-self.ranks[x], x))
                    self.needed[x] = self.needed.get(x, 0) if self.swept is not None else self.now
            elif (reason := self.s.known.get(x) or GIVEN.get(x)) and reason not in self.learned:
                self.need(reason.needs)
                self.define_all(reason.gives)
                if not reason.rule and x.field:
                    self.prove_in_field(x, reason)
                else:
                    self.emit(
                        ("learn", reason.rule) if reason.rule else ("prove", x, [chain(reason.steps)]), reason.needs
                    )
                self.last_use.update(dict.fromkeys(reason.gives if x in GIVEN else (), len(self.moves)))
                self.learned.add(reason)

    def pay(self, rule, needs, gives):
        self.flush()
        for x in gives:
            self.clocks.pop(x, None)
        self.emit(("pay", self.side, rule), needs)
        for x in gives:
            self.debts.pop(x, None)
            while x in self.claims:
                del self.claims[self.claims.index(x)]

    def discharge(self, reason, seen):
        """Whatever leans on what the reason gives goes first."""
        if reason in seen:
            return
        seen.add(reason)
        for x in reason.gives:
            for user in self.users.get(x, ()):
                self.discharge(user, seen)
        self.give(reason)

    def give(self, reason):
        where, self.where = self.where, f"{reason.where} (ahead of {self.where})"
        for x in reason.gives:
            self.keep(x)
        if any(x in self.pile(x) for x in reason.gives):
            self.need(reason.needs)
            if reason.steps and reason.gives[0].field:
                self.step_in_field(*reason.gives, [chain(reason.steps)], reason.needs, None)
            else:
                if reason.steps:
                    self.emit(("claim", self.side, self.claims.index(*reason.gives), chain(reason.steps)))
                for x in filter(self.clocks.__contains__, [*reason.needs, *reason.gives]):
                    self.set_clock(x, x.over()[1])
                self.pay(reason.rule or ("nothing",), reason.needs, reason.gives)
        self.where = where

    def release(self, *claims):
        """The claims are about to change."""
        for claim in claims:
            for user in self.users.get(claim, ()):
                self.discharge(user, self.idle[self.side])
        for claim in claims:
            self.open(claim)

    def drop_false(self, claims):
        self.live_uses.subtract(claims)
        for claim in [claim for claim in self.false if not self.live_uses[claim]]:
            self.moves.append(("live", i := self.false.index(claim), "none", False))
            del self.false[i], self.makers[i]

    # Claims in other fields are debts, each with the time up to which its coins count as drawn.

    def clock(self, x):
        return self.clocks[x] if x in self.clocks else x.over()[1]

    def set_clock(self, x, now, *rule):
        if now != (old := self.clocks[x]):
            self.flush()
            with in_field(x.field):
                self.moves += ("assert", self.side, props([x.debt(now)]), False), (
                    "pay",
                    self.side,
                    of_field(*rule or ("shared", "assume", x.over(old), [], now)),
                )
            self.clocks[x] = now

    def steps_rule(self, x, now, steps, used):
        with in_field(x.field):
            return of_field("shared", "steps", False, x.over(now), [y.over(self.clock(y)) for y in used], steps)

    def prove_in_field(self, x, reason):
        self.emit(
            (
                "learn",
                self.steps_rule(
                    x, now := max(map(self.clock, [x, *reason.needs])), [chain(reason.steps)], reason.needs
                ),
            ),
            reason.needs,
        )
        if now > self.clock(x):
            with in_field(x.field):
                self.moves += ("learn", of_field("shared", "assume", x.over(), [], now)), (
                    "forget",
                    props([x.debt(now)]),
                )

    def step_in_field(self, x, steps, used, result):
        self.set_clock(x, now := max(map(self.clock, [x, *used])))
        if result:
            self.open(result, now)
            self.set_clock(result, now)
        self.pay(self.steps_rule(x, now, steps, used), used, [x])

    def flush(self):
        batch, self.batch = self.batch, None
        if batch and batch[0] != batch[3]:
            self.step_in_field(*batch)

    def late_steps(self, equation, steps, used, result):
        """result(steps) is the equation's next state."""
        self.need(used)
        if not self.batch or len(self.batch[2]) > 64 or "round" in (steps[0][0], self.batch[1][0][0]):
            self.flush()
            self.batch = equation.claim, [], {}, None
        first, earlier, beside, _ = self.batch
        equation.claim = result(steps)
        self.batch = first, earlier + steps, beside | dict.fromkeys(used), equation.claim

    def late_end(self, equation):
        self.flush()
        self.wake(equation.claim)

    def turn(self, equation, claim, settled):
        """The equation's state follows from this claim, by the reasons for these things in their order."""
        self.late_end(equation)
        self.pay_for(equation.claim, *settled)
        self.open(claim)
        equation.claim = claim

    def pay_for(self, *things):
        self.flush()
        for x in things:
            if x in self.pile(x):
                self.discharge(self.s.reasons[x], self.idle[self.side])

    def late_merge(self, equation, a, b, k, merged):
        self.flush()
        a, b = a or equation.claim, b or equation.claim
        self.release(a, b)
        for x in a, b:
            self.set_clock(x, now := max(self.clocks[a], self.clocks[b]))
        with in_field(a.field):
            self.open(both := Claim(a.terms + b.terms, a.pending), now)
            self.pay(of_field("shared", "merge", False, a.over(now), b, k), [], [a, b])
        equation.claim = both
        merged()

    def before_draw(self, round):
        self.flush()
        drawn = [x for x in self.due.pop(self.now, ()) if x in self.clocks]
        for x in drawn:
            self.set_clock(x, self.now)
            round.watch.append(
                ("luck", "third", x.field.log, self.now, x)
                if isinstance(x.field, Ring)
                else ("luck", "late", x.field, self.now, x)
            )
            round.owners.append(self.side)
        return drawn

    # Entries

    def start(self, claim):
        self.steps(claim, [], [], EQUATION)

    def fix(self, leaf, move):
        self.fixed.add(leaf)
        self.moves.append(move)

    def invert(self, leaf, coins, definition):
        self.emit(("invert", leaf, coins, list(coins.claim.terms[1].fs)), [coins.claim, leaf.claim])
        self.last_use[definition] = len(self.moves) - 1
        self.refuted(Claim([leaf()]), None)

    def refuted(self, claim, side):
        self.false.insert(0, claim)
        self.makers.insert(0, side)

    def steps(self, claim, steps, used, result):
        if getattr(claim, "field", None):
            self.flush()
        self.release(claim)
        self.need(used)
        if claim in self.clocks:
            return claim == result or self.step_in_field(claim, steps, used, result)
        for step in steps:
            self.emit(("claim", self.side, i := self.claims.index(claim), step), used)
            self.claims.insert(0, self.claims.pop(i))
        self.claims[self.claims.index(claim)], self.origins[result] = result, self.where
        self.wake(result)
        self.drop_false(scales(steps))

    def merge(self, a, b, k, result):
        self.release(a, b)
        del self.claims[i := self.claims.index(a)], self.claims[j := self.claims.index(b)]
        self.moves.append(("merge", self.side, i, j, k))
        self.claims.insert(0, result)
        self.origins[result] = self.where
        self.wake(result)

    def hand_over(self, b=(), one=None, scaled={}):
        """All sides are left with the same, and one goes on. Or they become one, and 'scaled' has a side's own claims times its b."""
        for side in range(len(self.sides)):
            self.turn_to(side)
            self.settle(lambda x: (None, x) in self.s.reasons)
        claims, debts = [x for x in self.sides[0][0] if x not in scaled], [x for side in self.sides for x in side[1]]
        for side in range(len(self.sides)):
            self.turn_to(side)
            assert not (
                odd := set(claims) ^ set(self.claims) - scaled.keys()
            ), f"the sides differ in {[(self.origins.get(x), x) for x in odd]}"
            self.need(debts)
            for x in claims[::-1] * (claims != self.claims and not b):
                self.steps(x, [("rw", 0, ("order", List(x.terms[0].bound), List(x.terms[0].fs)))], [], x)
        self.emit(("choose", list(b), claims * bool(b)))
        self.sides[0][0][:] = (
            [one] * bool(b) + claims + [scaled[x] for side in self.sides for x in side[0] if x in scaled]
        )
        self.sides[1:] = []
        self.idle.clear()
        self.turn_to(0)

    def live(self, claim, steps, used, result):
        if claim not in self.false:
            assert claim == Claim([ONE]), f"at {self.where} this isn't known to be false: {claim}"
            self.moves.append(("born", 1))
            self.refuted(claim, None)
        self.need(used)
        side = self.owners.get(id(steps), self.side)
        first = min(range(len(self.false)), key=lambda i: (self.false[i] != claim, self.makers[i] not in (side, None)))
        for i, step in enumerate(steps):
            self.emit(move := ("live", 0 if i else first, ("some", step), not i), used)
            self.owners[id(move)] = [side]
        self.refuted(result, side)
        self.drop_false([claim, *scales(steps)])


def scales(steps):
    return [Claim([step[1]]) for step in steps if step[0] == "scale"]
