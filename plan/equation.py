# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The verifier's one equation, its coins and its one move (spec/PROTOCOL.md, sections 3 and 15).

The equation is: the sum of all open terms = phi. A rule joins as terms that add up to 0.
Whoever holds a term hands it on exactly once.
"""

import json
import math
import os
import sys
from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from itertools import cycle

from plan.program import PRIME, Array, log2, sizes_of
from plan.rooms import fixed


@dataclass(frozen=True)
class Settings:
    work: int = 10  # bits of work before most coins,
    lanes_work: int = 18  # before lambda and the rounds of "lanes",
    draw_work: int = 18  # and before matrices, primes and queries are drawn
    query_work: int = 0  # If set, a batch's queries have this work instead, and each further bit takes one off position_bits.
    folds: int = 1  # folded rows of an opening (spec/SECURITY.md, 4.1); one-time proofs and kept rows have 2
    closing_masks: int = 2048  # more in the last root C, or a link's first, for what closes ahead of the tape
    halved: bool = False  # whether the advice has 128 rows
    narrow: int = 1  # The end of a long place gets up to so many narrower slices.
    root_points: int = 3  # A binary root has at least so many outside points, and at most 8.
    fold_work: int = 19  # before the row weights, if there is one fold
    fold_bits: int = 119  # which errs with chance about 2^-119
    position_bits: int = 115  # a commitment's positions miss with chance at most 2^-115
    weight_tails: int = 2**20
    widest_rider: int = 384  # rows, at least 60; best near those of the narrowest tick's own tables
    widest_sums: int = 256  # rows of the table of check sums
    group: int = 64  # the largest group of a draw (draws.py)
    densest: int = 64  # A draw takes a place from so many at most, also where the tick's matrix needs fewer places.
    copy_along: int = 0  # if set, the largest A of a large prescribed table's copy
    sides: int = 1  # with 2, the halves of the cards share their check sums
    matrices: int = 100  # check matrices that wait for later ticks of their sizes
    reuse: bool = False  # whether a tick takes one of these if it is somewhat too large
    pool: int = 4096  # masks committed at a time
    late_masks: int = 8192  # for a tick's sum-checks modulo its drawn prime
    byte_price: int = 1000  # picoseconds that a card may spend to save a byte of proof
    code_bits: int = 26  # of the longest code, but for the weights'
    rarer: int = 0  # more bits of work and positions, for a batch whose errors add to another's
    advice: bool = True  # whether spelled residues are committed, and tested at a point (advice.py)
    large: int = (
        2**12
    )  # terms with the layout or a constant of so many entries wait (large.py); a toy's need a sixteenth
    block: int = (
        512  # places are numbered in blocks of so many (places.py), a toy's in sixteenths, and sheets are aligned
    )
    chunks_apart: bool = False  # whether terms that wait on a draw keep a chunk's axes apart
    read_at_join: bool = False  # whether a line reads the coins of a paged copy's rule when it joins: a dead piece has no other until the closing
    index_list: tuple = field(
        default=(), hash=False
    )  # if set, the (slots, g, width, sides) of all check matrices, to pick from
    index_lines: tuple = field(
        default=(), hash=False
    )  # check matrices to take first, as a rehearsal finds them (indexed.py)
    second_stack: str = "safeguard"  # Its commitments' names begin so. It has a running fold
    second_running: int = 2**23  # of this length,
    second_rate_bits: int = 4  # and its own rate.
    index_running: int = 2**27  # The same for the public stack "index",
    index_rate_bits: int = 4  # which has no tails.
    common: dict = field(
        default_factory=dict, hash=False
    )  # the room's number, among programs on the same secret stacks
    slopes: int = 2**63  # an entrywise product with so many entries on a card uses slopes.py
    run: int = (
        4096  # a fingerprint's polynomial on a is a product: one factor within runs of so many places, one by the run
    )
    binary_block: int = 2**21  # of a binary root's positions, so many for each card are encoded at a time
    few_roots: bool = False  # whether the ends' tables go under a root A, and the last commitments are folded further
    largest_code: int = 2**40  # elements on a card; of a larger code word the prover holds only the tree
    weight_shape: int = 2**20  # the weights lie in long rows, with so many columns for each row on a card
    weight_rate_bits: int = 2  # the weights' codes are at least 2^this times as long as their rows
    weight_running: int = 2**28  # long rows of this length go into one running fold
    weight_cosets: int = 1  # a copy's code is so many times as long, and so is the setup
    limbs: int = (
        1  # 4 if the running fold takes bf16 buffers (spec/PROTOCOL.md, section 8); its length counts the limbs
    )
    across: bool = (
        True  # whether each row has a run from every card, so that the cards fold for themselves; the second stack's always do
    )
    together: bool = True  # whether products over a table's lanes wait for one another, which can lengthen a tick
    thrifty: bool = False  # whether a second set of prices holds, and a copy reads stored forms from its planes
    running_width: int = 512  # of the running fold's places; a power of two that divides all long rows
    pages: (
        tuple
    ) = ()  # with rooms: (A, the pages of a tick for prescribed tables with that A, those for hashed ones), ...
    tenants: bool = False  # whether tables share places (tenants.py)
    rooms: bool = False  # whether axes may have rooms (spec/HIDING.md, section 6)
    words: int = (
        0  # the room for a model's words, which are then committed with its weights; whole units of a tape on each card
    )
    tiled: bool = False  # whether the weights lie in tiles (tiles.py),
    tiles: tuple = field(default=((10, None), (7, None)), hash=False)  # of so many bits of places, in so many rows
    tape: str = ""  # its sizes, if a batch hands its arithmetic over (tape.py)
    period: int = (
        2048  # ticks test their planes by a chain of subset sums, whose first repeats after so many a (wholes.py)
    )
    ring: int = 4096  # they test tensors by one polynomial, with runs of at most so many rows
    bare: bool = True  # whether sum-checks on the index alone go without masks
    moves: bool = False  # whether to write the kernel's schedule too (plan/moves)
    laid: bool = False  # whether frames end in the digest of a layout that the kernel's verifier can read
    follows: str = ""  # another model's program, whose class, numbers of words and schedule serve this one too
    states: dict = field(default_factory=dict, hash=False)  # what the first line says of the texts (statement/keys.py)
    listed: tuple = field(default=(), hash=False)  # the scores that are allowed and the top temperature, if not the usual ones (spec/ENDS.md, section 3)
    thin: bool | str = (
        False  # whether a one-time proof or link gets a thin program, or the sizes of its own tape (spec/PROTOCOL.md, section 13)
    )
    fixes: dict = field(
        default_factory=dict, hash=False
    )  # what more the weights' one-time proof shows (statement/FIXES.md)


SHORT = dict(sides=2, code_bits=28)
SMALLEST = SHORT | dict(
    largest_code=2**25,
    weight_shape=2**22,
    weight_rate_bits=5,
    byte_price=400_000,
    few_roots=True,
    position_bits=108,
    draw_work=21,
)
LEAN = dict(largest_code=2**23)  # for a large model's woven codes
RARE = dict(work=18, lanes_work=21, draw_work=22, position_bits=112)  # adds little to another program's errors
ONCE = dict(
    byte_price=5_000_000, code_bits=28, largest_code=2**25, few_roots=True, pool=2**17
)  # for the format and links
SELDOM = dict(query_work=24, position_bits=109)  # the queries of proofs without requests
POINT_WORK = 4  # further bits ahead of a point for a polynomial of high degree
MOST_WORK = 22  # bits, but for queries and the clients' coins
TOY = dict(
    work=2,
    lanes_work=3,
    draw_work=4,
    position_bits=12,
    weight_tails=128,
    weight_shape=64,
    weight_running=2**15 - 256,
    running_width=32,
    second_running=2**16 - 8192,
    second_rate_bits=1,
    index_running=2**16 - 8192,
    index_rate_bits=1,
)
TOY |= dict(tiles=((3, None), (2, None)))


def coming():
    """The variable TAPE has the tape's sizes (taped.py), THIN those of a
    one-time proof's (first_visit.py), and COMMON the setting common."""
    return {key: os.environ.get(key.upper(), "").removeprefix("auto") for key in ("tape", "thin")} | {
        "common": json.loads(os.environ.get("COMMON", "{}"))
    }


if sys.stderr.isatty() and (steering := {*os.environ} & {"TAPE", "THIN", "COMMON"}):
    print("These variables steer plans, but for kit.py's:", *sorted(steering), file=sys.stderr)
Settings.__init__ = lambda self, init=Settings.__init__, **given: init(self, **coming() | given)


def rare(toy):
    """For batches without requests, whose errors add to those of all others."""
    usual = Settings(**TOY if toy else {})
    return (
        ({} if toy else ONCE)
        | {key: min(getattr(usual, key) + 3, MOST_WORK) for key in ("work", "lanes_work", "draw_work")}
        | ({"position_bits": usual.position_bits + 3} if toy else SELDOM | {"draw_work": SELDOM["query_work"]})
    )


def priced(settings, packed, percent=4):
    """Requests that share slots send 32 bytes a span. Dearer bytes make room for these."""
    return settings | {"byte_price": Settings(**settings).byte_price * (100 + percent * bool(packed)) // 100}


class Pile:
    """A field buffer that grows as arrays are laid in it, side by side."""

    def __init__(self, program, name, each=True, whole=False):
        self.buffer, self.whole = (
            program.field(name, each, i=0 if whole or not program.nothing else fixed(0)).buffer,
            whole,
        )

    def add(self, /, **axes):
        array = Array(self.buffer, axes, offset=self.buffer.n)
        self.buffer.n += int(array.size) if self.whole else array.size
        return array

    @property
    def size(self):
        return self.buffer.n

    @property
    def all(self):
        return Array(self.buffer, {"i": self.size})


class Eq(Array):
    __slots__ = ("r",)

    def __init__(self, array, r):
        super().__init__(**vars(array))
        self.r = r


class Summand:
    """A product of public and secret arrays, summed over all their axes (and over the cards if one
    of them depends on the card). The same secret object twice is a square. 'at' gives axes their
    first round; the others follow, the last axis of the largest operand first.

    After the sum-check the caller holds one term for each distinct secret i instead:
    .coefs[i] x secret i x .eq(axis) for each of its axes x .eq_card (if it depends on the card).
    .eq(axis) is one buffer for all summands with the same rounds there, and .r is the whole point.
    """

    lanes = None  # Its first axis, if that ends with slopes.lane_weights in place of eq.

    def __init__(self, public, secret, at=None):
        self.operands = [(a, False, 1) for a in public] + [(a, True, e) for a, e in Counter(secret).items()]
        self.secret, self.shift = secret, 0  # a product of secrets may be shifted to later rounds
        self.sizes = sizes_of([*public, *secret])
        self.at = {axis: first for axis, first in (at or {}).items() if axis in self.sizes}
        self.end = max((first + log2(self.sizes[axis]) for axis, first in self.at.items()), default=0)
        for axis in reversed(self.sizes):
            if axis not in self.at:
                self.at[axis] = self.end
                self.end += log2(self.sizes[axis])
        self.per_card = any(a.per_card for a, _, _ in self.operands)

    def end_at(self, rounds):
        ends = [first + log2(self.sizes[axis]) for axis, first in self.at.items() if self.sizes[axis] > 1]
        assert ends, "a product of secrets has no variable for its masks"
        self.shift = rounds - max(ends)
        for axis in self.at:
            self.at[axis] += self.shift * (axis != self.lanes)

    def eq(self, axis):
        return self.point.eq(self.at[axis], **{axis: self.sizes[axis]})

    @property
    def eq_card(self):
        return self.point.eq_card

    @property
    def r(self):
        return self.point.r


class Point:
    """The coins of a sum-check's rounds."""

    def __init__(self, program, r):
        self.p, self.r, self.made = program, r, {}

    def eq(self, first, /, **axes):
        n = int(math.prod(axes.values()))
        if (first, n) not in self.made:
            self.made[first, n] = self.p.eq(self.r.slice("round", first, log2(n)), i=n) if n > 1 else self.p.const(1)
        return self.made[first, n].reshape(**axes)

    @property
    def eq_card(self):
        return self.eq(self.r.size - log2(self.p.cards), card=self.p.cards).by_card("card")


class Equation:
    on_draws = None  # takes the terms that hold drawn places, if these must wait (draws.py)
    gathered = 0  # If set, constants wait in so many shares until phi is read.

    def __init__(self, program, once=False, **settings):
        """'once' is the name of a stack, or True for the weights'."""
        self.p, self.cards = program, program.cards
        self.settings = s = Settings(**(TOY if program.toy else {}) | settings)
        if type(s.running_width) is bool or s.running_width < 1 or s.running_width.bit_count() != 1:
            raise ValueError("running_width must be a power of two")
        self.settings = s = (
            replace(s, block=s.block // 16, large=s.large // 16, period=s.period // 32, run=s.run // 512)
            if program.toy
            else s
        )
        if once:  # Ranges and links add their errors to every batch's, so they take more bits.
            program.once, self.copy_cosets = True, s.weight_cosets
            works = {key: min(getattr(s, key) + 3, MOST_WORK) for key in ("work", "lanes_work", "draw_work")}
            self.settings = replace(
                s,
                tape=s.thin if isinstance(s.thin, str) else "",
                weight_cosets=1,
                **works,
                **dict(position_bits=s.position_bits + 3, query_work=works["draw_work"]) if program.toy else ONCE | SELDOM,
            )
        else:
            works = {
                key: min(getattr(s, key) + s.rarer, max(getattr(s, key), MOST_WORK))
                for key in ("work", "lanes_work", "draw_work")
            }
            works["query_work"] = s.query_work or works["draw_work"]
            self.settings = replace(
                s,
                position_bits=s.position_bits + s.rarer + works["draw_work"] - works["query_work"],
                byte_price=s.byte_price * (100 + 7 * s.rarer) // 100,
                **works,
            )
        if self.settings.position_bits < 1:
            raise ValueError("so much work leaves no bits to the positions")
        program.thrifty, program.block = s.thrifty, s.block
        if s.moves and not s.follows:
            program.log = []
        program.begin("weights" if once is True else once, s)
        if s.rooms:
            if not self.settings.tape:  # A tape ties the words in its closing.
                program.emit("bind", {}, must="pv")
            program.with_rooms()
        self.total, self.shares = program.zero(program.field("phi")), {}
        self.ticks_begun = 0
        self.rounds = []  # for each work: its bits, and the errors of its coins by kind
        self.standing = []  # the same for coins that are drawn once for all proofs
        self.fresh = {}  # the shared coins of the newest work, in piles by size
        self.bytes = Counter()  # of the proof, by kind

    # Coins

    def work(self, bits=None, past="open"):
        """Lets coins be read, under at least so many bits of work."""
        bits = self.settings.work if bits is None else bits
        last = next((line for line in reversed(self.p.lines) if line.must == "pv" and line.op != past), None)
        if not (last and last.op == "work" and self.rounds and self.rounds[-1][0] >= bits):
            self.p.work(bits)
            self.count_round(bits)

    def work_for_clients(self, claims, degree):
        """A cheater wins if any one of these claims passes."""
        bits = max(self.settings.draw_work, 0 if self.p.toy else log2(claims * degree * 101 // 100))
        self.work(bits)

    def count_round(self, bits, elements=0):
        self.rounds.append((bits, Counter()))
        self.fresh = {}
        self.bytes["rounds"] += 8 + 16 * elements

    def risk(self, kind, chance):
        """Where several commitments draw their positions at once, every false one must pass."""
        risks = self.rounds[-1][1]
        risks[kind] = max(risks[kind], chance) if kind == "positions" else risks[kind] + chance

    def coins(self, /, each=False, apart=False, single=False, **axes):
        """Fresh independent coins. Those of one work share an instruction, unless the audit must tell them apart."""
        self.work(past=None)  # What they weigh may read the positions.
        self.risk("joins", 1 / PRIME)
        if apart or each:
            return self.p.note("coins", self.p.coins(each, **axes))
        room = 1 if single or not self.by_size or None in self.fresh else 2 ** log2(math.prod(axes.values()))
        if room not in self.fresh or room > 64:
            pile = self.fresh[room] = Pile(self.p, "coins", each, whole=True)
            self.p.emit("coins", {"out": pile.buffer.name, "first": self.p.first()}, (), [pile.buffer])
        self.fresh[room].add(i=-self.fresh[room].size % room)
        return self.p.note("coins", self.fresh[room].add(**axes))

    by_size = False  # If set, branches mostly cut a toss's strings alike.

    def eq_coins(self, /, least=64, **axes):
        """Weights for a join that has another fresh coin as a factor. If they are eq(r), they have the attribute r."""
        if math.prod(axes.values()) <= least:
            return self.coins(**axes)
        r = self.coins(single=True, round=log2(math.prod(axes.values())))
        self.risk("joins", r.size / PRIME)
        return self.p.note("eq", Eq(self.p.eq(self.p.note("singles", r), **axes), r))

    # Terms

    def constant(self, *factors, scale=1):
        """Takes a term with no secret."""
        if not scale:
            return
        out = self.total
        if self.gathered:  # Lines that add to different entries can run side by side.
            each = any(factor.per_card for factor in factors)
            if each not in self.shares:
                self.shares[each] = self.p.zero(self.p.field("phi", each, share=self.gathered)), cycle(
                    range(self.gathered)
                )
            out = self.shares[each][0].at(share=next(self.shares[each][1]))
        self.p.sum(out, *factors, scale=-scale, add=True)

    @property
    def phi(self):
        while self.shares:
            self.p.sum(self.total, self.shares.popitem()[1][0], add=True)
        return self.total

    def masks(self, /, each=False, **axes):
        """Committed random words that nobody has used, and the array of their weights in the equation."""
        raise NotImplementedError

    in_line = handed = False

    @contextmanager
    def aligned(self):
        """Sum-checks written here have each round at the same turn in all branches, and commitments from here on the same rows."""
        before, self.in_line, self.alike = self.in_line, True, True
        yield
        self.in_line = before

    def agree(self, rounds):
        return rounds

    def sumcheck(self, summands, work=None, error=0, least=1, bare=False):
        """Takes the summands' terms, in one instruction. Its coins may have a further error, and more work.
        It may be bare, without masks, if the index, constants and coins decide all operands."""
        p, work, bare = self.p, work or self.settings.work, bare and self.settings.bare
        for s in summands:
            if (
                len(s.secret) > 1 and not s.end and not (s.per_card and self.cards > 1)
            ):  # a product of scalars needs a variable too
                s.operands.insert(0, (p.const([1, 0], only=2), False, 1))
                s.sizes["only"], s.at["only"], s.end = 2, 0, 1
        rounds = self.agree(max(least, *(s.end + s.per_card * log2(self.cards) for s in summands)))
        for s in summands:
            if len(s.secret) > 1 and not (s.per_card and self.cards > 1):
                s.end_at(rounds)  # inner masks sit on the last round's variable, so their summand must have it
        if p.waiting:
            p.waiting.mask(summands)
        plain, sloped = [(s.at, s.operands) for s in summands], [i for i, s in enumerate(summands) if s.lanes]
        masks, weights = (None, None) if bare else self.masks(i=p.mask_count(rounds, plain, sloped))
        r, coef = p.sumcheck(rounds, work, plain, masks, weights, self.phi, sloped=sloped)

        line, (D, masked, last) = p.lines[-1], p.degree(rounds, plain, bare)
        for degree, elements in (
            [(1, 1)] * (not bare)
            + [(n, n) for n in p.messages(rounds, plain, sloped, bare)[1:-1]]
            + [(1, masked)] * bool(masked)
        ):
            self.count_round(work, elements)
            self.risk(
                "sum-checks", (degree + (degree // 2 if degree > last else 1)) / PRIME + error
            )  # more, since a point may serve a join

        point, coefs = Point(p, r), (coef.at(i=i) for i in range(coef.size))
        for s in summands:
            s.point, s.coefs = point, [next(coefs) for _, secret, _ in s.operands if secret]
        p.note("sumcheck", summands, masks=masks, degree=D, line=line)
        if p.waiting:
            p.waiting.follow(self, summands)
        return point

    # Errors (spec/PROTOCOL.md, section 15)

    def security(self):
        """In bits: the worst round with its work, all rounds with their work, all rounds without."""
        errors = [(sum(risks.values()), 2.0**-bits) for bits, risks in self.rounds + self.standing]
        return [
            -math.log2(x)
            for x in (max(e * w for e, w in errors), sum(e * w for e, w in errors), sum(e for e, _ in errors))
        ]

    def report(self):
        """Errors, proof bytes and rounds, as text."""
        alone, worked = Counter(), Counter()
        for bits, risks in self.rounds + self.standing:
            alone.update(risks)
            worked.update({kind: e * 2.0**-bits for kind, e in risks.items()})
        worst, total, plain = self.security()
        verdict = "meets" if worst >= 128 and total >= 119.5 else "MISSES"
        lines = Counter(side for line in self.p.assign() for side in line.who)
        works = Counter(bits for bits, _ in self.rounds)
        return "\n".join(
            [
                f"security: {worst:.1f} bits a round, {total:.1f} in all, {plain:.1f} without work; {verdict} the targets",
                *(
                    f"  {kind}: {-math.log2(worked[kind]):.1f}, without work {-math.log2(e):.1f}"
                    for kind, e in alone.items()
                ),
                f"proof: about {self.bytes.total() / 1e6:.2f} MB",
                *(f"  {kind}: {n / 1e6:.2f}" for kind, n in self.bytes.most_common()),
                "rounds: " + ", ".join(f"{n} with {bits} bits of work" for bits, n in sorted(works.items())),
                f"instructions: {lines['p']} for the prover, {lines['v']} for the verifier",
            ]
        )
