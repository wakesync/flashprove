# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The words of each token and head: its weights, the edges of its windows, and its gain (FUNCTION.md, Mamba)."""

from types import SimpleNamespace

import numpy as np

from functions.super.format import *
from functions.super.gadgets import Divide, Pieces
from functions.super.recipes import listed, piece_of
from functions.super.scan import Scan
from plan.bounds import signed
from plan.function import axes
from plan.tensors import Tensor

OCTAVE, DEEPER = 2**LOG_STEP.unit, DECAY.cut - LOG_STEP.unit  # The depth has so many more low bits.
STRIDE = BUCKET << DECAY.cut
RAISED = (
    16 - FULL << TOTAL_BITS - 4
)  # A total is laid with this added, so that its top bit says whether the bucket is full.


def state(position):
    """Only these words are hashed. The total, the age and the length of the bucket before each lie in one of several fields,
    by the next token's jump, so that what it takes over is a form."""
    return {
        "depth": DECAY.cut + 6,
        "jump": Pieces([0, 1, 2, 18]),
        "forced": 1,
        "slack": 2,
        "coming": Pieces(range(4)),
        "gain": GAIN_BITS,
        **dict.fromkeys(("kept_total", "lost_total"), TOTAL_BITS + 1),
        **dict.fromkeys(("kept_age", "moved_age", "lost_age", "kept_length", "lost_length"), position),
    } | ({"deeper": 1} if 2**position > VERY_LONGEST else {})  # Forced jumps may then take the depth past 64.


def depth_of(s):
    return s.depth + 2 ** (DECAY.cut + 6) * s.deeper if hasattr(s, "deeper") else s.depth


def walk(argument, rate, of_b, of_c, floor, opening, decay=DECAY, weight=WEIGHT):
    """Along each text, as FUNCTION.md says. The arrays are on (card, slot, span, heads, position), where a text fills a slot."""
    start, slope, constant = (
        listed(column, piece_of(LOG_STEP.curve["starts"], argument)) for column in LOG_STEP.curve.values()
    )
    log, shape = slope * (argument - start >> LOG_STEP.cut) + constant, np.moveaxis(argument, 2, -2).shape
    given = [
        np.moveaxis(a + 0 * log, 2, -2).reshape(*shape[:-2], -1)
        for a in (log + of_b, decay.value(log + rate), of_c, floor, opening)
    ]
    rows, depth, total, age, length = [], 0, 0, 0, 0
    for height, decay, of_c, floor, opening in zip(*(np.moveaxis(a, -1, 0) for a in given)):
        depth, total = np.where(opening, -STRIDE, depth) - decay, np.where(opening, 0, total)
        forced = total + RAISED >> TOTAL_BITS
        needs = [
            ((height - (depth >> DEEPER)) // OCTAVE - WEIGHT.high) // BUCKET + 1,
            -((((depth >> DEEPER) + of_c) // OCTAVE - floor) // BUCKET),
        ]
        jump = np.maximum(forced, np.maximum(*needs))
        depth = depth + STRIDE * jump
        total = np.where(jump, total >> BUCKET, total) + weight.value(height - (depth >> DEEPER))
        age, length = np.where(jump, 0, age + 1), np.where(jump > 1, 0, np.where(jump, age + 1, length))
        rows.append(
            (
                depth,
                jump,
                forced,
                sum(1 * (need < jump) for need in needs),
                GAIN.value((depth >> DEEPER) + of_c),
                total + RAISED,
                age,
                length,
            )
        )
    depth, jump, forced, slack, gain, total, age, length = np.stack(rows, -1).astype(np.int64)
    coming = np.minimum(np.roll(jump, -1, -1), 2)
    out = dict(
        depth=depth,
        jump=jump,
        forced=forced,
        slack=slack,
        coming=coming,
        gain=gain,
        kept_total=total * (coming == 0),
        lost_total=total * (coming > 0),
        kept_age=age * (coming == 0),
        moved_age=age * (coming == 1),
        lost_age=age * (coming == 2),
        kept_length=length * (coming == 0),
        lost_length=length * (coming > 0),
    )
    return {name: np.moveaxis(a.reshape(shape), -2, 2) for name, a in out.items()}


def cases(pick):
    """Whether a jump is 0, 1 or more."""
    return (pick(row) for row in np.eye(3, dtype=int))


class Scanning:
    far, walk = {}, staticmethod(walk)  # The first goes with the calls' arguments.
    decay, weight = DECAY, WEIGHT
    finer = 0  # further bits of the weights and of the scan's sums

    def scan_axes(self):
        self.window, self.edge, self.mark = axes(window=2, edge=2, mark=32)
        self.span_digits = axes(
            upper_span=-(-self.span.size // 32), high_span=min(self.span.size, 32)
        )  # In a long text, the number of a span has two digits.
        self.last, self.opening = self.looking_back(1), self.before_start(1)
        return dict(
            step=(self.heads, self.W),
            step_scale=self.heads,
            step_bias=self.heads,
            rate=self.heads,
            skip=self.heads,
            floor=self.heads,
        )

    def long_note(self, name, a):
        """64 bits for each token and head."""
        return self.F.note(
            name,
            (self.word_axes(self.heads), self.two),
            a,
            self.count(self.two),
            fill=lambda a, i: (a >> 32 * i) % 2**32,
        )

    def scan(self, stream, w, x, bc):
        """Y + skip x in the units of each token's bucket, and the gain that leads from these to the model's."""
        F, sums = self.F, self.step_sums(stream, w, self.heads)
        with F.calling(
            "steps",
            f"{self.name}/steps",
            self.far,
            late=True,
            sums=sums,
            exponents=bc.exponents,
            scale=w["step_scale"],
            bias=w["step_bias"],
            rate=w["rate"],
            skip=w["skip"],
            floor=w["floor"],
            **self.listed,
        ):
            argument, rate = self.times(stream.features, w, "step") + w["step_bias"], 2**RATE * w["rate"]
            of_b, of_c = (
                (bc.exponent + OCTAVE * more).at({self.side: i})
                for i, more in enumerate((SURFACE, GAIN_OCTAVES - SURFACE))
            )
            s = self.words("state", self.heads, state(position_bits(self.config)))
            s.lay(self.walk, argument, rate, of_b, of_c, w["floor"], self.opening)
            skip, high = self.gain(s, of_c, w)
            skip, bits, cut = 2**self.finer * skip if self.finer else skip, WEIGHT.high + self.finer, Y_CUT + self.finer
            near, far, edges = self.recurrence(s, argument, rate, of_b, high)
            weights = F.store(
                "weights",
                F.map((), self.window, 0) * near + F.map((), self.window, 1) * far,
                self.word_axes((self.heads, self.window)),
                bits,
            )
            marks, skips = self.marks(edges), self.long_note("skips", skip)
            steps = near + 2**bits * (s.jump.marker + 4 * far)
            steps = self.long_note("steps", steps) if self.finer else F.note("steps", self.word_axes(self.heads), steps)
            out = SimpleNamespace(gain=s.gain, noted_gain=self.long_note("gain", s.gain))
        with F.calling("scan", f"{self.name}/scan", self.far, x=x.note, bc=bc.note, steps=steps, skips=skips):
            out.others = bc.value, weights, skip, marks, steps, skips
            out.value = Scan(self, x.value, *out.others).value
            out.y = F.note("y", x.value.axes, out.value, fill=lambda a: a + 2**cut // 2 >> cut, bits=39)
            out.rest = F.note(
                "rest", x.value.axes, out.value, fill=lambda a: (a + 2**cut // 2) % 2**cut, bits=cut if self.finer else None
            )
        return out

    def step_sums(self, stream, w, heads):
        with self.F.calling("step_sums", f"{self.name}/step_sums", stream=stream.features, lines=w["step"]):
            return self.F.note(
                "sums", (self.T, heads), (stream.features * w["step"]).sum(self.W), fill=lambda a: a % 2**32
            )

    def gain(self, s, of_c, w):
        """Returns the skip over the gain, and whether the gain is a bucket or more over its floor."""
        fields = {
            "power": GAIN,
            "above": Pieces([0, BUCKET, BUCKET + 64]),
            "skip": Divide(SKIP_BITS + 1, GAIN.bits + 1),
        }
        t = self.words("gain_words", self.heads, fields, hashed=False)
        power, top = t.power(depth_of(s)[DEEPER:] + of_c), 2 * BC_UNIT + GAIN_OCTAVES + GAIN.bits - SKIP
        s.rule(power.value - s.gain)
        skip = w["skip"] * power.by_octave([2 ** (top - max(octave, 0)) for octave in GAIN.octaves.starts])
        t.above(power.octave - w["floor"])
        return t.skip(skip + 2**SKIP_BITS * power.within, power.within) - 2**SKIP_BITS, t.above.marker

    def recurrence(self, s, argument, rate, of_b, high):
        t = self.words("step_words", self.heads, {"log": LOG_STEP, "decay": self.decay}, hashed=False)
        decay = t.decay(t.log(argument) + rate)
        t = self.words("weight_words", self.heads, {"weight": self.weight}, hashed=False)
        weight = t.weight(decay.argument - rate + of_b - depth_of(s)[DEEPER:])

        (jump, own), (_, coming) = s.jump(), s.coming()
        same, moved, lost = cases(coming)
        s.never(s.forced, next(cases(own)))
        s.never(jump - s.forced, s.slack[1])
        s.never(1 - same, s.kept_total + s.kept_age + s.kept_length)
        s.never(same, s.lost_total + s.lost_length)
        s.never(1 - moved, s.moved_age)
        s.never(1 - lost, s.lost_age)
        age, length, bits = (
            s.kept_age + s.moved_age + s.lost_age,
            s.kept_length + s.lost_length,
            position_bits(self.config),
        )

        def total(cut=0):
            return s.kept_total[cut:] + s.lost_total[cut:] - (RAISED >> cut)

        def carried(cut=0):
            return (
                s.kept_total[cut:]
                - (RAISED >> cut) * same
                + s.lost_total[cut + BUCKET :]
                - (RAISED >> cut + BUCKET) * (1 - same)
            )

        def step(cut):
            return total(cut) - self.previous(carried(cut))

        # A weight is the step of the total, so that no rounding adds up.
        near, far = (step(cut - self.finer) for cut in (WEIGHT.cut, WEIGHT.cut + BUCKET))
        # A number, what the token before says that it is, what it is at first, and its bits. All lie side by side in one rule.
        laws = [
            (total() - weight.value, carried(), 0, TOTAL_BITS + 2),
            (age, s.kept_age + same, 0, bits + 1),
            (length, s.kept_length + s.moved_age + moved, 0, bits + 1),
            (s.jump.marker, s.coming.marker, 2, 2),
            (s.forced, s.kept_total[-1] + s.lost_total[-1], 0, 1),
            (s.slack - weight.under(WEIGHT.high - BUCKET) - high, 0, 0, 2),
            (depth_of(s) - STRIDE * jump + decay.value, depth_of(s), -STRIDE, 0),
        ]
        for laws in (laws[:-1], laws[-1:]) if 2**bits > VERY_LONGEST else (laws,):  # Else they pass an int buffer's size.
            now, before, first = (
                sum(law[i] * 2 ** sum(other[3] + 1 for other in laws[:k]) for k, law in enumerate(laws))
                for i in range(3)
            )
            s.rule(merged(now) - self.previous(before) - first * self.opening)
        return near, far, self.numbered() - age - self.count(self.edge) * length

    def numbered(self):
        return self.count(self.position)

    def edge_digits(self):
        """By name: the unit, the number of values, the keys' axes and the keys' own digit on these."""
        axes = (*self.span_digits, self.key) if is_long(self.config) else self.keys
        names = zip(("upper", "high", "low")[-len(axes) :], (1024, 32, 1)[-len(axes) :], axes)
        return {name: (unit, 32, (a,), np.arange(a.size)) for name, unit, a in names}

    def in_order(self, a, rows):
        """From an order of keys and rows within a slot to that within a card. Also returns the axes of the rows."""
        return a, self.position

    def marks(self, edges):
        """The one-hots of the edges' digits, by name. A one past a digit's values counts twice."""
        digits = {name: digit[:2] for name, digit in self.edge_digits().items()}
        t, count, hots = (
            self.words("marks", (self.heads, self.edge, self.mark), dict.fromkeys(digits, 1), hashed=False),
            self.count(self.mark),
            {},
        )
        t.lay(lambda a, mark: {name: a // unit % n == mark for name, (unit, n) in digits.items()}, edges, count)
        past = sum(
            64**i * getattr(t, name) * self.F.public(self.mark, 1 * (np.arange(32) >= n))
            for i, (name, (_, n)) in enumerate(digits.items())
            if n < 32
        )
        t.rule(
            (sum(64**i * getattr(t, name) for i, name in enumerate(digits)) + past).sum(self.mark)
            - sum(64**i for i in range(len(digits)))
        )
        t.rule((count * sum(unit * getattr(t, name) for name, (unit, _) in digits.items())).sum(self.mark) - edges)
        for name, (unit, n) in digits.items():
            where = self.F.note(
                name, self.word_axes((self.heads, self.edge)), edges, fill=lambda a, unit=unit, n=n: a // unit % n
            )
            hots[name] = getattr(t, name).hot(self.mark, where.array)
        return hots


def merged(a):
    """The same tensor, with one form for each table among its plain terms."""
    forms, others = {}, []
    for term in a.terms:
        if len(term.factors) == 1:
            form = term.factors[0][0]
            forms[form.table] = signed(term.coef) * form + forms.get(form.table, 0)
        else:
            others.append(term)
    return sum(forms.values(), Tensor(a.axes, others))
