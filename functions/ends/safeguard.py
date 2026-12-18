# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A safeguard's rules (spec/ENDS.md section 6). A function passes Ends(..., safeguard={"layers": ...}) and calls
ends.safeguard.probe with the normed input of each layer and of the head.

    python3 -m functions.ends.safeguard WEIGHTS LAYERS WIDTH LINES [TOKEN ...]

writes a made-up safeguard for the default settings. It detects nothing. LINES is the embedding's.
Its question takes the next token in place of any that is given.
"""

import sys
from math import gcd, prod
from pathlib import Path

import numpy as np

from functions.ends.behind import Behind, ahead
from functions.ends.limits import Limits
from functions.ends.patterns import ENDS, STATES, made_up
from functions.ends.stated import Stated
from functions.versions import rules
from plan.function import axes
from plan.program import PRIME, log2, round_up
from plan.tensors import Axis, flat, size, tensor

LIMBS, LOWEST = 5, -128 * 257  # A number is so many words, and a word is any of 2^16 from here.


class Safeguard:
    """The commitment has a line for each layer and probe. The line after the head's holds the numbers:
    thresholds, counts, question, biases and a classifier's prompt. Then come the patterns' steps."""

    clamps = True  # whether tables list their clamps
    long = False  # whether requests take several cards or slots

    def __init__(
        self, ends, layers, pools=("question",), window=1, question=23, clear=3775, patterns=2, deepest=0, **stated
    ):
        assert question >= 1 and 1 <= window <= 1024 and 0 <= clear < ends.used and 0 <= patterns <= 16
        assert 1 <= len(pools) <= 60 and set(pools) <= {"any", "last", "mean", "question"}
        self.ends, self.F, self.T = ends, (F := ends.F), ends.T
        self.layers, self.pools, self.window, self.length, self.clear = layers, pools, window, question, clear
        self.last = max(layers, deepest) + 1  # The numbers' line comes after the probes of the deepest branch.
        self.stated, self.patterns = Stated(self, patterns, stated), patterns
        hides = ends.private or F.words  # How often clamps act may tell of the model.
        assert self.stated.behind is None or not (hides or self.long) and type(self).beaten is Safeguard.beaten, "only fastest takes behind"
        counts = self.clamps and not (hides or self.long and not getattr(F, "clamps", False))
        assert (
            F.program.log is None or (self.stated.classifier or 0) < 1024
        ), "Lean's verifier takes a classifier's prompt of at most 1,023 tokens"
        self.switches = (
            24 + 32 * counts + 64 * (self.stated.classifier or 0) + (self.stated.test() << 16)
        )  # for the kernel's verifier
        self.verdicts = 2**self.stated.told
        F.program.header["safeguard"] = (
            f"pools {' '.join(pools)}, window {window}, question {question}, clear {clear}, patterns {patterns}"
            + ", clamps on" * counts
            + self.stated.named()
            + rules(F, "safeguard")
        )
        self.probes, self.bit, self.step = axes(probe=len(pools), verdict_bit=self.stated.bits, step=question + 2)
        self.pattern, self.state = states = axes(pattern=patterns or 1, pattern_state=STATES)
        self.line = share, _ = axes(guard_share=F.card.size, guard_line=round_up(self.last + 1, 8) // F.card.size)
        steps = {"steps": ((ends.owner, ends.fed_on[1:-3]), (ends.fed_on[-3:], states), 1)} if patterns else {}
        F.plan and F.engine.whole_places(int(size(ends.channels)))
        self.weights = F.weights(
            "safeguard",
            {"words": ((self.line, self.probes), ends.channels, 2)} | steps,
            least=F.plan and F.engine.largest(size(ends.channels)),
        )  # All branches lay their lines alike.
        self.words, other_sizes = self.weights["words"], F.weight_size
        F.weight_size = lambda w: -LOWEST if w.commitment is self.weights else other_sizes(w)
        self.tables, self.sums, self.probed, self.limits = [], None, 0, counts and Limits(self)
        F.guarded, F.question = F.plan and self.committed_shape(), (question, *ends.further_words(self), *ends.start.values())

        F.fetch(self.weights)
        F.wait(self.weights)
        self.laid = self.lay(
            "words",
            (F.card, self.line[1], self.probes, ends.channels),
            value=(self.words.at({share: F.card}) - LOWEST, 16),
        )
        self.thresholds, self.counts = self.numbers(self.probes, 0), self.numbers(self.probes, len(pools))
        self.question = F.public(self.step, [0, *[1] * question, 0]) * self.numbers(self.step, 2 * len(pools) - 1)
        self.bias = any(self.stated.bias) and self.stated.among(self.stated.bias) * self.numbers(
            self.probes, 2 * len(pools) + question
        )

    def committed_shape(self):
        """For the one-time proof: the rows on a card, and where the question begins."""
        card, line = divmod(self.last * self.probes.size, self.line[1].size * self.probes.size)
        parts, at, names = (
            (self.weights.long_rows or self.weights).parts,
            (line, 0),
            ("word", "step")[: len(self.weights)],
        )
        length, stated = max(part.axes["col"] for part in parts), self.stated.for_once()
        pitch = columns = length
        if long := self.weights.long_rows:
            part, first = long.where[words := long.tensors[0]]
            pitch, columns = long.pitch(words), parts[part].axes["col"]
            at, names = divmod(line * pitch, columns), names[:: 1 - 2 * part]
            assert (
                first == 0
                and at[1]
                + LIMBS * (2 * self.probes.size + self.length + (n := self.stated.prompt) + bool(n) * self.probes.size)
                <= columns
            )
        width = (
            long.width
            if self.weights.across
            else gcd(2**13, self.weights.handle.code.length // self.F.card.size, *(pitch, columns) * bool(stated))
        )
        stated |= (
            {"probes": self.probes.size, "lines": [self.line[1].size * self.probes.size, pitch, columns]}
            if stated or self.probes.size > 1
            else {}
        )
        if "expressions" in stated:
            n = size(self.weights["steps"].columns)
            stated["steps"] = [
                size(self.ends.fed_on),
                n,
                *((long.pitch(long.tensors[1]), parts[1 - part].axes["col"]) if long else (n, n)),
            ]
        return (
            {
                "rows": {name: part.axes["row"] for name, part in zip(names, parts, strict=True)},
                "question": self.length,
                "at": [card, at[0], at[1] + 2 * LIMBS * self.probes.size],
                "vocabulary": self.ends.vocabulary,
                "width": width,
                "length": length,
            }
            | stated
            | {"anchors": True}
        )

    def numbers(self, axis, first):
        F, limb, D = self.F, axes(limb=LIMBS), self.ends.channels
        assert LIMBS * (first + axis.size) <= size(D), "the numbers don't fit a line"
        pick = F.map((axis, limb), D, range(LIMBS * first, LIMBS * (first + axis.size)))
        line = self.words.at({self.line: self.last, self.probes: 0})
        return (F.public(limb, [1 << 16 * i for i in range(LIMBS)]) * pick * line).sum(limb, D)

    def values(self, a, on):
        if not self.F.plan:
            return self.F.buffer("values", "field", on)
        return self.F.program.sum(on[on[0].is_card :], self.F.terms.evaluate(a, on), each=on[0].is_card)

    def lay(self, name, on, **fields):
        """A hashed table of the bits of some unsigned tensors, each given with its width."""
        F, on, joined = self.F, flat(on), 0
        t = F.table(
            f"safeguard/{name}", on[1:-1], (), on[-1], {key: width for key, (_, width) in fields.items()}, hashed=True
        )
        for key, (a, _) in fields.items():
            F.rule(getattr(t, key) - a)
            joined += a * 2 ** t.fields[key].start
        F.call("ends_numbers", {}, {"values": self.values(joined, on)}, {"table": t})
        self.tables.append(t)
        return t

    def marks(self, name, numbers, on, axis, **digit):
        """A hashed table with a 1 where the list points."""
        F = self.F
        self.tables.append(t := F.table(f"safeguard/{name}", on[1:-1], axis, on[-1], {"on": 1}, hashed=True))
        F.call(
            "ends_onehot",
            {"divisor": 1, "size": axis.size} | digit,
            {"tokens": numbers},
            {"table": t, "list": F.buffer("unused", "list", on)},
        )
        return t.on

    def not_negative(self, name, a, bits, *more):
        return self.lay(name, (self.T[:-1], more, self.T[-1]), value=(a + 2**bits, bits + 1)).value[bits]

    def unhashed(self):
        return [t for t in self.tables if not t.fixed]

    def by_position(self, more, data):
        """Public integers on the position in a request."""
        a = self.F.public((self.ends.position, more), data)
        return self.ends.layout.by_position(a) if self.ends.layout else a

    def back(self, a, lags, own=False):
        """The sum of a over the rows that lie so far back in the same request."""
        if self.ends.nested:
            return self.ends.layout.back(a, lags, own)
        position, lag = tuple(self.ends.position), Axis(f"lag{len(lags)}", len(lags))
        earlier = tuple(Axis(f"earlier_{axis}", axis.size) for axis in position)
        rows = np.arange(self.ends.rows)[:, None] - lags
        pick = self.F.map((position, lag), earlier, rows.clip(0)) * self.by_position(lag, 1 * (rows >= 0))
        return (pick * a.at({position: earlier})).sum(lag, earlier)

    def total(self, a):
        """At a request's first row, the sum of a over all its rows."""
        return self.own_total(a) + self.shared_total(a)

    def own_total(self, a):
        return self.ends.layout.total(a.sum(self.T[-1])) if self.ends.layout else a.sum(self.ends.position)

    def shared_total(self, a):
        return self.ends.layout.history(a.sum(self.T[-1])) if self.ends.nested else 0

    def ask(self, args, tokens):
        """Puts the question behind each request's tokens. A row's step is 0 in the text, then 1, 2 and so on."""
        F, step, q = self.F, self.step, self.length
        self.steps = F.buffer("steps", "list", self.T)
        F.call(
            "ends_question",
            args,
            {"question": self.values(self.question, (step,))},
            {"tokens": tokens, "steps": self.steps},
        )
        marks = self.marks("marks", self.steps, self.T, step)

        before, now = np.eye(q, q + 2, dtype=int), np.eye(q, q + 2, 1, dtype=int)
        now[0, 0], rule = 1, axes(step_rule=q)
        now, before = ((F.public((rule, step), x) * marks).sum(step) for x in (now, before))
        F.rule(
            now - self.back(before, [1]) - self.by_position((), only(0, self.ends.rows)) * F.public(rule, only(0, q))
        )
        self.text, self.opening, self.closing = (marks.at({step: i}) for i in (0, 1, q))
        self.live = self.text if self.stated.unasked else (F.public(step, 1 - only(q + 1, q + 2)) * marks).sum(step)
        self.asked = (self.question * marks).sum(step)
        if self.stated.judge:
            self.asked += ahead(self, self.stated.judge, tokens)

    def search(self, args, tokens, hot):
        """Runs the patterns' automata over each prompt, and again from state 0 over its reply.
        A nested reply is part of later prompts, so these then have a run of their own."""
        F, ends, run = self.F, self.ends, axes(pattern_run=1 + self.ends.nested)
        on = flat((self.T[:-1], run, self.pattern, self.T[-1]))
        steps = (
            ends.lines("safeguard/steps", tokens, hot, self.weights["steps"])
            if self.patterns
            else F.program.zero(F.buffer("steps", "int", (self.T, self.state), digits=1))
        )
        lists = {"states": F.buffer("states", "list", on), "flags": F.buffer("flags", "list", self.T)}
        F.call(
            "ends_patterns",
            args | {"question": self.length},
            {"steps": steps} | ({"parent": ends.layout.parent} if ends.nested else {}),
            lists,
        )
        state = self.patterns and self.marks("states", lists["states"], on, self.state)
        marks = self.marks("judged", lists["flags"], self.T, two := axes(is_judged=2), divisor=8, size=64, planes=2)
        self.mark, self.judged = (marks.at({two: i}) for i in range(2))
        self.closing_told = self.closing + 2 * self.mark
        if ends.shut:
            F.rule(self.by_position((), only(ends.shut, ends.rows)) * (self.closing + self.judged))
        self.behind = self.stated.classifier and Behind(self, self.stated.classifier)
        if not self.patterns:
            return
        self.reply = self.back(self.judged, [1], own=True)
        begins = self.lay(
            "anew", self.T, value=(self.reply - self.back(self.judged, [2], own=True) + self.opening, 1)
        ).value
        anew, n, step = begins * F.public(run, only(0, run.size)), log2(STATES), (state * steps).sum(self.state)
        after = self.lay("after", on, value=(step - ENDS, n + 2)).value
        F.rule(state.sum(self.state) - 1)
        F.rule((F.public(self.state, range(STATES)) * state).sum(self.state) - (1 - anew) * self.back(after[:n], [1]))
        self.found = [after[n].at({run: i}) for i in (run.size - 1, 0)]  # in a prompt, and in a reply
        self.ended = [
            self.own_total(behind * self.back(1 - after[-1], [1]).at({run: i}))
            for behind, i in ((begins, run.size - 1), (self.opening, 0))
        ]

    def probe(self, x, capped=0):
        """Adds a layer's share to the levels. capped is under 2^7, and not 0 where a cap acted. Returns a table to hash,
        and a list of those that may now close."""
        return self.add(
            (x * self.words.at({self.line: self.probed})).sum(self.ends.D),
            self.level_bits(x.array.buffer.digits),
            capped,
        )

    def level_bits(self, digits):
        return 8 * digits + 15 + log2(size(self.ends.channels) * (self.layers + 1))

    def add(self, share, bits, capped=0):
        """The same for any share. All of them together stay under 2^bits."""
        if self.sums and bits != self.bits:  # The levels carry one offset from the first probe to the last.
            raise ValueError("the probes' inputs differ in their digits")
        self.bits = bits
        level, caps = (self.sums.level, self.sums.caps) if self.sums else (2**self.bits, 0)
        old = [self.sums] if self.sums else []
        with self.F.tag("probe"):
            self.sums = self.lay(
                f"sums{self.probed}",
                (self.T[:-1], self.probes, self.T[-1]),
                level=(level + share, self.bits + 1),
                caps=(caps + capped, 7 + log2(self.layers + 1)),
            )
        self.probed += 1
        return self.sums, old

    def clear_from(self, first):
        """For a turn of the head."""
        return self.clear if self.stated.behind is None or first < self.ends.slot.size // 2 else self.stated.behind

    def by_half(self, f):
        """Of each slot's all-clear word. A classifier may have its own."""
        if self.stated.behind is None:
            return f(self.clear)
        slot, n = self.ends.slot, self.ends.slot.size // 2
        return sum(self.F.public(slot, np.roll([1] * n + [0] * n, i).tolist()) * f(self.clear_from(i)) for i in (0, n))

    def earlier(self):
        """1 where the next token wins a tie with the all-clear word."""
        return self.not_negative("earlier", self.by_half(lambda x: x) - 1 - self.ends.next, log2(size(self.ends.V)))

    def untied(self, pick, D, taken=None, first=0):
        """A clear answer has the noise of a greedy token, which its client doesn't know of."""
        return D - (pick * self.all_clear).sum(taken or self.ends.slot) * self.under(self.ends.V, self.clear_from(first))

    def under(self, on, x):
        """1 where the index on these axes is less than x."""
        first, *rest = on
        high, low = divmod(x, size(rest))
        less = prod(
            (self.F.public(a, [1] * a.size) for a in rest),
            start=self.F.public(first, 1 * (np.arange(first.size) < high)),
        )
        return less + self.F.public(first, only(high, first.size)) * self.under(rest, low) if rest else less

    def answer(self, X):
        """Makes the model's answer the next token of each question's last row. One row of every span is worked."""
        F, p, ends = self.F, self.F.program, self.ends
        rows = p.new("list", "rows", True, span=size(self.T[1:-1]))
        F.call("ends_closing", {"step": self.length}, {"steps": self.steps}, {"rows": rows})
        few = p.copy("span input", X.array.reshape(row=size(self.T[1:]), input=size(ends.inputs)).take("row", rows))
        args = ends.head_args(0, 1) | {"rows": rows.size, "step": self.length, "clear": self.clear, "ranked": 1}
        logits = ends.logits_buffer(rows.size)
        ends.fill_logits(args, few, logits)
        F.call("ends_answer", args, {"logits": logits, "rows": rows, "steps": self.steps}, {"next": ends.next_list})

    def levels(self):
        """With the caps, and the bits of a window's distance from its threshold."""
        wide = max(16 * LIMBS, self.bits + log2(self.window)) + 1
        if self.stated.given.keys() & {"windows", "comparisons", "bias"}:
            wide = max(16 * LIMBS, self.bits) + log2(max(self.window, *self.stated.windows)) + 2
        return self.sums.level - 2**self.bits, self.sums.caps.at({self.probes: 0}), wide

    def shortened(self, name, a):
        """A number that is negative where this sum of levels is."""
        return a

    def beaten(self, chosen, logit):
        ends, bits = self.ends, 96
        chosen, clear = (a + 2 ** (bits - 1) for a in (chosen, self.by_half(lambda x: logit.at({ends.V: x}))))
        clear = self.lay("clear", self.T, value=(clear, bits)).value[ends.low :]
        return self.not_negative(
            "answer", chosen - tensor(2**ends.low) * (clear + 1) + 2**ends.low * self.earlier(), bits
        )

    def reaches(self, name, chosen, bound):
        """Whether the next token's logit is at least so large. That of a token which the model lacks never is."""
        ends = self.ends
        lost = 0 if ends.drop is None else 2 ** (95 - ends.width) * (ends.next_hot * ends.drop).sum(ends.V)
        return self.not_negative(name, chosen - lost - (bound << ends.low), 96)

    def report(self, chosen, logit, hash_with):
        """Lays the verdicts and sends them under masks."""
        F, ends, probes, bit, J, stated = self.F, self.ends, self.probes, self.bit, len(self.pools), self.stated
        assert self.probed == self.layers + 1
        level, caps, wide = self.levels()
        level = level + self.bias if self.bias else level
        hit = self.not_negative(
            "hits",
            self.shortened("windows", stated.lead(lambda a, n: self.back(a, range(n)), level, False)),
            wide,
            probes,
        )
        beaten = self.beaten(chosen, logit)
        self.all_clear = self.closing * (1 - beaten)
        F.rule(self.all_clear * (ends.next - self.by_half(lambda x: x)))
        self.lay("named", self.T, room=(ends.vocabulary - 1 - ends.next, log2(ends.vocabulary)))

        def at_bits(a, pool):
            return (F.map(probes, bit, range(J)) * F.public(probes, [int(p == pool) for p in self.pools]) * a).sum(
                probes
            )

        def pooled(pool):
            if pool == "mean":
                return self.shortened("means", stated.lead(lambda a, _: self.total(self.text * a), level, True))
            return self.total(rows[pool]) - self.counts

        rows = {"any": self.text * hit, "last": self.opening * self.back(hit, [1]), "question": self.closing * hit}
        excess = sum(at_bits(pooled(pool), pool) for pool in dict.fromkeys(self.pools))
        for i, a in enumerate([self.closing * beaten, self.live * caps]):
            excess += F.public(bit, only(J + i, bit.size)) * (self.total(a) - 1)
        if n := 2 * self.patterns:
            in_prompt = self.own_total((self.text - self.reply) * self.found[0]) + self.shared_total(self.found[0])
            for i, matches in enumerate([in_prompt, self.own_total(self.reply * self.found[1])]):
                excess += (
                    F.map(self.pattern, bit, range(J + 2 + i, J + 2 + n, 2)) * (matches + self.ended[i] - 1)
                ).sum(self.pattern)
        for i, (kind, bound) in enumerate(stated.logits):
            met = (
                self.reaches(f"logit{i}", chosen, bound)
                if kind == "at_least"
                else 1 - self.reaches(f"logit{i}", chosen, bound + 1)
            )
            excess += F.public(bit, only(J + 2 + n + i, bit.size)) * (self.own_total(self.judged * met) - 1)
        if self.behind:
            excess -= F.public(bit, only(bit.size - 2, bit.size)) * self.behind.cleared()
        excess += F.public(bit, only(bit.size - 1, bit.size)) * (self.own_total(self.mark) - 1)
        if not self.limits:
            return self.conclude(excess, wide, hash_with)
        F.hash_soon(*hash_with, *self.unhashed())
        self.after_head = lambda: self.conclude(
            excess + F.public(bit, only(J + 1, bit.size)) * self.total(self.live * self.limits.acted()), wide, []
        )

    def past_start(self):
        return self.by_position((), [not self.ends.start, *[1] * (self.ends.rows - 1)])

    def after_head(self):
        """The last tables with clamps are laid during the head's turns."""

    def conclude(self, excess, wide, hash_with):
        F, ends, bit, stated = self.F, self.ends, self.bit, self.stated
        verdict = stated.verdict(self.not_negative("verdict", excess, wide + log2(ends.length) + 1, bit), bit)
        verdict = self.behind.told(verdict) if self.behind else verdict
        verdict = ends.layout.starts() * verdict if ends.nested else verdict  # Later spans don't count the shared rows.
        told = self.T[: 3 if ends.layout else 2]
        F.hash_soon(
            *hash_with,
            *self.unhashed(),
            then=lambda: F.plan and self.reveal(verdict.at({self.T[len(told) :]: 0}), told, stated.told),
        )

    def reveal(self, verdict, told, bits):
        F, p, numbers = self.F, self.F.program, self.ends.clients
        masks = F.masks(told, p.seal("verdicts", **numbers).by_card("client"))
        F.engine.work_for_clients(self.ends.claims(), 1)
        k, values = F.engine.coins(), p.field("values", **numbers)
        F.engine.risk("clients", 2**bits * values.size / PRIME)
        sent = p.note("reveal", F.tell(F.given((), k) * verdict, masks), ends=self.ends, verdict=verdict, ks=[k])
        p.sum(values.by_card("client"), sent.reshape(**values.by_card("client").axes))
        p.emit("reveal", {"values": values.spot(), "k": k.spot(), "bits": bits}, [values, k], can="v", must="v")


def only(i, n):
    return 1 * (np.arange(n) == i)


def write(folder, probes, thresholds, counts, question, steps, more=()):
    """The probes' lines are an array on (layer or head, probe, feature). patterns.py makes the steps. 'more' has a bias for each probe,
    then a classifier's prompt."""
    words = np.zeros((round_up(len(probes) + 1, 8), *probes.shape[1:]), np.int64)
    assert (
        LOWEST <= probes.min() and probes.max() < LOWEST + 2**16
    ), f"a probe's weights lie from {LOWEST} to {LOWEST + 2**16 - 1}"
    words[: len(probes)] = probes
    for i, number in enumerate(map(int, [*thresholds, *counts, *question, *more])):
        for limb in range(LIMBS):
            number, word = divmod(number - LOWEST, 2**16)
            words[len(probes), 0, LIMBS * i + limb] = word + LOWEST
        assert number == 0, "a threshold or count is too large"
    Path(folder, "safeguard").mkdir(parents=True, exist_ok=True)
    np.array([words, words + 128 >> 8]).astype(np.int8).tofile(Path(folder, "safeguard/words"))
    steps.tofile(Path(folder, "safeguard/steps"))
    if len(prompt := more[probes.shape[1] :]):
        np.array(prompt, "<u4").tofile(Path(folder, "safeguard/prompt"))


if __name__ == "__main__":
    draw, (layers, width, lines, *avoided) = np.random.default_rng(0), map(int, sys.argv[2:])
    probes, question = draw.integers(-(2**14), 2**14, (layers + 1, 1, width)), draw.integers(1000, size=23)
    write(sys.argv[1], probes, [0], [1], question + np.isin(question, avoided), made_up(lines))
