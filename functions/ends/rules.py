# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The two ends of a model (spec/ENDS.md section 4), for any function:

    ends = Ends(F, T, D, unit=16, width=26, embedding_digits=2, head_digits=1)
    first = ends.embed()                    # a stored tensor on (T, D)
    ...
    F.tick(..., open=[ends.embedding])      # once the rules that read it have joined
    ...
    F.fetch(ends.head)                      # about a layer ahead
    ends.judge(X)                           # ticks its own tables and opens the head

T is (card, slot, axes of the position), the last of size 32. Both weight files have LINES lines, zero past the vocabulary.
"""

from itertools import count, pairwise
from math import prod

from functions.ends.gumbel import NOISE_BITS, UNIT, table as noise_table
from functions.ends.safeguard import Safeguard, only
from functions.ends.shape import EVERY, UNBOUNDED
from functions.versions import VERSIONS
from plan.function import axes
from plan.program import PRIME, ceil_div
from plan.tensors import Axis, flat, size, tensor

VOCABULARY, LINES, START, STOPS = 202_048, 202_240, 200_000, (200_001, 200_007, 200_008)
CLASSES = 42  # of a score; a seal doesn't fix which one is claimed
LOGIT_ROWS = 2**13  # that a narrow head holds at a time
WIDE_WORDS = {"vocabulary": 2**18, "lines": 2**18, "start": 2**18 - 1, "framed": True}


class Ends:
    """A nat is 2^unit units of a logit. 2^width must exceed any difference of two logits by 32 nats.
    The GPU prover takes widths up to 32.
    The head takes up to 'at_once' slots of each card at a time. 'inputs' are its features, if those aren't D.
    Tokens from 'used' on, whose lines of the head are zero, get the logit -2^(width - 1).
    To hide them, set .drop to a committed tensor of that loss, and .private to the entry that has 'used' and 'stops'.
    'framed' does so, with a bit for each token beside the head's lines (functions/padding.py).
    With 'start', the verifier rejects a request that begins with another token.
    No request uses its row 'shut', from which on the function would be another.
    With a layout (layout.py), requests share slots. 'safeguard' has the settings of safeguard.py."""

    safeguard_kind, unused_digits, most_entries = Safeguard, 1, None
    spread = False  # whether a request lies on all cards

    def __init__(
        self,
        F,
        T,
        D,
        unit,
        width,
        embedding_digits,
        head_digits,
        at_once=None,
        vocabulary=VOCABULARY,
        lines=LINES,
        stops=STOPS,
        inputs=None,
        used=None,
        start=None,
        layout=None,
        safeguard=None,
        framed=False,
        place_runs=None,
        shut=None,
    ):
        assert UNIT <= unit and 5 < width - unit <= 20 and width < 63 and vocabulary % 32 == 0
        self.F, self.T, self.D, self.unit, self.width = F, flat(T), flat(D), unit, width
        self.channels = self.D  # of a safeguard's lines
        self.low = unit - UNIT  # the bits of a sum that the score leaves out
        self.vocabulary, self.used, self.stops, self.inputs = (
            vocabulary,
            used or vocabulary,
            list(stops),
            flat(inputs or D),
        )
        card, self.slot, *self.position = self.T
        self.taken = self.slot  # what pick() takes from
        self.rows, self.start = size(self.position), {} if start is None else {"start": start}
        self.length = self.rows * (card.size if self.spread else 1)  # of a slot, over all cards that share it
        self.layout, self.spans = layout, layout.span.size if layout else 1  # A slot has so many numbers.
        self.nested = bool(layout and layout.nested)
        longest = 32 * layout.longest if layout else self.length
        assert not shut or longest <= shut + 1
        self.shut = shut if shut and longest > shut else 0

        runs = lines // (32 * card.size)
        slots = largest_divisor(
            runs, 20
        )  # A place of the noise is a few pieces, and one of the margins a single piece.
        widest = F.engine.largest(width) if F.plan else width  # All branches need the same axes for the clients' coins.
        entries = largest_divisor(slots, self.most_entries or 352 // widest)
        blocks = {"v_block": runs // slots}
        if runs // slots > 256:  # too many rows for one one-hot
            groups = largest_divisor(runs // slots, 8)
            blocks = {"v_group": groups, "v_block": runs // slots // groups}
        self.V = self.fed_on = part, *block, entry, lane = axes(
            v_part=card.size, **blocks, v_piece=slots // entries, v_entry=entries, v_lane=32
        )
        assert size(self.V) == lines >= vocabulary
        self.at_once = at_once or max(
            55 * 10**9 // (self.rows * lines * width), 1
        )  # A bit of a margin takes a byte of memory.
        if at_once and layout:
            self.at_once = round(at_once * layout.longest / self.spans)

        self.owner = F.another_card("v_owner")
        self.embedding = F.weights("embedding", {"lines": ((self.owner, block), (entry, lane, D), embedding_digits)})
        split = -2
        if (
            place_runs and slots != place_runs and lines % (32 * place_runs) == 0 and not framed
        ):  # Only the embedding is cut by card.
            places, split = lines // (32 * place_runs), -1
            self.V = (
                *axes(h_group=places // (n := largest_divisor(places, 256)), h_block=n, h_piece=1, h_entry=place_runs),
                lane,
            )
        unused = {"unused": (self.V[:1], self.V[1:], self.unused_digits)} if framed else {}
        self.head = F.weights("head", {"lines": (self.V[:split], (self.V[split:], self.inputs), head_digits)} | unused)
        self.tables, self.digits, self.shares, self.guard_settings, self.safeguard = [], {}, {}, safeguard, None
        F.question = 0, *self.further_words(False)
        self.drop, self.private = (2 ** (width - 1) * self.head["unused"], "ends") if framed else (None, None)

    def one_hots(self, name, tokens, V=None):
        """A list's tokens, as a number and as a one-hot on the vocabulary."""
        F, (_, *place, lanes), V = self.F, self.T, V or self.V
        hot, digits = self.digits.setdefault(name, []), [*V[:-3], V[-3:-1], V[-1]]
        parts = self.shares[name] = [0] * len(digits)
        for i, digit in enumerate(map(flat, digits)):
            if size(digit) == 1:
                hot.append(F.public(digit, [1]))
                continue
            table = F.table(f"{name}{i}", place, digit, lanes, {"on": 1}, hashed=True)
            where, divisor = F.buffer(f"{name}{i}", "list", self.T), size(flat(digits[i + 1 :]))
            F.call(
                "ends_onehot",
                {"divisor": divisor, "size": size(digit)},
                {"tokens": tokens},
                {"table": table, "list": where},
            )
            F.rule(table.on.sum(digit) - 1)
            parts[i] = divisor * (F.public(digit, range(size(digit))) * table.on).sum(digit)
            hot.append(table.on.hot(digit, where))
            self.tables.append(table)
        return sum(parts), prod(hot)

    def lines(self, name, tokens, hot, weights):
        """Each token's line of the weights."""
        V, features = weights.axes[: (n := weights.axes.index(self.V[-1]) + 1)], weights.axes[n:]
        lines = self.F.stored(
            name,
            (hot.at({V if V == self.V else self.fed_on: V}) * weights).sum(V),
            (self.T, features),
            weights.array.buffer.digits,
        )
        lines.array.buffer.bf16 = weights.array.buffer.bf16
        self.F.call("ends_lines", {}, {"tokens": tokens, "weights": weights}, {"out": lines})
        return lines

    def embed(self):
        F = self.F
        with F.tag("embedding"):
            self.clients = {"slot": self.slot.size, "client": F.card.size, "number": self.spans}
            if F.plan:
                F.engine.told = prod(self.clients.values()) * (1 + bool(self.guard_settings))
            F.fetch(self.embedding)
            args = {"rows": self.rows, "spans": self.spans, "vocabulary": self.vocabulary}
            tokens, self.next_list = lists = [F.buffer(name, "list", self.T) for name in ("token", "next")]
            for ahead, out in enumerate(lists):
                F.call("ends_tokens", args | {"ahead": ahead}, writes={"out": out})
            if self.guard_settings:  # The next tokens then wait for the answers.
                self.safeguard = self.safeguard_kind(self, **self.guard_settings)
                self.safeguard.ask(args, tokens)
            self.token, hot = self.fed, _ = self.one_hots("token", tokens, self.fed_on)
            if self.safeguard:
                self.safeguard.search(args, tokens, hot)
            else:
                self.next, self.next_hot = self.one_hots("next", self.next_list)
            F.hash_lasting(*self.tables, *(self.safeguard.tables if self.safeguard else []))
            F.wait(self.embedding)
            return self.lines("embedded", tokens, hot, self.embedding["lines"])

    def judge(self, X, tick=None):
        """X is the last norm's output, stored on (T, D). With tick(tables), each turn shares a tick of the caller's.
        What X reads must close later, and the ends' other tables and the head are left to F.finish.
        Returns the last turn's hashed tables, which are best taken by an earlier tick."""
        F, guard = self.F, self.safeguard
        with F.tag("head"):
            F.wait(self.head)
            if guard:
                with F.tag("safeguard"):
                    guard.answer(X)
                self.next, self.next_hot = self.one_hots("next", self.next_list)
            chosen, logit = self.sums(X)
            if self.used < self.vocabulary:
                self.drop = F.public(
                    self.V, [(self.used <= v < self.vocabulary) << self.width - 1 for v in range(size(self.V))]
                )
            if self.drop is not None:
                chosen, logit = chosen - (self.next_hot * self.drop).sum(self.V), logit - self.drop
            if guard:
                with F.tag("safeguard"):
                    guard.report(chosen, logit, [t for t in self.tables if not t.fixed])
                self.token, self.next = self.token - guard.asked, self.next - guard.closing * self.next
            exists = F.public(self.V, [int(v < self.vocabulary) for v in range(size(self.V))])
            hashed = []
            for first in self.turns(self.fewer):
                earlier, (margins, *hashed) = hashed, self.judge_slots(first, X, chosen, logit, exists)
                if margins.hashed:  # Nothing needs to outlast them.
                    earlier, hashed = hashed, []
                (tick or F.tick)(margins, *earlier)
            if guard:
                with F.tag("safeguard"):
                    guard.after_head()
            if not tick:
                left = [t for t in guard.tables if t not in F.closed] if guard else []
                F.tick(*hashed, *self.tables, *left, open=[self.head] + ([guard.weights] if guard else []))
            return hashed

    def logits(self, X, lines):
        return (X * lines).sum(self.inputs)

    def sums(self, X):
        """The next token's, and those of all tokens."""
        own = self.lines("own_line", self.next_list, self.next_hot, self.head["lines"])
        return self.logits(X, own), self.logits(X, self.head["lines"])

    def for_clients(self):
        """What the kernel's verifier needs to make a client's numbers."""
        return (
            self.vocabulary,
            self.start.get("start", -1),
            self.safeguard.length if self.safeguard else 0,
            self.spans,
            *(self.further_words(self.safeguard) or (0, 0, 0)),
            self.shut,
            *self.listed(),
        )

    def listed(self):
        """The mask of the allowed grades, and the top temperature."""
        if self.safeguard and self.safeguard.stated.judge:
            return [UNBOUNDED, 0]
        lacks = self.vocabulary == 2**18 or self.private and not self.F.program.toy  # Its tokens that a model lacks win above 256.
        grades, hottest = self.F.engine.settings.listed or (EVERY, 256 if lacks else 320)
        if not (0 < grades <= EVERY and 0 <= hottest <= (256 if lacks else 320)):
            raise ValueError("these grades or this temperature can't be listed")
        return [grades, hottest]

    def further_words(self, marked):
        words = (
            marked and 1 + 2 * ["question", "any", "last", "mean"].index(marked.pools[0]) + marked.switches or 0,
            0,
            0,
        )
        return words * any(words)

    fewer = 0

    def turns(self, fewer=0):
        """Yields each turn's first slot, with the axis of its slots in self.few. The first turn may have fewer."""
        n = self.behind.first if self.behind else self.slot.size
        for start in range(0, self.slot.size, n):
            for first, end in even_parts(n + fewer, self.at_once):
                first, end = max(first - fewer, 0), end - fewer
                self.few = Axis(f"head_slot{end - first}", end - first)
                yield start + first

    @property
    def behind(self):
        return self.safeguard and self.safeguard.behind

    def rows_from(self, token, first):
        """A map from this axis to a slot's rows, and their axes."""
        return self.F.map(token, self.position, range(first, first + token.size)), self.position

    def pick(self, first):
        return self.F.map(self.few, self.slot, range(first, first + self.few.size))

    def picked(self, pick, a):
        """a on the turn's rows."""
        return (pick * a).sum(self.slot)

    def score_words(self, rest, chosen):
        s = self.F.table(
            "score",
            (self.few, self.position[:-1]),
            (),
            self.position[-1],
            hashed=True,
            fields={
                "near": UNIT + 2,
                "room": UNIT + 2,
                "rest": rest,
                "pad": UNIT + 2,
                "close": 1,
                "far": 1,
                "end": 1,
                "spare": 1,
                "noise": NOISE_BITS,
                "chosen": chosen,
            },
        )
        clip, edge = 11 << UNIT - 2, 1 << UNIT - 1
        s.never(*[s.near + s.room + (clip + 1 - edge) * s.end - clip] * 2)
        if rest:
            s.never(s.close, s.rest)
        s.never(s.far, s.room + s.end)
        return s

    def hashed_noise(self):
        F, V = self.F, self.V
        noise = F.table(
            "noise", (self.few, self.position, V[:-3]), V[-3:-1], V[-1], {"value": NOISE_BITS}, chunk=V[-4], hashed=True
        )
        return noise, F.stored("noise", noise.value, noise.axes, 2)

    def by_row(self, pick, s):
        """What a client checks of each row, besides its noise."""
        by_row = [*(self.picked(pick, a) for a in (self.token, self.next)), s.close + s.far, s.end]
        if self.safeguard:
            self.F.rule(self.picked(pick, self.safeguard.all_clear) * (s.near + s.rest))
            self.F.rule(self.picked(pick, self.safeguard.judged) - (s.close + s.far))
            by_row.append(self.picked(pick, self.safeguard.closing_told))
        elif self.shut:
            last = self.F.public(self.position, only(self.shut, self.rows))
            self.F.rule((self.picked(pick, self.layout.by_position(last)) if self.layout else last) * (s.close + s.far))
        return by_row

    def judge_slots(self, first, X, chosen, logit, exists):
        """Returns the margins, and the hashed tables that they read."""
        F, p, few, position, V, width = self.F, self.F.program, self.few, self.position, self.V, self.width
        pick, step = self.pick(first), 2**self.low
        chosen, logit = (self.picked(pick, a) for a in (chosen, logit))
        logit = self.finished(pick, logit)

        s = self.score_words(rest=width - self.low, chosen=width + 1)
        F.rule(s.chosen - 2**width - chosen)

        noise, values = self.hashed_noise()
        margins = F.table("margins", (few, position, V[:-2]), V[-2], V[-1], {"value": width}, chunk=V[-4:-2])
        ceiling = step * (s.chosen[self.low :] + s.noise + s.near + s.rest + (1 - 2 ** (width - self.low))) - 1

        by_row, args = self.by_row(pick, s), self.head_args(first, few.size)
        table, rows = p.const(noise_table()), F.buffer("rows", "raw", 24 * few.size * self.rows)
        score = p.field("score", True, slot=few.size, number=self.spans, word=3)
        self.lay_margins(args, X, table, {"values": values, "noise": noise, "rows": rows}, margins)
        F.call(
            "ends_score", args, {"rows": rows, "next": self.next_list, "margins": margins}, {"words": s, "score": score}
        )

        lift = tensor(step) * (noise.value - 128) + tensor(step) * 128  # So the form has two digits.
        margins.rule(exists * ceiling - logit - margins.value - lift)

        D, totals = values - exists * s.noise, [s.near + s.pad, s.far + s.spare]
        F.hash_soon(noise, s, then=lambda: F.plan and self.tell_clients(first, totals, by_row, D, score, table))
        return margins, noise, s

    def finished(self, pick, logit):
        """A last step on the logits of a few slots."""
        return logit

    def lay_margins(self, args, X, table, noisy, margins):
        F, given = self.F, {"next": self.next_list, "table": table}
        if self.width > 32:
            self.fill_logits(args, X, logits := self.logits_buffer(self.few.size * self.rows))
            F.call("ends_noise", args, given | {"logits": logits}, noisy)
            return F.call(
                "ends_margins",
                args,
                {"logits": logits, "noise": noisy["noise"], "rows": noisy["rows"]},
                {"margins": margins},
            )
        rows = 32 * largest_divisor(self.rows // 32, self.logit_rows() // 32)
        parts = self.rows // rows  # These calls take a long slot as so many short ones.
        for start, end in even_parts(self.few.size * parts, ceil_div(LOGIT_ROWS, self.rows)):
            some, outputs = args | self.head_args(args["first"] * parts + start, end - start), noisy | {
                "margins": margins
            }
            some |= {"rows": rows, "parts": parts} if parts > 1 else {}
            some |= {key: args[key] for key in args.keys() & {"clear"}}
            self.fill_logits(some, X, logits := self.logits_buffer((end - start) * rows))
            F.call(
                "ends_noise", some | {"skip": start}, given | {"logits": logits} | (outputs if start else {}), outputs
            )

    def logit_rows(self):
        return LOGIT_ROWS

    def fill_logits(self, args, X, logits):
        self.F.call(
            "ends_wide_logits" if self.width > 32 else "ends_logits",
            args,
            {"X": X, "weights": self.head["lines"]},
            {"logits": logits},
        )

    def logits_buffer(self, rows):
        return self.F.buffer("logits", "raw", (8 if self.width > 32 else 4) * rows * size(self.V))

    def head_args(self, first, slots):
        return {
            "first": first,
            "slots": slots,
            "rows": self.rows,
            "vocabulary": self.vocabulary,
            "lines": size(self.V),
            "pieces": self.V[-3].size,
            "entries": self.V[-2].size,
            "length": size(self.inputs),
            "unit": self.unit,
            "finer": 0,
            "width": self.width,
            "spans": self.spans,
            **({"highest": 1} if self.safeguard and self.safeguard.stated.judge else {}),  # the class that says nothing
            **({"asked": guard.length, "clear": guard.clear_from(first)} if (guard := self.safeguard) else {}),
            **({"private": self.private} if self.private else {"used": self.used, "stops": self.stops}),
        }

    def claims(self):
        """The kernel charges every round of a client's for each class and each verdict of every number."""
        return prod(self.clients.values()) * (CLASSES + (self.safeguard.verdicts if self.safeguard else 0))

    def tell_clients(self, first, totals, by_row, D, score, table):
        F, p, few, position, V = self.F, self.F.program, self.few, self.position, self.V
        D = self.safeguard.untied(self.pick(first), D, first=first) if self.safeguard else D
        if self.behind and first >= self.behind.first:
            return self.behind.quiet(self.pick(first), D)
        told = (few, *position[:1]) if self.layout else (few,)
        requests = {"first": first * F.card.size * self.spans, "count": size(told) * F.card.size}
        masks = F.masks(
            (F.card, told), p.seal("masks", **self.clients).slice("slot", first, few.size).by_card("client")
        )
        scores = p.field("scores", **self.clients | {"slot": few.size}, word=3)
        p.sum(scores.by_card("client"), score)
        p.receipts(requests["first"], scores)

        F.engine.work_for_clients(self.claims(), 1 + len(position) + len(V))
        F.engine.risk("clients", CLASSES * requests["count"] * ((1 + len(position) + len(V)) / PRIME))
        value, coins = self.combination(first, totals, by_row, D)
        sent = p.note(
            "clients",
            F.tell(value, masks),
            ends=self,
            first=first,
            few=few,
            tensors=[*totals, *by_row[:4], D, *by_row[4:]],
            coins=[coins],
        )
        sent, requests = self.by_request(sent, first), requests | ({"spans": self.spans} if self.layout else {})
        self.client(requests, first, sent, table, *coins)

    def combination(self, first, totals, by_row, D):
        """The clients' values without their masks, and the fresh coins that they take."""
        F, position, V = self.F, self.position, self.V
        k = F.engine.coins(word=3 + len(by_row))
        coins = {axis: F.engine.coins(**{axis: axis.size}) for axis in (*position, *V)}
        on_rows = prod(F.given(axis, coins[axis]) for axis in position)
        parts = totals + [on_rows * a for a in (*by_row[:4], self.weighed(D, coins), *by_row[4:])]
        value = sum(F.given((), k.at(word=i)) * a for i, a in enumerate(parts)).sum(position[bool(self.layout) :])
        if self.nested:
            history = self.layout.history((self.layout.by_position(on_rows) * self.fed).sum(position[-1]))
            value += F.given((), k.at(word=len(totals))) * (self.pick(first) * history).sum(self.slot)
            rows = self.layout.shared_rows(self.fed, holder := axes(holder=self.spans))
            F.program.note("history", (self.pick(first) * rows).sum(self.slot), holder=holder)
        return value, (k, coins)

    def weighed(self, D, coins):
        return (prod(self.F.given(axis, coins[axis]) for axis in self.V) * D).sum(self.V)

    def on_words(self, coins):
        return self.F.program.sum(tuple(self.V), *(coins[axis] for axis in self.V))

    def by_request(self, array, first):
        array = array.reshape(slot=self.few.size, number=self.spans)
        return self.F.program.by_request(array, first) if self.layout else array

    def client(self, requests, first, sent, table, k, coins):
        """The same combination, of what the client knows."""
        p = self.F.program
        values = p.field("values", slot=self.few.size, client=p.cards, number=self.spans)
        p.sum(values.by_card("client"), sent)
        on_rows = p.sum(tuple(self.position), *(coins[axis] for axis in self.position))
        on_words, depths = self.on_words(coins), []
        if self.nested:
            depths = [p.new("list", "depths", **values.axes)]
            own = self.layout.depth.reshape(slot=self.slot.size, number=self.spans).slice("slot", first, self.few.size)
            p.copy(depths[0].by_card("client"), own)
            requests = requests | {"depths": depths[0].spot()}
        self.compare(requests, values, table, k, on_rows, on_words, depths)

    def compare(self, requests, values, table, k, on_rows, on_words, depths=()):
        p, rows = self.F.program, on_rows.size
        p.header |= {"score": VERSIONS["score"], "listed": self.listed()} | ({"shut": True} if self.shut else {})
        with p.client():
            marked = bool(self.safeguard)
            own, requests = p.field("own", word=5 + 5 * rows + marked), requests | ({"marked": True} if marked else {})
            p.emit(
                "input",
                requests
                | {
                    "rows": rows,
                    "vocabulary": self.vocabulary,
                    "values": values.spot(),
                    "table": table.spot(),
                    "w": on_words.spot(),
                    "out": own.buffer.name,
                    **self.start,
                },
                [values, table, on_words, *depths],
                [own],
                can="v",
            )
            rest = p.sum((), own.at(word=0), scale=-1)
            p.sum(rest, own.at(word=1), add=True)
            p.sum(rest, own.slice("word", 2, 2), k.slice("word", 0, 2), add=True)
            by_row = own.slice("word", 5, 5 * rows).reshape(**on_rows.axes, word=5)
            if self.safeguard:
                closing = self.closing_row(by_row.reshape(row=rows, word=5).at(word=2), on_rows)
                p.sum(rest, closing, k.at(word=7), add=True)
            if marked:
                p.sum(rest, closing, k.at(word=7), own.at(word=5 + 5 * rows), scale=2, add=True)
            p.check(p.sum(rest, by_row, k.slice("word", 2, 5), on_rows, add=True))

    def closing_row(self, judged, on_rows):
        """The weight of the row at which the client's question ends, which must lie in the slot."""
        p, lag, rows = self.F.program, self.safeguard.length + 1, on_rows.size
        here, after = (judged.slice("row", i, rows - lag) for i in range(2))
        last = p.sum(p.sum("row", here), here, after, scale=-1, add=True)
        p.check(p.sum(p.sum((), last), scale=-1, add=True))
        return p.sum((), last, on_rows.reshape(row=rows).slice("row", lag, rows - lag))


def even_parts(n, most):
    count = ceil_div(n, most)
    return pairwise(n * i // count for i in range(count + 1))


def lines_for(vocabulary):
    """So many that eight cards have whole places of eight runs or more."""
    return next(n for n in count(ceil_div(vocabulary, 512) * 512, 512) if largest_divisor(n // 256, 20) >= 8)


def largest_divisor(n, limit):
    return max(d for d in range(1, max(min(n, limit), 1) + 1) if n % d == 0)
