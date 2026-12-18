# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""F itself for long requests: every key is weighed as in functions/ints/FUNCTION.md, in pieces that fit a card.

It takes the settings of functions.ints.cells with the word joined. Whole goes above Global and Spread, and Scores below them.
"""

from functools import cache
from itertools import count
from math import ceil, comb
from types import SimpleNamespace

import numpy as np

from functions.ints.rules import SCORE_BITS, TURNS, Llama, cell_rules, curve_rules, floor_fields
from functions.ints.settings import bits_for, curve_planes, curve_value, digits_for
from functions.planes.earlier import NO_PLAN
from functions.planes.long import BLOCK
from functions.planes.spread import PLANE_BYTES, Joint
from plan.function import axes
from plan.tensors import size

STORE_BYTES = 2  # of a score's code
PLACES, SUMS = 2**25, 800_000  # of the largest matrix, and what check sums take of them
BESIDE = 200, 70  # what other tables take for each row of a card: beside the first piece of earlier keys, and the second or last


def pairs_of(segments, within):
    """Each segment with each one before it, in runs of so many."""
    return (np.array(np.tril_indices(within, -1))[:, None] + np.arange(0, segments, within)[:, None]).reshape(2, -1)


def segment(settings):
    (keys,) = {layer.get("join", {}).get("keys", settings["chunk"]) for layer in settings["layers"]}
    return keys


class Whole:
    def __init__(self, *args, places=PLACES, **options):
        self.seen = {}  # what the line-up's text needs
        self.places = places
        super().__init__(*args, **options)

    def make_axes(self, slots, positions):
        self.WARMEST = 2764 * (self.settings["chunk"] == 8192)  # that behind 32 chunks, so that a shorter list moves no bound
        self.F.clamps = True  # A safeguard counts clamps, as for short requests.
        super().make_axes(slots, positions)
        self.F.program.header["config"]["warm_from"] = self.WARM_FROM

    @property
    def request(self):
        return self.F.card.size * self.F.program.header["config"]["positions"]

    @property
    def chunk(self):
        """The tables go by segments."""
        return min(segment(self.settings), self.request) if self.request > self.uncut else self.request

    @property
    def uncut(self):
        """The rows before this see one unit."""
        return self.settings["chunk"]

    @property
    def within(self):
        """the segments of a chunk"""
        return min(self.settings["chunk"], self.request) // self.chunk

    def cut_spans(self):
        keys, rows = self.chunk, 32 * self.span.size
        if self.request % (keys * self.within) or keys % BLOCK or rows % keys and keys % rows:
            raise ValueError("a request is whole chunks, and a card has whole segments or an equal part of one")
        sizes = dict(high=max(rows // keys, 1), in_chunk=min(rows, keys) // BLOCK, quarter0=2, quarter1=2)
        self.span = self.own_span = Joint(axes(**sizes))
        self.keyspan = Joint(axes(**{f"key_{name}": n for name, n in sizes.items()}))

    def reaches(self, i):
        return self.request > self.settings["chunk"] and not self.settings["layers"][i]["rotary"]

    def table(self, name, on, fields, **kind):
        t = Llama.table(self, name, on, fields, **kind)
        t.home = (self.piece,) * self.turned
        return t

    def project(self, stream, w, layer):
        if not layer["rotary"]:
            warm = self.settings["warmth"][0].bit_length() - 1
            assert self.settings["warmth"][0] == 1 << warm, "the first chunk's q isn't that of short requests"
            layer = layer | {"q": layer["q"] | {"shift": layer["q"]["shift"] + warm}}
        with self.side():  # The chain waits for all scores, and begins with the remaking of the features.
            self.earlier, self.due, self.tops = self.due, [[], [], [self.due[2].pop()]], []
            self.number, self.lasting, self.closing = int(self.name[len("layer") :]), list(stream.hashed), []
            self.far = {}
            self.heads = Llama.project(self, stream, w, layer)
        return self.heads

    def run(self, name, args, reads, writes):
        if name != "attend":
            return super().run(name, args, reads, writes)
        self.last_tables = args["tables"]
        Llama.run(self, name, args, reads, writes)

    def square_bytes(self, planes):
        """Those of a segment's queries with a segment's keys."""
        return size((self.slot, self.query, *self.H)) * self.chunk**2 * (PLANE_BYTES * planes + STORE_BYTES)

    @cache
    def own_ends(self, planes):
        """The first piece ticks beside other tables, and each other one alone."""
        n, each, (beside, _, alone, _) = self.request // self.chunk // self.within, self.square_bytes(planes) * self.within**2 / 2, self.rooms
        further = max(ceil((n * each - beside) / alone), 0)
        ends = np.ceil(np.cumsum([beside] + [alone] * further) / (beside + further * alone) * n).astype(int)
        return sorted(set(ends.clip(1, n).tolist()))

    @cache
    def earlier_plan(self, planes):
        """The pieces' ends in pairs of chunks, how many ticks precede the neurons' pass, and the tick of the own chunks."""
        skipped = comb(self.uncut // self.chunk, 2)
        n, each = comb(self.request // self.chunk, 2) - skipped, self.square_bytes(planes)
        if self.request <= self.settings["chunk"]:
            return NO_PLAN
        _, first, alone, last = self.rooms
        rows, square = size(self.T[1:]) // self.F.card.size, size((self.slot, *self.H)) * self.chunk**2 // 32
        square += square // 32  # for the copy of the piece before
        beside = [comb(self.within, 2) * (self.own_ends(planes)[0] - 1)] * (self.within > 1)  # It ticks with the own segments, as in other layers.
        for ahead in count(1):
            rooms = ([first, 0.94 * alone, 0.96 * alone, 0.98 * alone] + [alone] * ahead)[: ahead - 1]
            rooms = rooms[:-1] + [x - self.arriving for x in rooms[-1:]] + [last - (alone - first) * (ahead == 1)]
            others = [BESIDE[min(k, 1)] * rows * (k in (0, 1, ahead - 1)) for k in range(ahead)]
            fit = [min(int(x // each), (self.places - SUMS - y) // square) for x, y in zip(rooms, others)]
            if min(fit) < 1 and ahead > n:
                raise ValueError("a pair of chunks doesn't fit a tick: take fewer slots")
            if sum(fit := fit + beside) >= n:
                break
        ends = np.cumsum(fit) * n // sum(fit)
        return SimpleNamespace(pieces=[skipped + end for end in sorted(set(ends.tolist()) - {0})], ahead=ahead, own=ahead + 1)


class Scores:
    """A layer's attention: F on each chunk. A global layer also has it on each earlier chunk, and joins them all."""

    @cache
    def tiles(self, earlier, first, end, within):
        """For these chunks, or pairs of chunks."""
        F, n, (home, (high, *own)), (key_home, (key_high, *key_own)) = self.F, self.chunk // 32, self.span, self.keyspan
        parts = max(n // size(self.span[1]), 1)  # of a segment, on so many cards
        run, part, key_part, span, key_span = axes(
            **{f"{f'pairs{within}_' if earlier else 'chunks'}{first}_{end}": end - first},
            part_of_chunk=parts,
            key_part=parts,
            span_of_chunk=n,
            key_span_of_chunk=n,
        )
        chunks = pairs_of(self.span.size // n, within)[:, first:end] if earlier else [np.arange(first, end)] * 2
        where, keys = (
            F.map((run, x), to, (parts * chunk[:, None] + np.arange(parts)).ravel())
            for x, to, chunk in ((part, (home, high), chunks[0]), (key_part, (key_home, key_high), chunks[1]))
        )
        rows = (where * F.map(span, (part, own), range(n))).sum(part)
        if earlier:
            column = (keys * F.map(key_span, (key_part, key_own), range(n))).sum(key_part)
            return SimpleNamespace(
                tile=Joint((run, key_span, span)),
                on=(run, span),
                rows=rows,
                column=column,
                later=0,
                spread=lambda a: a,
                gathered=lambda a, *more: a.sum(key_span, *more),
            )
        row, column = np.tril_indices(n)
        entry = axes(near=len(row))
        later = F.public(entry, 1 * (row == column)) * F.public(
            (self.pos, self.key), np.triu(np.ones((32, 32), int), 1)
        )
        row, column = F.map(entry, span, row), (keys * F.map(entry, (key_part, key_own), column)).sum(key_part)
        return SimpleNamespace(
            tile=Joint((run, entry)),
            on=(run, span),
            rows=rows,
            column=column,
            later=later,
            spread=lambda a: (row * a).sum(span),
            gathered=lambda a, *more: (row * a).sum(entry, *more),
        )

    @cache
    def first_tiles(self):
        """For the rows that see one unit."""
        F, (row, column) = self.F, np.tril_indices(n := self.uncut // 32)
        span, key_span, entry = axes(first_span=n, first_key_span=n, first_near=len(row))
        later = F.public(entry, 1 * (row == column)) * F.public(
            (self.pos, self.key), np.triu(np.ones((32, 32), int), 1)
        )
        row = F.map(entry, span, row)
        return SimpleNamespace(
            tile=entry,
            on=(span,),
            rows=F.map(span, self.span, range(n)),
            column=(F.map(entry, key_span, column) * F.map(key_span, self.keyspan, range(n))).sum(key_span),
            later=later,
            spread=lambda a: (row * a).sum(span),
            gathered=lambda a, *more: (row * a).sum(entry, *more),
        )

    def weights_under(self, name, tiles, heads, top, placed, bound, apart=0):
        """The table of these tiles' scores under this top. Returns the sums by row, and what the call takes.
        With apart, a mark counts so much, and a key within an octave of the top counts 1."""
        F, key, later, (exp, ceiling, _, most) = self.F, self.key, tiles.later, placed
        k, v = ((tiles.column * a.at({self.span: self.keyspan, self.pos: key})).sum(self.keyspan) for a in (heads.k, heads.v))
        t, on = self.score_table(f"{name}/scores", tiles.tile, exp["fields"], 0)
        cells, own = "units" in exp, not isinstance(later, int)
        gap, (coarse, fine) = (cell_rules if cells else curve_rules)(t, exp)
        scores = (tiles.spread((tiles.rows * heads.q).sum(self.span)) * k).sum(self.pair, self.C)
        if own:
            top = tiles.spread(top - ceiling)
            t.rule(ceiling + top - later * top - scores - gap)
        else:
            t.rule(top - scores - gap)

        def store(role, a, digits):
            return F.stored(f"{name}/{role}", a, on, digits)

        if cells:
            own and t.rule(t.gap[exp["fields"]["gap"] - 1] - later)
            mark, starts = t.top, np.arange(len(exp["units"])) << exp["cell"]
        else:
            window = 1 << exp["fields"]["low"]
            t.never(t.below, window - 1 - t.low)
            own and t.rule(t.over[bits_for(2 * bound // window | 1)] - later)
            mark, starts = t.below, window // 8 * np.arange(8)
        direct = apart or cells and F.plan and 2**62 >= F.engine.settings.slopes
        writes = {"scores": t, "coarse": store("coarse", coarse, 2), "fine": store("fine", fine, 2)}
        writes |= {} if direct else {"at_top": (mark := store("at_top", mark, 1))}
        P = writes["P"] = store("P", writes["coarse"] * writes["fine"], digits_for(most))
        steps = curve_value(exp["forms"][0], curve_planes(exp, 1 + starts)).tolist()
        writes["codes"] = F.program.codes(
            f"{name}/codes",
            list(dict.fromkeys(steps)) if cells else steps,
            step=writes["coarse"].array,
            factor=writes["fine"].array,
            product=P.array,
            **{} if direct else {"mark": mark.array},
        )
        if apart:
            mark = apart * mark + t.code[exp["fields"]["code"] - 1]
        args = {"exp": exp, "bound": bound, "chunk": self.chunk, "far": self.far} | ({"ceiling": ceiling} if own else {})
        return *(tiles.gathered(a, key) for a in (mark, P, P * v)), args | {"tables": {"scores": self.layouts.pop(t)}}, writes

    def add_piece(self, own, ends, heads, placed, bound, row):
        """Adds these tiles to the row's sums. Returns the steps that lay and close their tables."""
        F, pos, name, earlier = self.F, self.pos, f"{self.name}/{own}", "pairs" in ends
        row.laid.append(ends)
        first, reads = own == "first", {"q": heads.q, "k": heads.k, "row_top": heads.row_top}
        tiles = self.first_tiles() if first else self.tiles(earlier, *[*ends.values()][0], earlier and row.args["within"])
        row_top, to_rows = (tiles.rows * heads.row_top).sum(self.span), lambda a: (tiles.rows * a).sum(tiles.on)
        if first or not row.join:
            marks, total, mix, args, writes = self.weights_under(name, tiles, heads, row_top, placed, bound)
            G = row.join["weights"][0] if first else 1
            row.marks += to_rows(marks)
            row.total += G * to_rows(total)
            row.mix += G * to_rows(mix)
            return [lambda: self.run("scores", args | ends, reads, writes), writes["scores"]]

        def store(role, a, digits, on=(self.query, self.H, pos)):
            return F.stored(f"{name}/{role}", a, (F.card, self.slot, tiles.on, on), digits)

        (exp, _, _, most), weights, place = placed, row.join["weights"], (self.slot, tiles.on, self.H)
        octave, last, keys = exp["cell"] + 1, exp["fields"]["code"] - 1, bits_for(self.chunk)
        assert [code >> last for code, _ in exp["units"]] == [1, 1] + [0] * (len(exp["units"]) - 2), "no plane marks an octave"
        fields = {"hot": len(weights), "dead": 1, "over": bits_for(2 * bound >> octave), "tops": keys, "more": keys - 1}
        t = self.plain_table(f"{own}/tops", place, self.query, pos, fields, self.slot, True, size(self.H))
        hot = [t.hot[i] for i in range(len(weights))]
        t.never(t.tops, 1 - hot[0])
        t.never(t.over, 1 - t.dead)
        F.rule(sum(hot) + t.dead - 1)
        steps = sum(i * x for i, x in enumerate(hot)) + len(weights) * t.dead + t.over
        top, G = store("top", row_top - (1 << octave) * steps, 5), sum(G * x for G, x in zip(weights, hot))
        marks, total, mix, args, writes = self.weights_under(name, tiles, heads, top, placed, bound, 1 << keys)
        F.rule(marks - ((1 << keys) * t.tops + 1 + t.more))
        writes |= {
            "total": store("total", total, digits_for(self.chunk * most)),
            "mix": store("mix", mix, digits_for(self.chunk * most * heads.peak), (pos, self.Q)),
        }
        row.marks += to_rows(t.tops)
        row.total += to_rows(G * writes["total"])
        row.mix += to_rows(G * writes["mix"])
        row.writes |= {f"tops{len(row.args['pieces'])}": t, f"top{len(row.args['pieces'])}": top}
        row.args["pieces"].append(ends)
        reads = {"q": heads.q, "k": heads.k, "v": heads.v, "top": top}
        return [lambda: self.run("scores", args | ends | {"join": row.join, "within": row.args["within"]}, reads, writes), writes["scores"], t]

    def attend(self, heads, layer):
        F, chunk, positions, bound, H = self.F, self.chunk, 32 * self.span.size, heads.bound, (self.query, *self.H)
        assert "boost" not in layer["q"]
        if bound >> SCORE_BITS:
            raise ValueError(f"{self.name}: a score could pass 2^{SCORE_BITS}")
        exp, ceiling, least, most = own = self.place_exp(layer["exp"], bound)
        join, coarser, ties, largest = None, 1, chunk, chunk * most
        sure, args = largest, {}
        seen = positions if (reaches := self.reaches(self.number)) else self.within * chunk
        if seen > chunk:
            join, o = layer["join"], layer["o"]
            assert "units" in exp, "chunks are joined under a curve in cells"
            finer, more, G = join["finer"], join["finer"] + join["live"], 1 << join["live"]
            t = np.arange(positions)
            coarser = F.public((self.span, self.pos), np.where((t < self.uncut) | (t % seen < chunk), 1 << finer, 1))
            join = {"weights": [G >> e for e in range(join["live"] + 1)]} | join
            assert join["weights"][0] == G == max(join["weights"]), "the first segment's o isn't that of short requests"
            least, ties, largest = G * least, seen, seen * most * G
            sure = max(max(chunk, self.uncut) * most << more, largest)
            layer = layer | {"o": o | {"scale": [x << more for x in o["scale"]], "shift": o["shift"] + more}}
            args = {"join": join, "pieces": [], "from": self.uncut}
        scale = layer["o"]["scale"]
        assert min(scale) >= sure, f"{self.name}: m could be 0"
        if self.settings["chunk"] == TURNS and min(scale) * most * (join or {"weights": [1]})["weights"][0] < 18 * sure * least:
            raise ValueError(f"{self.name}: m is too coarse for flat rows of this length")
        floor = floor_fields(2 * max(scale) + least, 2 * least, 2 * sure)
        words = self.table("heads", H, {"top": bits_for(2 * bound), "ties": bits_for(ties - 1)} | floor, words=True)
        heads.row_top = self.stored("row_top", words.top - bound, (self.query, self.H), 5)
        self.lasting.append(words)
        row = SimpleNamespace(
            laid=[],
            marks=0,
            total=0,
            mix=0,
            join=join,
            coarser=coarser,
            largest=largest,
            words=words,
            args=args
            | {"whole": 1, "exp": exp, "bound": bound, "ceiling": ceiling, "chunk": chunk, "within": seen // chunk}
            | {"global": int(seen > chunk), "far": self.far},
            reads={"q": heads.q, "k": heads.k, "v": heads.v},
            writes={"heads": words, "row_top": heads.row_top},
        )

        ends, n, other = self.own_ends(self.planes), self.within, self.place_exp(layer["exp"], bound, False)
        begin = int("from" in args)  # The first chunk then has a piece of its own.
        if begin:
            lay, row.scores = self.add_piece("first", {"chunk": self.uncut, "own": [0, 1]}, heads, own, bound, row)
            self.queue([], [lay])
            ends = [end for end in ends if end > begin]
        for i, (first, end) in enumerate(zip([begin] + ends, ends)):
            lay, t, *tops = self.add_piece(f"own{i}", {"own": [n * first, n * end]}, heads, own, bound, row)
            steps = [lay, t] if i or begin else [lay]
            if n > 1 and not reaches:
                *more, last = self.add_piece(
                    f"inner{i}", {"pairs": [comb(n, 2) * first, comb(n, 2) * end]}, heads, other, bound, row
                )
                steps, tops = steps + more, tops + [last]
            self.queue([], [steps] if i else steps)
            self.hash(*tops)
            self.tops += [(self.name, x) for x in tops]
            row.scores = getattr(row, "scores", t)
        plan = self.earlier_plan(self.planes)
        self.crowded, plan = plan.ahead, plan if reaches else NO_PLAN
        pairs = list(plan.pieces) if reaches else [comb(n, 2) * end for end in ends] * (n > 1)
        self.seen[self.name] = SimpleNamespace(bound=bound, ceiling=ceiling, own=[n * end for end in ends], pairs=pairs)
        self.shelve(
            plan,
            [
                (steps, tops)
                for i, piece in enumerate(zip([begin * comb(n, 2)] + plan.pieces, plan.pieces))
                for *steps, tops in [self.add_piece(f"earlier{i}", {"pairs": list(piece)}, heads, other, bound, row)]
            ],
        )
        self.check_cover(row, begin * n, seen // chunk)
        return self.average(heads, layer, row, sure)

    def check_cover(self, row, begin, within):
        """From this segment on, each one meets itself and each earlier one of its run in just one piece."""
        segments, met = self.request // self.chunk, []
        for ends in row.laid:
            if "pairs" in ends:
                met += map(tuple, pairs_of(segments, within)[:, slice(*ends["pairs"])].T.tolist())
            elif "chunk" not in ends:
                met += ((c, c) for c in range(*ends["own"]))
        assert sorted(met) == [(c, b) for c in range(begin, segments) for b in range(c - c % within, c + 1)]
        assert sum("chunk" in ends for ends in row.laid) == bool(begin), "the pieces don't cover each key once"
