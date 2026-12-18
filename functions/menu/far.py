# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Requests of several chunks: the rule "Past a chunk" of functions/ints/FUNCTION.md as kinds of the menu.

A row's own chunk is one segment. A far layer also sees each earlier chunk, in pieces of two segments (deal.py).
The words of a segment and their rules are those of functions/planes/whole.py.
"""

from functools import partial
from types import SimpleNamespace

import numpy as np

from functions.ints.rules import SCORE_BITS, Llama, cell_rules, floor_fields
from functions.ints.settings import bits_for, curve_planes, curve_value, digits_for
from functions.ints.small import REPEATED
from functions.menu.integer import Integer
from plan.folds import substitute
from plan.tensors import size


def fields(weights, over, bits):
    """Those of a segment's words. 'bits' are those of its number of keys."""
    return {"hot": len(weights), "dead": 1, "over": over, "tops": bits, "more": bits - 1}


def step_of(exp):
    """A step of a placed curve is 2^a, and halves a weight b times."""
    return (exp["cell"] + 1, 1) if "units" in exp else (exp["fields"]["low"] - 3, 2)


def segment(F, t, weights, rule=None, seen=1):
    """Returns by how many steps the segment's top is lowered, and its weight. All words are 0 if the row doesn't see it."""
    hot = [t.hot[i] for i in range(len(weights))]
    t.never(t.tops, 1 - hot[0])
    t.never(t.over, 1 - t.dead)
    (rule or F.rule)(sum(hot) + t.dead - seen)
    return sum(i * x for i, x in enumerate(hot)) + len(weights) * t.dead + t.over, sum(G * x for G, x in zip(weights, hot))


def marked(F, t, marks, bits, seen=1):
    """A key at the top counts 2^bits, and one within a step of it 1."""
    F.rule(marks - ((1 << bits) * t.tops + t.more + seen))


def meet(mix, totals):
    """The claims on the joined mix become one, and the rule on the totals takes its point. So a piece's weights get like claims."""
    mix.gathers = True
    for a in totals:
        a.after = mix


def gathered(m, piece, k, v, K, name=None):
    """Copies of the keys and values of the piece's two segments, on (card, slot, fold, key, K)."""
    F, deal, name = m.F, m.menu.deal, name or m.name
    reads, args = {"in_k": k, "in_v": v}, {"piece": piece, "slots": m.slot.size}
    on = F.card, m.slot, deal.tile[1], m.key, K
    writes = {
        role[3:]: F.stored(
            f"{name}/far{piece}/{role[3:]}", deal.keys(piece, a.at({m.pos: m.key})), on, a.array.buffer.digits
        )
        for role, a in reads.items()
    }
    for a in writes.values():  # Drawn places can't steer what lies on other cards, so claims are merged first.
        a.onward = lambda claim: substitute(claim, 0)
    F.call("menu_gather", args, reads, writes)
    again = lambda: F.program.call("menu_gather", args, F.arrays(reads), F.arrays(writes))
    m.menu.remade.append(SimpleNamespace(unpack=again))
    return writes["k"], writes["v"]


class Pool:
    """The far tables of a group of layers. Those of one piece tick together, after the group's last layer."""

    def __init__(self):
        self.groups = [{}]  # The last is still filling.

    def add(self, i, piece, table):
        self.groups[-1].setdefault(piece, []).append(table)

    def close(self):
        self.groups.append({})

    def tables(self, end=None):
        return {t for group in self.groups[:end] for own in group.values() for t in own}

    def due(self, read):
        """The first full group's pieces, if no table that is still to tick reads them."""
        if not self.groups[1:] or not read.isdisjoint(self.tables(1)):
            return []
        return [own for _, own in sorted(self.groups.pop(0).items())]


class Joining:
    """It goes above Integer or Broad. 'far' is the view that has the earlier chunks, if there is one."""

    def own_axes(self):
        super().own_axes()
        self.deal, self.joins = self.menu.deal, self.menu.settings["join"]
        self.first, self.not_first = self.deal.first, self.deal.not_first
        self.further = self.joins["live"] + self.joins["finer"]

    def limit(self, name, value=0):
        """The class's limits are those of one chunk."""
        if name == "mix":
            return value
        more = {"heads/m": self.joins["finer"], "heads/rest": self.further, "heads/room": self.further}.get(name, 0)
        return super().limit(name, value - more) + more

    def fitted(self, name, data, on=()):
        if name != "o":
            return super().fitted(name, data, on)
        return (1 << self.further) * super().fitted(name, [x >> self.further for x in data], on)

    def call(self, name, args, reads, writes):
        args = args | (self.numbers if name == "project" else {})
        if name == "attend":
            meet(writes["mix"], self.totals)
        super().call("joined" if name == "attend" else name, args, reads, writes)

    def store(self, name, a, on, digits):
        return Llama.stored(self, name, a, on, digits)

    def attend(self, heads, layer):
        deal, far, H, o = self.deal, self.far, (self.query, *self.H), layer["o"]
        bound, chunk, finer, G = self.bound("score", heads.bound), size(self.position), self.joins["finer"], 1 << self.joins["live"]
        if bound >> SCORE_BITS:
            raise ValueError(f"{self.name}: a score could pass 2^{SCORE_BITS}")
        exp, _, least, most = self.place_exp(layer["exp"], bound)
        assert deal.n <= 1 << finer and min(o["scale"]) >= chunk * most, f"{self.name}: m could be 0"
        layer = layer | {"o": o | {"scale": [x << self.further for x in o["scale"]], "shift": o["shift"] + self.further}}
        sure = chunk * most << self.further
        floor = floor_fields(2 * max(layer["o"]["scale"]) + G * least, 2 * G * least, 2 * sure)
        words = self.table("heads", H, {"top": bits_for(2 * bound), "ties": bits_for(deal.n * chunk - 1)} | floor, words=True)
        heads.row_top = self.store("row_top", words.top - bound, H, 5)
        args = {"bound": bound, "boost": layer["q"].get("boost", 1)}
        args |= {"own": heads.bound} if heads.bound < 2**31 <= bound else {}
        less = (
            ((1 << finer) - 1) * deal.several(far.switch() if far else 0)
            if deal.seg
            else ((1 << finer) - 1) * far.switch() * deal.late if far else None
        )
        row = SimpleNamespace(
            marks=0,
            total=0,
            mix=0,
            coarser=1 << finer if less is None else ((1 << finer) - less).as_written(),  # The constant is meant on all slots.
            on=words.axes,
            largest=deal.n * chunk * most * G,
            words=words,
            args=args | {"exp": exp},
            reads={"q": heads.q, "k": heads.k, "v": heads.v},
            writes={"heads": words, "row_top": heads.row_top},
        )
        self.totals = []
        steps = [self.add_piece(m, piece, heads, layer, args, row) for m, piece in [(self, -1), *((far, l) for l in range(deal.pieces) if far)]]
        o = self.average(heads, layer, row, sure)
        self.peak = o.peak
        for step in steps:
            self.lay_late(step)
        return o

    def curve(self, t, exp, bound, near):
        """Its rules. Returns the gap, both factors, the marks at the top, within a step of it and on later keys, and the first factor's values."""
        gap, (coarse, fine) = cell_rules(t, exp)
        last, starts = exp["fields"]["code"] - 1, np.arange(len(exp["units"])) << exp["cell"]
        assert [code >> last for code, _ in exp["units"]] == [1, 1] + [0] * (len(exp["units"]) - 2), "no plane marks an octave"
        levels = list(dict.fromkeys(curve_value(exp["forms"][0], curve_planes(exp, 1 + starts)).tolist()))
        return gap, coarse, fine, t.top, t.code[last], t.gap[exp["fields"]["gap"] - 1], levels

    def far_scores(self, piece, products, layer):
        return self.scores(products, layer)

    def piece_args(self):
        return {}

    def add_piece(self, m, piece, heads, layer, args, row):
        """Adds the own chunk (-1) or two earlier segments to the row's sums. Returns the step that lays the scores."""
        F, deal, near, bound, H = self.F, self.deal, piece < 0, args["bound"], (self.query, *self.H)
        span, key, name = self.span, self.key, "near" if near else f"far{piece}"
        exp, ceiling, _, most = self.place_exp(layer["exp"], bound, near)
        octave, fall = step_of(exp)
        weights = [1 << e for e in range(self.joins["live"], -1, -fall)]
        seg, seen = (deal.seg, deal.seen) if near and deal.seg else ((), 1)
        H, Q = (seg, H), (seg, self.Q)
        tops = m.table(f"{name}/tops", H, fields(weights, bits_for(2 * bound >> octave), deal.bits), words=True)
        steps, G = segment(F, tops, weights, seen=seen)
        asked, to_rows = (
            (lambda a: a, lambda a: a.sum(seg) if seg else a)
            if near
            else (partial(deal.asked, piece), partial(deal.to_rows, piece))
        )
        top = m.store(f"{name}/top", asked(heads.row_top) - (1 << octave) * steps, H, 5)

        beside = self.name if near else f"{self.name}/{name}"
        t, on = m.score_table(f"{beside}/scores", self.tile if near else deal.tile, exp["fields"], 0)
        gap, coarse, fine, at_top, within, later, levels = self.curve(t, exp, bound, near)
        if near:
            k, v = heads.k, heads.v
            keys, values = (a.at({span: self.keyspan, self.pos: key}) for a in (k, v))
            scores = self.scores((self.triangle * heads.q * keys).sum(span, self.keyspan, self.pair, self.C), layer)
            parted = self.triangle * deal.part if seg else self.triangle
            under = (parted * top).sum(span, self.keyspan, seg) if seg else (self.tile_row * top).sum(span)
            t.rule(under - self.later * under - scores - (gap - ceiling * later))  # So no constant waits for the draw.
            t.rule(later - self.later)
            row.scores = t
        else:
            rows, fold = deal.tile
            k, v = gathered(m, piece, heads.k, heads.v, self.K)
            scores = self.far_scores(piece, (asked(heads.q).at({span: rows}) * k).sum(self.pair, self.C), layer)
            t.rule(top.at({span: rows}) - scores - gap)
            row.reads |= {f"k{piece}": k, f"v{piece}": v}
            self.menu.pool.add(self.name, piece, t)
        coarse, fine = (F.stored(f"{beside}/{role}", a, on, 2) for role, a in (("coarse", coarse), ("fine", fine)))
        P = F.stored(f"{beside}/P", coarse * fine, on, digits_for(most))
        codes = F.program.codes(f"{beside}/codes", levels, step=coarse.array, factor=fine.array, product=P.array)
        marks = (1 << deal.bits) * at_top + within
        if near:
            marks = (parted * marks).sum(self.tile, self.keyspan, key) if seg else (self.tile_row * marks).sum(self.tile, key)
            total, mix = ((parted * a).sum(self.tile, self.keyspan, key) for a in (P, P * values))
        else:
            marks, total, mix = (a.sum(fold, key).at({rows: span}) for a in (marks, P, P * v))
        marked(F, tops, marks, deal.bits, seen)
        keys = size(self.position)
        total = m.store(f"{name}/total", total, H, digits_for(keys * most))
        mix = m.store(f"{name}/mix", mix, Q, digits_for(keys * most * heads.peak))
        self.totals.append(total)
        row.marks += to_rows(tops.tops)
        row.total += to_rows(G * total)
        row.mix += to_rows(G * mix)
        row.writes |= {"near_tops": tops, "near_top": top} if near else {f"tops{piece}": tops, f"top{piece}": top}
        args = args | {"which": piece, "piece": piece, "exp": exp} | self.piece_args() | ({"ceiling": ceiling} if near else {})
        row.args |= {"ceiling": ceiling} if near else {}
        writes = {"scores": t, "coarse": coarse, "fine": fine, "P": P, "codes": codes, "total": total, "mix": mix}
        return lambda: m.call("piece", args, {"q": heads.q, "k": k, "v": v, "top": top}, writes)


class Reaching(Joining, Integer):
    def run(self, name, args, reads, writes):
        """q, k and v wait for the far ticks. The late call's sums can give them again."""
        super().run(name, args, reads, writes)
        if name == "output":
            self.F.program.repeatable(REPEATED[name][0], [writes["out"].array])
        if name == "project" and "q_sum" in writes:
            call, args, sums, _ = self.F.calls[-1]
            values = self.F.arrays({x: writes[x] for x in "qkv"})
            self.menu.remade.append(SimpleNamespace(unpack=lambda: self.F.program.call(call, args, sums, values)))

    # Late queries are scaled.

    def warmth(self):
        """It goes by the chunk of position + 1."""
        warm, deal, heat = self.warm(), self.deal, self.deal.heat
        if self.is_open:
            warm = self.menu.shown(warm.name, self.F.public(heat, self.settings["warmth"]), heat, warm.limits)
        return deal.not_last * (deal.number * warm).sum(heat) + deal.last * (deal.next * warm).sum(heat)

    def project(self, stream, w, layer):
        turns, (cos, sin) = self.fitted("turns", int(layer["rotary"])), map(self.menu.in_slot, self.tables_of_angles)
        (most, bits), q, self.warmed = self.heat("q", layer), layer["q"], 1 if layer["rotary"] else self.warmth()
        self.turns = {
            "q": ((1 << bits) * turns * cos + (0 if self.is_open else (1 - turns) * self.warmth()), (1 << bits) * turns * sin),
            "k": (turns * cos + (1 - turns), turns * sin),
        }
        self.numbers = {"q": q | {"shift": q["shift"] + bits}}
        bounds = {key: [x * most for x in q[key]] for key in q.keys() & {"scale", "reach"}}
        return Llama.project(self, stream, w, layer | {"q": self.numbers["q"] | bounds})

    def head_factor(self, name, sums, reach):
        self.turn = self.turns[name]
        return 1, reach

    def largest_entry(self, layer, name, pair, most):
        return pair if layer["rotary"] else (max(layer[name]["scale"]) * most >> layer[name]["shift"]) + 2

    def scaled(self, name, turned, sums, scale, on):
        if name == "q":
            turned, scale = self.warmed * turned, self.numbers["q"]["scale"]
        return super().scaled(name, turned, sums, scale, on)
