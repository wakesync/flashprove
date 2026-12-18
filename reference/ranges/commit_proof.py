# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The ranges that commit proofs show (spec/semantics/class.md and int_*.md). Words are read anew, so m gives sizes, choices and public fields."""

import os
import re
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from math import isqrt, prod

import numpy as np

from reference import int_general, int_hybrid
from reference.held import parts
from reference.int_transformer import C, log_position
from reference.ranges import Facts

LINES = 1024  # at a time
TURN, SPAN, LEAST, SLACK, REACH, WARMEST, WIDEST = 46, 31, 9, 16, [2**19, 2**10, 2**26], 2764, 8192
OF_MODEL = dict(gain=7, wide=8, half_root=7, turn=14, head_cap=44, warm=12, heats=1, start_epsilon=69, group_epsilon=33, start_count=14, group_count=14)
held = lambda digits: 127 * (256**digits - 1) // 255
rounded = lambda a, k: [x + (1 << k - 1) >> k for x in a]
times = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
length = lambda norm, b: norm["target"] >> norm["shift"] + b


def squares(x):
    """Of each line. Entries have at most 32 bits."""
    high, low = divmod(x, 2**16)
    return sum((a * b).sum(-1).astype(object) << k for a, b, k in ((high, high, 32), (high, low, 17), (low, low, 0)))


class Member(Facts):
    def __init__(self, family, m, opening):
        super().__init__()
        self.family, self.width, self.m, self.opening = family, m["d_model"], m, opening
        self.long = [x for layer in m["layers"] for p in layer if "chunk" in (x := p.get("softmax", ()))]
        self.rows = self.long[0]["chunk"] if self.long else -(-m["context"] // 32) * 32
        self.wide, self.half_root = (opening.word("model/" + x) for x in ("wide", "half_root"))

    def live(self, name):
        return self.opening.live(name) if "mask/" + name in self.opening.words else 1

    def typed(self, name, x):
        key, bits = name.rpartition("/")[2].removeprefix("routed_"), C["word_bits"]
        n = bits.get(name.rpartition("/")[2]) or bits.get(key) or bits.get(key[:-4]) or bits["other"]
        n = OF_MODEL.get(key, n) if name.startswith("model/") else n
        offset = key.endswith(("cos", "sin", "silu")) << n - 1
        self.holds(f"the type of {name}", (x + offset) >> n == 0)

    def word(self, name, *live, shape=None):
        x = self.opening.word(path := name if "/" in name else f"{self.at}{name}")
        self.typed(path.replace(self.at, "") if "/" not in name else path, x := np.array(x, object))
        x = x if shape is None else x.reshape(shape)
        return x[tuple(map(slice, live))] if live else x if x.ndim else int(x)

    def runs(self, key, digits, count, width):
        for i in range(0, count, LINES):
            yield self.opening.lines(self.at + key if "/" not in key else key, digits, width, range(i, min(i + LINES, count)))

    def within(self, key, form, count, width):
        """Yields the lines."""
        bits = form["width"]
        for x in self.runs(key, (bits + 7) // 8, count, width):
            self.holds(f"the type of {key}", (x + 2 ** (bits - 1)) >> bits == 0)
            yield x

    def masks(self):
        for name in (x for x in self.opening.names() if x.startswith("mask/")):
            x = np.asarray(self.opening.words[name])
            self.holds(name, (x == (np.arange(len(x)) < x.sum())).all())
        on = lambda x: f"mask/{x}" in self.opening.words and self.live(x)
        self.holds("one family", sum(on(f"start/{x}/family") for x in ("ints", "super", "wide")) == 1)
        self.holds("the head's bytes", self.live("head_byte") == (3 if self.family == "super" else 1))
        blocks = [on(f"layer{i}/{self.family}/{'layer' if self.family == 'super' else 'block'}") for i in range(self.m["depth"])]
        self.holds("layers", blocks[0] == 1 and blocks == sorted(blocks, reverse=True))
        self.holds("sizes", self.width > 0)
        for name in self.opening.names():
            if re.fullmatch(rf"model/\w+|(model|start|layer\d+)/{self.family}/\w+(/low)?", name):
                self.word(name.removesuffix("/low"))

    def ends(self, squared, features=1):
        """'squared' is the page's length of the head's input, over 4096."""
        lines, form, head, word = self.m["vocab"], self.m["embedding"]["weights"], self.m["head"], self.word
        self.holds("wide", word("model/wide") ** 2 >= self.width and 4 * (word("model/half_root") + 1) ** 2 > self.width)
        for x in self.runs("embedding/lines", 3, lines, self.width):
            self.holds("embedding", (form["low"] <= x) & (x <= form["high"]))
        unused, cap = self.opening.lines("head/unused", 1, lines)[0], word("model/head_cap")
        self.holds("unused", ((unused == 0) | (unused == 1)).all() and unused[0] == 0)
        digits = self.opening.digits("head/lines", lines * features * self.width)
        for i, x in enumerate(self.runs("head/lines", digits, lines, features * self.width)):
            self.holds("the type of head", (x + 2**14) >> 15 == 0)
            self.holds("head_cap", squares(x) <= cap * (1 - unused[i * LINES :][: len(x)]).astype(object))
        self.holds("most_logit", word("model/gain") ** 2 * cap * squared <= 4096 * head["max_logit"] ** 2)

    def angles(self, tables):
        """Returns the squared lengths of the rows' entries."""
        turn, span, rows = TURN, SPAN, self.rows
        pair = lambda name, n: [self.word(f"model/{self.family}/{name}{x}", shape=(tables, n, -1)) for x in ("cos", "sin")]
        B, step, A, table = pair("within_", 32), pair("step_", 1), pair("span_", rows // 32), pair("", rows)
        at = lambda x, first, end=None: [y[:, first:end] for y in x]
        b, z, same = B[0][:, :1], at(B, 1, 2), lambda x, y: (x[0] == y[0]).all() and (x[1] == y[1]).all()
        self.holds("B_0", ((b == 0) | (b == 2**turn)).all() and not B[1][:, 0].any())
        self.holds("A_0", not A[1][:, 0].any() and (2 ** (turn - span - LEAST) * A[0][:, :1] >= b).all())
        self.holds("z", (-(2**48) <= z[0] ** 2 + z[1] ** 2 - b * b) & (z[0] ** 2 + z[1] ** 2 - b * b < 2**48))
        self.holds("B", same(rounded(times(at(B, 0, 31), z), turn), at(B, 1)) and same(rounded(times(at(B, 31), z), turn), step))
        self.holds("A", same(rounded(times(at(A, 0, -1), step), turn), at(A, 1)))
        rows = rounded(times([x[:, :, None] for x in A], [x[:, None] for x in B]), turn + span)
        self.holds("the table", same([x.reshape(table[0].shape) for x in rows], table))
        return table[0] ** 2 + table[1] ** 2

    def norm(self, name, norm, most):
        limit = self.limits["first" if self.at.startswith("start") else name].get
        eps, G = self.word(name + "_eps"), 2 ** limit("root") - 1
        self.holds(name + "_eps", (norm["target"] >> limit("m")) ** 2 <= eps)
        if name == "outer":
            self.holds("longest", (longest := self.word("longest")) <= G)
            self.holds("gain", self.word("gain") * longest < 2 ** limit("over") - 1 << 32)
            G = longest
        self.holds(name + " length", most**2 + eps < G**2)
        return G

    def room(self, norm, code):
        return (length(norm, 3) + self.half_root + 2) ** 2 + self.width * C["codes"][code]["strays"]

    def short(self, key, code, count, cap):
        """Returns Y Y' for each head of q and k. Doubles are exact here."""
        code = C["codes"][code]
        gauge = np.array([[x[-1] for x in code["coefs"][0]], *(64 * np.array(code["across"]))], float)

        def group(i):
            [x] = self.opening.planes(self.at + key, 1, len(gauge) * self.width, range(i, i + 128))
            y = (gauge @ x.reshape(128, len(gauge), -1)).reshape(128, -1)
            return np.einsum("ij,ij->i", y, y).max(), y @ y.T if key in "qk" else None

        with ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
            longest, grams = zip(*pool.map(group, range(0, count, 128)))
        self.holds(f"{key} is short", int(max(longest)) <= cap)
        return grams

    def reach(self, name, grams, often, scale, first, reach):
        """A rounded Cholesky factor is tried for the matrix that must exist."""
        for gram, s, u, r in zip(grams, np.tile(scale, 2), first, reach):
            left = (r * r - 128 * SLACK * r) * np.eye(128, dtype=object)
            left -= np.outer(s, s) * (often * gram.astype(np.int64).astype(object) + np.outer(u, u))
            try:
                root = np.rint(np.linalg.cholesky((left + r * np.eye(128, dtype=object)).astype(float))).astype(np.int64)
                halves = [*enumerate(divmod(root, 2**20)[::-1])]
                square = sum((1.0 * a @ b.T).astype(np.int64).astype(object) << 20 * (i + j) for (i, a), (j, b) in product(halves, halves))
                self.holds(name + "_reach", abs(left - square) <= SLACK * r)
            except np.linalg.LinAlgError:
                self.holds(name + "_reach", False)

    def average(self, p, o, bits, top, most):
        rows, peak = self.rows, self.word("peak")
        self.holds("peak", o + rows * most // 2 < peak << p["pv_shift"] - bits + 1)
        self.holds("peak", peak < 2**15)
        self.holds("min_reciprocal", o >= p["min_reciprocal"] * rows * top)
        return peak

    def curves(self, name, stages, shift, A, live):
        """Returns the bounds on them."""
        word = lambda key: self.word(name + key, *live)
        forms = word("silu").reshape(prod(live), 3, -1)
        gates, grain, half_silu, farthest, curve = (word(x).ravel() for x in ("gates", "grain", "half_silu", "farthest", "curve"))
        counts, steps, full = [[0] * len(stages)], [], []
        for i, (bits, step) in enumerate(stages):
            counts += [full + [n] + [0] * (len(stages) - i - 1) for n in range(1, 2**bits)]
            steps, full = steps + [1 << step] * (2**bits - 1), full + [2**bits - 1]
        tiers = [[n >> k & 1 for n, (bits, _) in zip(row, stages) for k in range(bits)] for row in counts]
        low = forms.shape[2] - 2 - len(tiers[0])
        a, b, v = forms[:, :, 1 : 1 + low].swapaxes(0, 1)
        self.holds(name + "gates", (gates * (1 + word("times").ravel()) == 96) & (gates * A <= self.limits["reach"]))
        self.holds(name + "low planes", not b.any() and (v == half_silu[:, None] * a).all())
        self.holds(name + "grain", (0 <= a) & (a * grain[:, None] <= 2 ** np.arange(low)))
        self.holds(name + "REACH", forms.shape[2] * (forms**2).sum(2) <= np.array(REACH, object) ** 2)
        past = (farthest + 1) * grain - gates * A + sum(steps)
        self.holds(name + "farthest", (0 < past) & (past <= 2**28))
        for sign, (tier, step), end in product((1, -1), zip(tiers, [*steps, 0]), (0, 1)):
            planes = np.array([*(max(step - 1, 0) * end >> i & 1 for i in range(low)), 0, *tier])
            a, b, v = (forms[..., 0] + forms[..., 1:] @ (planes if sign > 0 else 1 - planes)).T
            self.holds(name + "curve", abs(a * b + v + sign * (b + half_silu) * farthest * (end and not step)) <= curve)
        self.holds(name + "curve", curve * A < 2 ** (23 + shift))
        return curve


class General(Member):
    n = int_general.C
    limits, norms = n["limits"], n["norms"]

    def __init__(self, m, opening):
        super().__init__("wide", m, opening)
        self.masks()
        self.holds("last", self.word("model/wide/last", self.width // m["block"]).sum() == 1)
        self.turns = self.word("model/wide/root")
        self.holds("the tables' root", self.angles(2) <= self.turns[:, None, None] ** 2)
        self.ends(4096 * ((length(self.norms["outer"], 2) + self.wide + 1) ** 2 + 128 * self.n["ONES"] ** 2))
        self.at = "start/wide/"
        self.outer(self.norms["first"], -m["embedding"]["weights"]["low"] * self.wide)
        for i, (a, b) in enumerate(m["layers"]):
            self.at, self.on = f"layer{i}/wide/", {key: x["is"] != "Scale" for key, x in dict(q=a["q_norm"], k=a["k_norm"], o=a["out_norm"], down=b["out_norm"]).items()}
            self.block(a, b, self.norms["outer" if i else "first"])

    def outer(self, norm, most):
        self.holds("outer_floor", self.word("outer_floor") <= self.norm("outer", norm, most))

    def factor(self, name):
        factor, plain = self.word(name + "_factor"), self.word("plain_" + name)
        self.holds("plain_" + name, plain <= factor * (not self.on[name]))
        if f"mask/{self.at}{name}" in self.opening.words:
            self.holds(name + "_root", (root := self.word(name + "_root")) ** 2 <= self.word(name + "_eps"))
            self.holds(name + "_factor", self.word(name + "_target") < (factor + 1) * (root + 1))
        return factor

    def line(self, key, p, count, width, loudness=1):
        for x in self.within(key, p["weights"], count, width):
            self.holds(key + "_line", squares(x * loudness) <= self.word(key + "_line") ** 2)
        return self.word(key + "_line")

    def side(self, name, grams, first, root):
        H, finer, shift = len(first), 2 ** self.n["FINER"], self.n["shifts"]["qk"]
        word = lambda key, *shape: self.word(name + key, H, shape=(-1, *shape))
        scale, squared, most, reach, long = word("", 64), word("_squared"), word("_most"), word("_reach"), word("_length")
        factor, least, on = self.factor(name), word("_least", 128), squared[:, None]
        weights, itself = word("_weights", 128), word("_together", 4 * len(self.opening.words["mask/wide_head0"])).diagonal()
        target = self.word(name + "_target")
        self.holds(name + "_squared", squared <= self.on[name])
        self.holds(name + "_least", least**2 <= itself[:, None] * weights * finer**2)
        self.holds(name + "_most", on * target * finer <= most[:, None] * least)
        self.holds(name + "_reach", on * np.tile(scale, 2) * target <= reach[:, None] * least)
        plain = (squared == 0) & scale.any(1)
        self.holds(name + " without squares", ~plain | (factor <= finer) & (self.word("head_sum") * finer <= most))
        self.holds(name + " fits", scale * most[:, None] * root * self.n["ROOT_TWO"] <= 2**15 - 131 << shift + 10)
        self.holds(name + "_length", reach * root < (long - 10) * (2**shift // finer))
        self.reach(name, grams, self.word("often"), scale * (1 - on), first, reach)
        return long

    def router(self, own, E):
        R, word = own["max_top_k"], self.word
        bias, bonus = (word(key, None, self.live("wide_expert")) for key in ("bias", "bonus"))
        x, flat, largest = word("rule"), word("flat"), word("largest")
        self.holds("experts", E >= R)
        self.holds("logits", (length(self.norms["inner"], -1) + 2 * self.wide) * self.wide * 2**15 <= self.limits["logit"])
        self.holds("bias", bias <= 4 * self.n["LIFT"]), self.holds("lift", word("lift") <= 2 * self.n["LIFT"])
        self.holds("bonus", word("by_sigmoid") * 2**11 + bonus <= 2**14 - 2)
        self.holds("flat", not flat or not (word("by_sigmoid") or bonus.any()))
        score = lambda s, p: x[0] + x[1] * s + x[2] * p
        self.holds("score", score(2**11, 2**23) < 2**24)
        self.holds("total", x[3] + (x[4] * E + x[6] * R) * 2**23 + x[5] * score(2**11, 2**23).sum() < 2**56)
        self.holds("no total is 0", x[3] + x[4] + x[5] * (x[0, 0] + x[2, 0] * flat) >= 1)
        for s, p in product((0, 2**11), (0, 2**23)):
            self.holds("largest", score(s, p) * 2**32 <= largest * (x[3] + (x[4] + x[6] * (np.arange(R) < 2)) * p + x[5] * score(s, p)))
        [*self.within("router", own["proj"]["weights"], E, self.width)]
        return largest.sum()

    def block(self, a, b, before):
        word, on, wide, (start, inner, outer), dense = self.word, self.on, self.wide, self.norms.values(), parts(self.opening, self.at + "dense")
        H, D, A, p, group, shift = a["heads"], self.width, self.n["max_sum"], 32 * self.n["ONES"] ** 2, b["tile"], self.n["shifts"]["h"]
        cap, inner_cap, head_sum = word("cap"), word("inner_cap"), word("head_sum")
        Z1, Z2 = self.room(start, "code11x3"), self.room(inner, "code11x2")
        self.holds("sizes", H and prod(dense))
        self.holds("cap", cap * Z1 <= (1024 * A) ** 2), self.holds("inner_cap", inner_cap * (Z2 + p) <= (1024 * A) ** 2)
        self.holds("often", Z1 + p <= word("often") << 20)
        self.holds("head_sum", cap * (Z1 + p) <= head_sum**2 << 20 and 2**22 <= head_sum <= 8_257_120)
        grams = {key: self.short(key, "code11x3", 128 * H, cap) for key in "qkv"}
        first, _ = (next(self.within("first_" + key, a["first_kv"], H, 128)).astype(object) for key in "kv")
        pick, still, root = word("pick"), word("still"), word("root")
        self.holds("pick", pick.sum() + still == 1), self.holds("root", root >= pick @ self.turns + still)
        lengths = self.side("q", grams["q"], 0 * first, root) * self.side("k", grams["k"], first, root)

        M, far, rows = self.limits["score"], word("far"), self.rows
        join = word("join", H, shape=(-1, 2)) * lengths.reshape(-1, 2).repeat(2, 0)
        self.holds("scores", join.sum(1) + word("far_most") <= M), self.holds("far_most", far <= word("far_most"))
        d, lost = 32 * np.arange(rows // 32)[:, None] + np.arange(64) - 32, (2 * M + 2 ** (self.n["exp"]["shift"] + 1) + 2) // 3
        self.holds("far", far == lost * (d >= (rows if a["mask"] == "causal" else a["mask"]["length"])))
        peak = self.average(a, word("o", H, shape=-1), a["v_out"]["width"], self.n["exp_top"], self.n["exp_most"])

        heads_root, dense_root, tiles = word("heads_root"), word("dense_root"), prod(dense)
        self.holds("roots", heads_root**2 >= 128 * H and dense_root**2 >= 128 * tiles)
        O, second, h = heads_root * peak, 0, word("h_length")
        if on["o"]:
            second = self.line("second_o", a["out_norm"]["stats"], D, 128 * H) * O
        if on["down"]:
            [*self.within("second_down", b["out_norm"]["stats"]["weights"], D, tiles * group)]
        for name, U, digits in ("o", second, 5), ("down", 128 * dense_root * h, 6):
            self.holds("second_" + name, not on[name] or U <= held(digits) and (wide * U) ** 2 + word(name + "_eps") < 4 ** self.n["ROOT_BITS"])
        middle, end = word("middle"), word("end")
        carried = length(before, -1) + wide << 24
        self.holds("middle", carried + wide * self.factor("o") * self.line("o", a["out"], D, 128 * H) * O <= middle <= held(6))
        self.norm("inner", inner, middle), word("inner_floor")

        def peaks(name, live, count):
            [self.short(name + key, "code11x2", count * prod(live) * group, inner_cap) for key in ("gate", "up")]
            curve, peaks = self.curves(name, self.n["stages"], shift, A, live), word(name + "peaks", *live).ravel()
            self.holds(name + "peaks", curve * A < peaks << shift)
            return peaks, word(name + "loudness", *live).ravel()

        own_peaks, loudness = peaks("", dense, 1)
        self.holds("h_length", group * (own_peaks**2).sum() <= h**2)
        down = self.line("down", b["down"], D, tiles * group, loudness.repeat(group).astype(np.int64))
        update = self.factor("down") * down * h + (word("aside") * second if on["o"] else 0)
        if b["top_k"]:
            E, g = b["experts"], b["expert_tiles"]
            own_peaks, loudness = peaks("routed_", [g], E)
            self.holds("loudest", group * ((loudness * own_peaks) ** 2).sum() <= word("loudest") ** 2)
            update += self.line("routed_down", b["down"], E * D, g * group) * word("loudest") * self.router(b["router"], E)
        self.holds("end", word("keep") * middle + wide * update <= end <= held(7))
        self.outer(outer, end)


class Transformer(Member):
    limits = C["limits"]

    def __init__(self, m, opening):
        super().__init__("ints", m, opening)
        norms = [x | {"target": x["target_norm"] << x["shift"]} for x in (p["norm"] for p in (m["embedding"], *sum(m["layers"], [])))]
        self.masks()
        self.turn = self.word("model/turn")
        self.holds("turn", self.angles(1) <= self.turn**2)
        self.ends(4096 * (length(norms[-1], 2) + self.wide + 1) ** 2)
        if self.long:
            self.holds("warm", self.word("model/ints/warm") == log_position(dict(scale="0.1" if self.word("model/ints/heats") else 0, floor=1, offset=0), 32))
        self.at = "start/ints/"
        self.norm("outer", norms[0], -m["embedding"]["weights"]["low"] * self.wide)
        for i, (a, b) in enumerate(m["layers"]):
            self.at = f"layer{i}/ints/"
            self.block(a, b, f"layer{i}/dense", *norms[2 * i : 2 * i + 3])

    def block(self, a, b, dense, before, inner, outer):
        word, w, room, exp = self.word, self.wide, 4 * len(self.opening.words["mask/head0"]), C[a["softmax"].get("curve", a["softmax"])["is"]]
        H, K, D, s, shift = a["heads"], a["kv_heads"], self.width, a["qkv"]["max_sum"], b.get("shared", b)["shift"]
        cap, inner_cap, often, turns, root = map(word, ("cap", "inner_cap", "often", "turns", "root"))
        self.holds("sizes", H and b.get("shared", b)["hidden"])
        self.holds("cap", cap * self.room(before, before["code"]) <= (1024 * s) ** 2)
        self.holds("inner_cap", inner_cap * self.room(inner, inner["code"]) <= (1024 * s) ** 2)
        self.holds("often", s * s <= often * cap), self.holds("root", root >= (self.turn if turns else 1))
        grams = {key: self.short(key, before["code"], 128 * n, cap) for key, n in dict(q=H, k=K, v=K).items()}
        first, _ = (next(self.within("first_" + key, a["first_kv"], K, 128)).astype(object) for key in "kv")
        lengths = {}
        for key, g in ("q", H // K), ("k", 1):
            heads = lambda name, *more: word(name, g, K, shape=(-1, room, *more))
            scale, reach, lengths[key], cut = heads(key, 64), heads(key + "_reach"), heads(key + "_length"), a[key + "_shift"]
            self.holds(key + " fits", scale * (root * (isqrt(2 * max(s, 2**22) ** 2) + 1) + 1) < 2**15 - 130 << cut)
            self.holds(key + "_length", reach * root < (lengths[key] - 10) * 2**cut)
            if self.long and key == "q" and not turns:
                self.holds("warm q fits", scale * WARMEST * (s + 1) < 2**15 - 130 << cut + 11)
                self.holds("warm q_length", reach * WARMEST < (lengths[key] - 10) * 2 ** (cut + 11))
            self.reach(key, grams[key], often, scale.reshape(-1, 64), first if key == "k" else np.zeros((H, 128), object), reach.ravel())
        self.holds("far layers don't turn", not (turns and self.opening.live(self.at + "far")))
        self.holds("scores", word("boost") * lengths["q"] * lengths["k"] <= self.limits["score"])
        peak = self.average(a, word("o", H // K, K, shape=(-1, room)), a["v"]["bits"], exp[0], max(exp))
        weight, keep, middle, end = map(word, ("weight", "keep", "middle", "end"))
        [*self.within("o", a["out"]["weights"], D, 128 * H)]
        self.holds("middle", middle >= 2**24 * (length(before, -1) + 2 * w) + 2**9 * w * 128 * H * weight * peak)
        self.norm("inner", inner, middle)
        update = count = 0
        for name, p, mask, n in [("", b, dense, 1)] if b["is"] == "MLP" else [("", b["shared"], dense, 1), ("routed_", b["expert"], "routed0", b["experts"])]:
            live = parts(self.opening, mask)
            [self.short(name + key, inner["code"], n * prod(live) * 128, inner_cap) for key in ("gate", "up")]
            [*self.within(name + "down", p["down"]["weights"], n * D, prod(live) * 128)]
            counts = word(name + "counts", *live).ravel()
            update, count = update + (counts * (self.curves(name, p["act"]["steps"], shift, s, live) * s + 2**shift)).sum(), count + counts.sum()
        if b["is"] == "MoE":
            [*self.within("router", b["router"]["weights"], b["experts"], D)]
        self.holds("end", end << shift >= (keep * middle << shift) + 2**16 * w * update)
        peaks = ((2**39 + 2**24 * 128 * H * weight) * (keep + 1) << shift) + 2**16 * ((2**29 + 2**26) * s + 2**shift) * count
        self.holds("no sum wraps", peaks <= isqrt(2**127 // WIDEST) << shift)
        self.norm("outer", outer, end)


class Hybrid(Member):
    def __init__(self, m, opening):
        super().__init__("super", m, opening)
        self.masks()
        self.ends(int_hybrid.C["FEATURES"] ** 2 * self.width, 3)
        self.word("model/super/start_epsilon")
        self.holds("start_count", self.word("model/super/start_count") == self.width)
        self.holds("norm_eps", self.word("model/super/group_epsilon") >= 2**20)
        for i, layer in enumerate(m["layers"]):
            self.at = f"layer{i}/super/"
            [*map(self.block, layer)]

    def block(self, p):
        last, usual, seen = "o", dict.fromkeys("step x bc z q k v router latent shared_up".split(), (self.width, 4096)), {}
        if p["is"] == "Mamba2":
            last, out = ("wide_out", p["out_high"]) if p["precision"] == "high" else ("out", p["out_low"])
            rows, maps = dict(step_scale=p["heads"], floor=p["heads"], z_scale=64 * p["heads"]), dict.fromkeys(("step", "x", "bc", "z"), p["in_proj"]) | {last: out}
            usual[last] = p["groups"], 8
        elif p["is"] == "Attention":
            rows, maps, usual[last] = {}, dict(q=p["q"], k=p["kv"], v=p["kv"], o=p["out"]), (p["heads"], 96)
        else:
            last, rows = "shared_down", dict(router_scale=p["experts"], expert_scale=p["experts"], shared_down_scale=self.width)
            maps = dict(router=p["router_proj"], latent=p["latent_in"], routed_out=p["latent_out"])
            maps |= {name + key: x[key] for name, x in (("", p["expert"]), ("shared_", p["shared"])) for key in ("up", "down")}
            usual[last] = p["shared"]["hidden"], 5376
            self.holds("top_k", p["top_k"] <= p["experts"])
        files = [W for x in (p, p.get("expert"), p.get("shared")) if x for W in x["W"].values()]
        shapes = {key: (1, n) for key, n in (rows | {last + "_keep": 8, last + "_least": 8}).items()}
        for key, (count, width) in (shapes | {W.name.removeprefix(self.at): (prod(W.shape[:-1]), W.shape[-1]) for W in files}).items():
            if own := maps.get(key):
                digits, form, bound = own["weights"]["width"], "scaled" if key == "shared_down" else "length", own["ref_row_norm"]
            else:
                digits, form, bound = int_hybrid.C["weights"][key]
            N, N0 = usual.get(key, (1, 1))
            for i, x in enumerate(self.runs(key, digits, count, width)):
                scale = seen[key + "_scale"][i * LINES :][: len(x)].astype(object) if form == "scaled" else 1
                self.holds(key, {
                    "entry": lambda: abs(x) <= bound,
                    "count": lambda: (0 <= x) & (x <= bound),
                    "total": lambda: abs(x).sum(1) <= bound,
                    None: lambda: True,
                }.get(form, lambda: N * squares(x) * scale**2 <= N0 * bound**2)())
                seen[key] = x[0]
            self.holds(key, not key.endswith("_keep") or len({*seen[key]}) == 1)
        if p["is"] == "Mamba2":
            self.holds("floor", seen["floor"] >= 0)
            self.holds("skip", abs(seen["skip"]) <= 32735 << seen["floor"].clip(0, 15))


def faults(m, opening):
    return dict(int_transformer=Transformer, int_hybrid=Hybrid, int_general=General)[m["is"]](m, opening).broken
