# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""From a model in bf16 to its frame: function, sizes and the setting fixes (FIXES.md). schemes.check comes first."""

from collections import defaultdict
from decimal import Decimal
from itertools import product
from math import log

from plan.extra import extra
from statement.fixed import STRICT
from statement.models import options, span
from statement.values import Error, get, kind, parts

LEAST = 128  # neurons of a frame whose text has no gated ones
CHUNK, CHUNKS = 8192, 16
UNNAMED = dict(pool=32, chosen=1, latent=128, picked=128, shared=128, scan_heads=8, groups=2)  # sizes of a kind that the text lacks


def once(values):
    return [*dict.fromkeys(values)]


def plain(x):
    if type(x) is not int and x[1] >= 10**15:  # A record holds so many exactly.
        raise Error("theta: in bf16 a decimal has at most 15 digits")
    return x if type(x) is int else int(y) if (y := Decimal(x[1]).scaleb(x[2])) == int(y) else float(y)


def sort_of(block):
    """As functions/hybrid names them, with D for dense neurons and - for none."""
    if block and block[1] == "MoE":
        return "G" if get(block, "latent") == "none" else "E"
    return dict(Attention="*", Mamba2="M", MLP="D")[block[1]] if block else "-"


def pairs(layer):
    return once(x for form in options(layer) for x in product(*map(options, (*form[1], None)[:2])))


def places(model):
    """The mixers and second blocks that each layer offers. A member is read at the greatest depth."""
    stacks = [[x[2]] * model.bounds[x[1]][1] if kind(x) == "times" else x[1] for x in options(get(model.fields, "layers"))]
    longest = [*map(pairs, max(stacks, key=len))]
    for i, own in enumerate(longest):
        if any(not {*pairs(x[i])} <= {*own} for x in stacks if x[i:]):
            raise Error(f"layers[{i}]: in bf16 the longest stack offers all that the others do")
        if len(own) != len(mixers := once(x for x, _ in own)) * len(halves := once(x for _, x in own)):
            raise Error(f"layers[{i}]: in bf16 the choice of the first block can't depend on that of the second")
        yield mixers, halves


def one(key, values):
    if len(found := once(values)) > 1 or kind(found[0]) in ("or", "var", "upto"):
        raise Error(f"{key}: in bf16 it has one value in all blocks")
    return found[0]


class Frame:
    def __init__(self, model, toy):
        self.toy, self.model, self.places, self.of, self.readers = toy, model, [*places(model)], defaultdict(list), defaultdict(set)
        for x in once(x for place in self.places for own in place for x in own):
            self.of[sort_of(x)].append(x)
        self.mixed = bool(self.of["M"] or self.of["E"])
        for x in (x for x in parts(model.fields) if kind(x) == "node"):
            for key, y in ((key, y) for key, own in x[2] for y in options(own) if kind(y) == "var"):
                self.readers[y].add(key)

    def runs(self, x):
        """The least and most of each alternative of a size."""
        return [span(self.model, y)[:2] for y in options(x)]

    def admits(self, x, n):
        return any(low <= n <= high for low, high in self.runs(x))

    def most(self, key, values):
        """Members are read at the frame's size, so each block must reach it."""
        if len(found := {max(high for _, high in self.runs(x)) for x in values}) > 1:
            raise Error(f"{key}: in bf16 all blocks have one largest size, and these have {min(found)} and {max(found)}")
        return max(found, default=0)

    def apart(self, x, *keys):
        if more := next((key for y in options(x) for key in sorted(self.readers[y] - {*keys})), None):
            raise Error(f"{keys[0]}: in bf16 it can't share a variable with {more}")

    def is_alone(self, i):
        """Such a layer has no experts."""
        return not self.mixed and {*map(sort_of, self.places[i][1])} == {"D"}

    def functions(self):
        return [(dict(x)["context"], dict(x)["softmax"]) for x in self.model.variants or [self.model.fields[2]]]

    def far(self):
        """The layers that see all keys, and their factor on late queries. The others turn within their chunk."""
        sees = [i for i, (mixers, _) in enumerate(self.places) if one("mask", [get(x, "mask") for x in mixers]) == "causal"]
        rows = [once(y for i, (x, _) in enumerate(self.places) if (i in sees) == far for y in self.rows(x)) for far in (False, True)]
        if self.mixed or any(x[1:] for x in rows) or kind(rows[0][0][0]) != "node" or any(pos != "none" for pos, _ in rows[1]):
            raise Error("mask: in bf16 chunked stands beside one RoPE and without Mamba2, and then causal beside pos = none and one temperature")
        n, late = get(one("mask", {get(x, "mask") for x in self.of["*"]} - {"causal"}), "length"), [x for _, x in rows[1] if x != "none"]
        if get(rows[0][0][0], "period") != n or any([y for _, y in x[2][1:]] != [n, 1, "apart"] for x in late):
            raise Error(f"period: beside chunked({n}) RoPE has it, and log_position has floor = {n}, offset = 1 and rounding = apart")
        due = [(n - 1, "exact_scores"), (CHUNKS * n, "rounded_scores")]
        if self.functions() not in (due, due[:1], due[1:]) or n != CHUNK and not self.toy:
            raise Error(f"context: chunks have {CHUNK} rows, beside {CHUNK - 1} with exact_scores, {CHUNKS * CHUNK} with rounded_scores, or these variants in turn")
        if get(rows[0][0][0], "scaling") != "none" or any(plain(get(x, "scale")) * log(CHUNKS + 1) >= 0.999 for x in late):
            raise Error("scaling: beside chunked RoPE has none, and log_position stays under 2")
        return dict(turns=n, sees=sees, late=factor(*late) if late else None)

    def sizes(self):
        of, hidden = self.of, lambda blocks, *keys: [get(get(x, key), "hidden") for x in blocks for key in keys]
        field = lambda sort, key: self.most(key, [get(x, key) for x in of[sort]])
        dense = [self.most("hidden", [get(x, "hidden") for x in halves if sort_of(x) == "D"]) for _, halves in self.places]
        beside = {n for i, n in enumerate(dense) if n and not self.is_alone(i)}
        if beside - {2 * (neurons := self.most("hidden", hidden(of["G"], "expert", "shared")) or max(beside, default=0) // 2)}:
            raise Error("hidden: in bf16 an MLP has twice an expert's, if a layer picks between them or the model names Mamba2")
        found = {"alone": alone} if any(alone := [n * self.is_alone(i) for i, n in enumerate(dense)]) else {}
        found |= dict(layers=len(self.places), width=self.most("d_model", [get(self.model.fields, "d_model")]), neurons=neurons or LEAST)
        found |= dict(heads=field("*", "heads"), sources=field("*", "kv_heads"), experts=field("G", "experts"))
        if self.mixed:
            found |= dict(pool=field("E", "experts"), chosen=max(self.picks(x)[1] for _, x in self.places), latent=field("E", "latent"))
            found |= dict(picked=self.most("hidden", hidden(of["E"], "expert")), shared=self.most("hidden", hidden(of["E"], "shared")))
            found |= dict(scan_heads=field("M", "heads"), groups=field("M", "groups"))
            found |= {key: n for key, n in UNNAMED.items() if not found[key]}
            kinds = ["".join(x for x in "M*GE" if x in {sort_of(y).replace("D", "G") for y in a + b}) for a, b in self.places]
            found |= {"kinds": kinds} if {*kinds} != {"M*GE"} else {}
        return found

    def picks(self, halves):
        own = once(get(x, "top_k") for x in halves if sort_of(x) == "E") or [0]
        if own[1:] or kind(own[0]) in ("var", "or"):
            raise Error("top_k: in bf16 a layer has one number or range, and no variable")
        return self.runs(own[0])[0]

    def even(self, H, S):
        """The numbers of heads and key heads that files can have."""
        blocks = [(get(x, "heads"), get(x, "kv_heads")) for x in self.of["*"]]
        return [(n, K) for K in range(1, S + 1) for n in range(K, H + 1, K) if all(self.admits(h, n) and self.admits(k, K) and (h != k or n == K) for h, k in blocks)]

    def groups(self, H, S):
        """The numbers K of key heads. A member is read with K (H div K) heads."""
        blocks = [(get(x, "heads"), get(x, "kv_heads")) for x in self.of["*"]]
        if len({k for _, k in blocks}) > 1 or kind(blocks[0][1]) not in ("int", "var"):
            raise Error("kv_heads: under kv_map = grouped it is one number or variable for all layers")
        for h, k in blocks:
            self.apart(h, "heads", *["kv_heads"] * (h == k)), self.apart(k, "kv_heads", "heads")
        fits = lambda h, k, n, K: self.admits(h, n) and self.admits(k, K) and (h != k or n == K)
        found = [K for K in range(1, min(H, S) + 1) if all(fits(h, k, H // K * K, K) for h, k in blocks)]
        tied = all(h == k for h, k in blocks)  # Fewer are laid as H, with muted heads.
        for K in (K for K in range(1, S + 1) if K not in found and not tied):
            if any(fits(h, k, n, K) for h, k in blocks for n in range(K, H + 1, K)):
                raise Error(f"heads: beside kv_heads = {K} every Attention must admit {H // K * K}")
        if not found:
            raise Error("heads: no multiple of kv_heads")
        return found * (len(found) < min(H, S))

    def rows(self, mixers):
        return once(y for x in mixers if sort_of(x) == "*" for y in product(*(options(get(x, key)) for key in ("pos", "temperature"))))

    def menu(self, chunked):
        """The fixes that name it, and its rows."""
        rows = self.rows(self.of["*"])
        if one("scale", [get(x, "scale") for x in self.of["*"]]) == "private":
            return {}, []
        turning, late = [x for x in rows if x[0] != "none"], [x for x in rows if x[1] != "none"]
        if turning[2:] or late[1:]:
            raise Error("pos: in bf16 a model has at most two values of RoPE and one of log_position")
        found = {"rotary": [entry(x) for x, _ in turning]}
        if chunked:
            return found, []
        if any(get(x, "period") != "none" for x, _ in turning) or any(get(x, "rounding") != "joint" for _, x in late):
            raise Error("period: it and rounding = apart stand only beside chunked masks")
        still = [x for x in rows if x == ("none", "none")]
        for _, x in late:
            if get(x, "floor") - get(x, "offset") >= get(self.model.fields, "context"):
                raise Error("temperature: log_position begins past the context; write none")
            found["query_factor"] = [factor(x)]
        return found | ({} if still else {"plain": False}), turning[:1] + still + late + turning[1:]

    def norms(self):
        """The least width and a public eps, or nothing if dim is private."""
        norm, d = (get(self.model.fields, key) for key in ("norm", "d_model"))
        if any(get(get(x, "norm"), "eps") != "private" for x in self.of["M"]):
            raise Error("eps: that of Mamba2's norm is private in bf16")
        if get(norm, "dim") == "width":
            self.apart(d, "d_model")
            [(least, _)], eps = self.runs(d), get(norm, "eps")
            return least * (least > 1), eps if type(eps) is int else 0

    def layer(self, i, menu, chosen, room):
        (mixers, halves), pins = self.places[i], {}
        sorts = {*map(sort_of, mixers + halves)}
        shares = {y for x in halves if sort_of(x) == "G" for y in options(get(x, "normalize"))}
        if (split := "D" in sorts and not self.is_alone(i)) and chosen and "unit" not in shares:
            raise Error(f"layers[{i}]: if normalize = unit is named, this layer offers it beside MLP")
        if len(dense := {int(x == "unit") for x in shares} | {*[1] * split}) == 1:
            pins["dense"] = dense.pop()
        if 0 < len(rows := self.rows(mixers)) < len(menu):
            pins["rows"] = sorted(map(menu.index, rows))
        if not room:
            return pins
        if any(picks := [x * (x != free) for x, free in zip(self.picks(halves), (1, room))]):
            pins["picks"] = picks
        return pins

    def read(self):
        of, fields = self.of, self.model.fields
        if not of["*"]:
            raise Error("layers: in bf16 a model names Attention")
        if self.mixed and not extra("functions.hybrid.format"):
            raise Error("layers: in bf16 this tree proves neither Mamba2 nor MoE with latent")
        if any(kind(x) in ("by_layer", "file") for x in parts(fields)):
            raise Error("by_layer: bf16 takes neither it nor files")
        sizes, chunked = self.sizes(), any(get(x, "mask") != "causal" for x in of["*"])
        if not chunked and [x for _, x in self.functions()] != ["exact_scores"]:
            raise Error("softmax: rounded_scores and variants stand beside chunked masks")
        if chunked and of["M"]:
            raise Error("Attention.mask = chunked isn't offered beside Mamba2")
        sizes |= self.far() if chunked else dict(turns=get(fields, "context"))
        (found, menu), norms = self.menu(chunked), self.norms()
        grouped = one("kv_map", [get(x, "kv_map") for x in of["*"]]) == "grouped"
        chosen = any("unit" in options(get(x, "normalize")) for x in of["G"])
        if own := [key for key, holds in zip(STRICT, (grouped, not chosen, norms)) if holds]:
            found["strict"] = own
        if self.mixed and not (own[2:] and menu or self.toy):
            raise Error("layers: beside Mamba2, pos, kv_map and dim aren't private, and one expert has normalize = none")
        used = dict(private=0, all=get(fields, "vocab")).get(x := get(fields, "used_tokens"), x)
        if not self.even(sizes["heads"], sizes["sources"]):
            raise Error("kv_heads: all Attention blocks admit one pair in which it divides heads")
        pins = dict(zip(("width", "epsilon"), norms or (0, 0)), used=used, groups=self.groups(sizes["heads"], sizes["sources"]) if grouped else [])
        layers = [self.layer(i, menu, chosen, sizes.get("chosen")) for i in range(len(self.places))]
        if any(pins.values()) or any(layers):
            if not own:
                raise Error("kv_map: beside private there and in dim, and normalize = unit, no kind, row or number of tokens can be public")
            found["pins"] = pins | {"layers": layers}
        return "hybrid" if self.mixed else "far" if chunked else "exact", sizes, found


def factor(x):
    return dict(slope=plain(get(x, "scale")), step=get(x, "floor"), offset=get(x, "offset"))


def entry(rope):
    keys = dict(factor="factor", low_freq_factor="low_frequency", high_freq_factor="high_frequency", original_context="original_context")
    own = get(rope, "scaling")
    return {"base": plain(get(rope, "theta"))} | ({} if own == "none" else {"scaling": {"kind": own[1]} | {keys[key]: plain(x) for key, x in own[2]}})


def of(model, toy=False):
    """Sizes have experts = 0 if the text names none."""
    return Frame(model, toy).read()
