# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""From a source in real numbers to a spec (spec/LANGUAGES.md, Sources). Formats, shifts and tables are copied from a pattern, which is a model in the scheme."""

import sys
from fractions import Fraction
from functools import cache
from itertools import product, starmap
from math import floor, lcm
from pathlib import Path

from own import begun, sheltered
from statement import members, spec
from statement.budgets import parted, up
from statement.required import CHUNK
from statement.spec import Error, changed, get, kind, mapped, nodes, options, parts, shown
from statement.values import SCHEMES, fields_of

ONE, AMPLITUDE, TURNS = ("real", 1, 0), 2048, ("pos", "temperature", "mask")


def fraction(x):
    return x[1] * Fraction(10) ** x[2]


def either(values):
    return ("or", found) if (found := tuple(dict.fromkeys(y for x in values for y in options(x))))[1:] else found[0]


def cut(x, context):
    def plain(y):
        match y:
            case "node", "chunked" | "window", ((_, n),) if n >= context:
                return "causal"
            case "node", "log_position", (_, (_, floor), (_, offset)) if floor >= context + offset:
                return "none"
        return either(y[1]) if kind(y) == "or" else y

    return mapped(plain, x)


def grouped(stack, scheme):
    """Lone blocks that the scheme has in one layer are joined."""
    first, then = (["Mamba2"], ["Attention", "MoE"]) if scheme == "int_hybrid" else (["Attention", "Mamba2"], ["MLP", "MoE"])
    lone = lambda x, names: x[0] == "list" and len(x[1]) == 1 and all(y[1] in names for y in options(x[1][0]))
    found, rest = [], [*stack[1]] * (stack[0] == "list")
    while rest:
        x = rest.pop(0)
        found.append(("list", x[1] + rest.pop(0)[1]) if rest and lone(x, first) and lone(rest[0], then) else x)
    return ("list", tuple(found)) if found else stack


def reach(m):
    return get(m.fields, "context") or max(dict(x)["context"] for x in m.variants)


def is_latent(x):
    return dict(x[2]).get("latent", "none") != "none"


class Lowering:
    """Of a family. With 'like', the Spec that has the pattern, the result is a member's text."""

    def __init__(self, m, pattern, context, like=None, public=False):
        self.public = public
        self.scheme, self.like, self.family, self.notes, self.lacks = get(pattern.fields, "numerics"), like, pattern, {}, {}
        self.rename = lambda x: mapped(lambda y: ("var", f"v9{y[1][1:]}") if kind(y) == "var" and y[1] in pattern.once else y, x)
        self.once = {f"v9{name[1:]}": x for name, x in pattern.once.items()}
        self.bounds, self.shared = dict(m.bounds), {name: cut(x, context) for name, x in m.once.items()}
        self.own, known = cut(m.fields, context), ("list", (pattern.fields, *pattern.once.values()))
        self.chunk = next((get(x, "length") for x in nodes(known, "chunked")), None)
        self.rope, self.tables = next(iter(nodes(known, "RoPE")), None), {}

    def refuse(self, x, key, offered):
        raise Error(f"{x[1]}.{key} = {shown(get(x, key))[:60]} isn't offered in {self.scheme}; offered: {offered}")

    def values(self, x):
        return options(self.shared.get(x[1], x) if kind(x) == "var" else x)

    def only(self, x, **offered):
        for key, due in offered.items():
            due = due if type(due) is list else [due]
            if not {*self.values(get(x, key))} <= {*due}:
                self.refuse(x, key, ", ".join(map(shown, due)).replace("False", "unset").replace("True", "set"))

    def note(self, words, holds=True):
        self.notes |= {words: 1} if holds else {}

    def variable(self, x):
        """One value for the model."""
        name = next((key for key, y in self.once.items() if y == x), f"v8{len(self.once)}")
        return self.once.setdefault(name, x) and ("var", name)

    def size(self, x, t, pad=None):
        """In the steps that the pattern has there."""
        _, most, step = spec.span(self.family, t)
        most, step = most if step and self.scheme != "bf16" else 2**40, step or 1

        def inward(a, b, g):
            self.note("bounds are cut to what the scheme offers", b > most)
            return up(a, n := lcm(g, step)) * n, min(b, most) // n * n, n

        match x:
            case "var", name if name in self.bounds:
                self.bounds[name] = inward(*self.bounds[name])
            case "var", name:
                self.once[name] = self.size(self.shared[name], ("upto", *spec.span(self.family, t)), pad)
            case "upto", *bounds:
                return self.as_one(self.bounds, inward(*bounds), t) or ("upto", *inward(*bounds))
            case "or", inner:
                x = either(self.size(y, ("upto", *spec.span(self.family, t)), pad) for y in inner)
                return kind(x) == "or" and self.as_one(self.once, x, t) or x
            case _ if pad and step > 1:
                self.note("padding", (n := pad(x, step)) != x)
                return n
            case _ if x % step and not self.like:
                raise Error(f"the size {x} isn't offered in {self.scheme}, where its field has steps of {step}")
        return x

    def as_one(self, known, x, t):
        """A variable, where the pattern has one in integers."""
        if kind(t) == "var" and self.scheme != "bf16" and known.setdefault(name := f"v7{t[1][1:]}{int(known is self.once)}", x) == x:
            self.note("sizes that have one value in a model become variables")
            return "var", name

    def sizes(self, x, t, *keys):
        return {key: self.size(get(x, key), get(t, key)) for key in keys}

    def filled(self, t, **given):
        """The pattern's block with these fields. A member takes the smallest of the formats that are left."""
        least = lambda y: ("low" if "low" in y[1] else y[1][0]) if kind(y) == "or" and self.like else y
        return *t[:2], tuple((key, given[key] if key in given else mapped(least, self.rename(y))) for key, y in t[2])

    def split(self, x):
        """The block's alternatives of angles, factors and masks."""
        found = [changed(x, **dict(zip(TURNS, y))) for y in product(*(self.values(get(x, key)) for key in TURNS))]
        apart = [y for y in found if not (nodes(y, "RoPE") and nodes(y, "log_position"))]
        self.note("no block has RoPE beside log_position", apart != found)
        return apart or self.refuse(x, "temperature", "none beside RoPE")

    # int_transformer

    def turned(self, x):
        if x == "none" or not self.rope:
            return x
        if x == "private" or get(x, "theta") == "private":
            self.note("angles")
            return changed(self.rope, theta="none", rotation="private", scaling="none", amplitude="private")
        self.lacks |= {} if get(x, "scaling") == "none" else {"RoPE.scaling in int_transformer": 1}
        own = a if type(a := get(self.rope, "amplitude")) is int else AMPLITUDE
        return changed(self.rope, theta=get(x, "theta"), rotation="none", scaling=get(x, "scaling"), amplitude=own)

    def int_transformer_Attention(self, x, t):
        self.only(x, head_dim=128, bias=False, qk_norm="none", out_norm="none", kv_map="grouped")
        self.note("keys and values of the start token")
        one = lambda y: self.variable(y) if any(map(spec.is_open, parts(y))) else y
        turns, given = [*map(self.turned, self.values(get(x, "pos")))], self.sizes(x, t, "heads", "kv_heads")
        if not self.chunk:
            self.only(x, mask="causal", temperature="none")
            pos = one(either(turns)) if kind(get(x, "pos")) == "var" else either(map(one, turns))
            return [self.filled(t, **given, pos=pos, mask="causal", temperature="none")]
        chunked, found = ("node", "chunked", (("length", self.chunk),)), []
        self.only(x, mask=["causal", chunked])
        self.split(x)
        for pos in turns:
            if pos != "none":
                chunked in self.values(get(x, "mask")) or self.refuse(x, "mask", f"{shown(chunked)} beside RoPE")
                self.note("layers with RoPE are chunked", get(x, "mask") != chunked)
                found.append(self.filled(t, **given, pos=one(pos), mask=chunked, temperature="none"))
            else:
                mask, heat = (either(self.values(get(x, key))) for key in ("mask", "temperature"))
                self.lacks |= {"layers without RoPE that lack mask = causal or log_position": 1} if mask != "causal" or heat == "none" else {}
                found.append(self.filled(t, **given, pos=pos, mask=mask, temperature=one(heat)))
        return found

    def int_transformer_MLP(self, x, t):
        self.only(x, gated=True, bias=False)
        self.note("act becomes a table, which the spec doesn't tie to a curve")
        self.lacks |= {} if get(x, "act") == "silu" else {f"act = {shown(get(x, 'act'))} in int_transformer": 1}
        pad = lambda n, step: next(filter(parted, range(up(n, step) * step, 2**15 + 1, step)), n)
        return [self.filled(t, hidden=self.size(get(x, "hidden"), get(t, "hidden"), pad))]

    def halves(self, x, t):
        "none" in self.values(get(x, "shared")) and self.refuse(x, "shared", "an MLP")
        lowered = getattr(self, f"{self.scheme}_MLP")
        return {key: either(z for y in self.values(get(x, key)) for z in lowered(y, get(t, key))) for key in ("expert", "shared")}

    def int_transformer_MoE(self, x, t):
        self.only(x, top_k=1, router="sigmoid", selection_bias=False, normalize="none", weight="on_input", latent="none")
        return [self.filled(t, **self.sizes(x, t, "experts"), **self.halves(x, t))]

    # int_hybrid

    def int_hybrid_Mamba2(self, x, t):
        return [self.filled(t, **self.sizes(x, t, *dict(x[2])))]

    def int_hybrid_Attention(self, x, t):
        self.only(x, head_dim=128, pos="none", mask="causal", temperature="none", bias=False, qk_norm="none", out_norm="none", kv_map="grouped")
        return [self.filled(t, **self.sizes(x, t, "heads", "kv_heads"))]

    def int_hybrid_MLP(self, x, t):
        self.only(x, act="relu2", gated=False, bias=False)
        public = self.public and get(t, "down")[1] == "PackedLinear"
        pad = lambda n, step: n if public and n % 384 == 0 else up(n, step) * step
        return [self.filled(t, hidden=self.size(get(x, "hidden"), get(t, "hidden"), pad))]

    def int_hybrid_MoE(self, x, t):
        self.only(x, router="sigmoid", normalize="chosen", weight="on_output")
        is_latent(x) or self.refuse(x, "latent", "a number")
        self.note("selection_bias is set, and its weights are 0", not get(x, "selection_bias"))
        self.note("gain")
        return [self.filled(t, **self.sizes(x, t, "experts", "top_k"), latent=get(x, "latent"), **self.halves(x, t))]

    # int_general, as functions/ints/families.py lays a model

    def int_general_Attention(self, x, t):
        self.only(x, temperature="none", kv_map="grouped")
        nodes(x, "chunked") and self.refuse(x, "mask", "causal, window")
        get(x, "head_dim") <= 256 or self.refuse(x, "head_dim", "up to 256")
        heads = self.size(get(x, "heads") * up(get(x, "head_dim"), 128) + get(x, "bias"), get(t, "heads"), lambda n, step: up(n, step) * step)
        switch = lambda key, own: options(get(t, key))[0 if get(x, own) == "none" else -1]
        free = [y for y in options(self.rename(get(t, "pos"))) if y not in ("none", *self.tables.values())]
        pos = get(x, "pos")  # none takes a table of angles 0
        pos = self.tables.get(pos) or self.tables.setdefault(pos, (free or self.refuse(x, "pos", "two values in a model"))[0])
        self.lacks |= {} if get(x, "out_norm") == "none" else {"out_norm in int_general": 1}
        self.note("angles, biases, and keys and values for each head")
        given = dict(q_norm=switch("q_norm", "qk_norm"), k_norm=switch("k_norm", "qk_norm"), out_norm=switch("out_norm", "out_norm"))
        return [self.filled(t, heads=heads, kv_heads=heads, pos=pos, mask=get(x, "mask"), **given)]

    def int_general_MLP(self, x, t, top_k=0):
        tiles = lambda y: 2 if y == "none" else max(up(get(y, "hidden") + 32 * get(y, "bias"), 128), 2)
        routed, step = nodes(self.own, "MoE"), spec.span(self.family, get(t, "experts"))[2] or 1
        experts = up(max([get(get(t, "router"), "max_top_k"), *(get(y, "experts") for y in routed)]), step) * step
        dense = next((n for n in range(tiles(x), 257) if parted(128 * n)), tiles(x))
        self.note("act becomes a table, which the spec doesn't tie to a curve")
        return [self.filled(t, dense_tiles=dense, experts=experts, expert_tiles=max((tiles(get(y, "expert")) for y in routed), default=1), top_k=top_k)]

    def int_general_MoE(self, x, t):
        self.only(x, latent="none", gain=ONE)
        get(x, "router") == "sigmoid" or self.only(x, selection_bias=False, weight="on_output")
        get(x, "weight") == "on_output" or self.only(x, top_k=1, normalize="none")
        self.note("the router's rule")
        return self.int_general_MLP(get(x, "shared"), t, get(x, "top_k"))

    # bf16

    bf16_Mamba2 = int_hybrid_Mamba2

    def free(self, x, t, key):
        return "private" if self.like and get(t, key) == "private" else get(x, key)

    def bf16_Attention(self, x, t):
        self.only(x, bias=False, qk_norm="none", out_norm="none", mask=["causal", *nodes(x, "chunked")])
        given, size = self.sizes(x, t, "heads", "kv_heads") | {"kv_map": self.free(x, t, "kv_map")}, get(x, "head_dim")
        type(size) is int and size <= 128 or self.refuse(x, "head_dim", "128, or less beside private tables")
        free = size < 128 or get(x, "scale") != "standard" or any("private" in parts(y) for key in TURNS for y in self.values(get(x, key)))
        if get(t, "pos") == "private" if self.like else free:
            self.note("angles and factors become private tables")
            return [self.filled(t, **given, pos="private", temperature="private", scale="private", mask=y) for y in self.values(get(x, "mask"))]
        self.only(x, head_dim=128, scale="standard")
        more = dict(pos=("period", self.chunk or "none"), temperature=("rounding", "apart" if self.chunk else "joint"))
        own = lambda y: {key: (*z[:2], (*z[2], add)) if kind(z := get(y, key)) == "node" else z for key, add in more.items()}
        return [self.filled(t, **given, **own(y), scale="standard", mask=get(y, "mask")) for y in self.split(x)]

    def bf16_MLP(self, x, t):
        self.only(x, act="silu" if get(t, "gated") else "relu2", gated=get(t, "gated"), bias=False)
        return [self.filled(t, **self.sizes(x, t, "hidden"))]

    def bf16_MoE(self, x, t):
        if is_latent(x):
            return self.int_hybrid_MoE(x, t)
        self.only(x, top_k=1, router="sigmoid", selection_bias=False, weight="on_input", gain=ONE)
        return [self.filled(t, **self.sizes(x, t, "experts"), normalize=either([y.replace("chosen", "unit") for y in self.values(get(x, "normalize"))]), **self.halves(x, t))]

    def norm(self, width):
        eps, dim = get(own := get(self.own, "norm"), "eps"), self.free(own, get(self.family.fields, "norm"), "dim")
        if dim == "width" and kind(eps) == "real" and type(width) is int:
            n = int(fraction(eps) * width * 2**64)
            eps = n >> (low := max(n.bit_length() - 24, 0)) << low
        else:
            self.note("eps", kind(eps) == "real")
            eps = self.variable("private") if dim == "width" else "private"
        return changed(get(self.family.fields, "norm"), eps=eps, dim=dim)

    # The model

    def block(self, x, layer, slot):
        """Its alternatives, after the pattern's block of this kind, and in a member after one at this place that admits it."""
        kinds = lambda y: ("TiledMLP" if self.scheme == "int_general" and y[1] in ("MLP", "MoE") else y[1], self.scheme == "bf16" and is_latent(y))
        near = [y for z in spec.places(self.family)[layer : layer + 1] for w in z for y in sum(w[slot : slot + 1], [])] if self.like else []
        known = [y for y in (*near, *spec.blocks_of(get(self.family.fields, "layers"))) if kinds(y) == kinds(x)]
        if not known:
            raise Error(f"{x[1]}{' with latent' * is_latent(x)} isn't offered as a block " + ("there" if self.like else f"in {self.scheme}"))
        lowered = getattr(self, f"{self.scheme}_{x[1]}")
        for t in (y for y in near if y in known):
            try:
                [own] = lowered(x, t)
            except Error:
                continue
            member = spec.Spec([spec.Model({}, None, self.once)], False, files=self.like.files)
            if members.Match(self.family, self.like, member).run(t, members.marked(own), [(0, "layers"), (layer, layer), (slot, slot)], {frozenset()}):
                return [own]
        return lowered(x, known[0])

    def layer(self, x, i):
        slot = lambda y, j: either(w for z in options(y) for w in self.block(z, i, j))
        return either(("list", tuple(slot(z, j) for j, z in enumerate(y[1]))) for y in options(x))

    def ends(self):
        vocab, used, start = (get(self.own, key) for key in ("vocab", "used_tokens", "start_token"))
        room, used = get(self.family.fields, "vocab") if self.like else 1 << (vocab - 1).bit_length(), vocab if used == "all" else used
        if room < vocab or used == "private" and not self.like and room > vocab:
            raise Error(f"vocab: {vocab}, where {'at most' if self.like else 'a power of two, such as'} {room} is due")
        if not self.like and start == "any" and spec.start(spec.Spec([self.family], False)) != "any":  # An unused last token can serve.
            room <<= used == room
        return dict(vocab=room, used_tokens="all" if used == room else used)

    def model(self, context):
        general, width = self.scheme == "int_general", get(self.own, "d_model")
        if general and (self.bounds or self.shared or any(kind(x) in ("or", "upto") for x in parts(self.own))):
            raise Error("a class in int_general has no source; examples/hidden.model has its words")
        general or self.only(self.own, head_bias="false")
        width = self.size(width + 32 if general else width, get(self.family.fields, "d_model"), general and (lambda n, step: up(n, step) * step))
        given = self.ends() | dict(d_model=width, context=context)
        if self.scheme == "bf16":
            self.only(self.own, residual_scale=ONE)
            self.note("inexact: logit_scale goes into stored numbers", get(self.own, "logit_scale") != ONE)
            given["norm"] = self.norm(width)
        else:
            self.only(get(self.own, "norm"), dim="width")
            self.note("eps, gains and scales")
        stack = lambda x: (*x[:2], self.layer(x[2], 0)) if x[0] == "times" else ("list", tuple(map(self.layer, x[1], range(999))))
        whole = self.filled(self.family.fields, **given, layers=either(stack(grouped(x, self.scheme)) for x in options(get(self.own, "layers"))))
        read = {x[1] for x in parts(whole) if kind(x) in ("var", "times")}
        return spec.Model(*({key: x for key, x in self.bounds.items() if key in read}, whole, {key: x for key, x in self.once.items() if key in read}))


def member_of(source, family, s):
    """The text of a source as a member of this family, what is left to its numbers, and what no converter takes."""
    [m] = source.families
    if get(m.fields, "context") < reach(family):
        raise Error(f"context: {get(m.fields, 'context')}, where at least {reach(family)} is due")
    variants = family.variants * (not s.prove)
    lowering = Lowering(m, family, max([reach(family), *(dict(x)["context"] for x in family.variants)]), s)
    own = lowering.model(get(family.fields, "context"))._replace(variants=variants)
    at = lambda i, layer: mapped(lambda x: members.frozen(spec.at(x, i, s)) if kind(x) == "by_layer" else x, layer)
    if spec.depth(own) < spec.depth(family):
        own = own._replace(fields=changed(own.fields, layers=("list", tuple(starmap(at, enumerate(get(own.fields, "layers")[1]))))))
    return spec.read(spec.canonical(spec.Spec([own], False)))._replace(files=s.files), [*lowering.notes], [*lowering.lacks]


@cache
def example(name):
    if not (path := Path(__file__).resolve().parent.parent / f"examples/{name}.model").exists():
        raise Error(f"this tree has no pattern for such a model ({path.name})")
    from statement.specified import load

    return load(path)


def pattern_for(m, scheme):
    context = get(m.fields, "context")
    if scheme != "bf16":
        return example("hidden" + ("" if context <= 1024 else "-8K" if context < CHUNK else "-128K"))
    if any(x[1] == "Mamba2" or is_latent(x) for x in nodes(m.fields, "Mamba2", "MoE")):
        return example("hidden-bf16")
    return example("bf16" if context > CHUNK or nodes(cut(m.fields, context), "chunked") else "bf16-alone")


def family(m, numerics, pattern, public):
    """In the scheme of this name, or for int in the first that takes it."""
    reasons = []
    for scheme in (x for x in SCHEMES if x.startswith(numerics)):
        try:
            known = pattern or pattern_for(m, scheme)
            if not (t := next((x for x in known.families if get(x.fields, "numerics") == scheme), None)):
                raise Error(f"context = {get(m.fields, 'context')} isn't offered in {scheme}")
            context = get(m.fields, "context")
            if t.variants and context < reach(t):
                raise Error(f"context = {context} isn't offered in {scheme}; offered: up to {CHUNK} (--context), or {reach(t)} with chunked masks")
            lowering = Lowering(m, t, reach(t) if t.variants else context, None, public)
            return lowering.model(None if t.variants else context)._replace(variants=t.variants), t, known, lowering.notes
        except Error as why:
            reasons.append(str(why))
    raise Error(*dict.fromkeys(reasons) or [f"numerics = {numerics} isn't offered; offered: int, {', '.join(SCHEMES)}"])


def constraints(g, scheme, start):
    def steps(x):
        if x[1] != "Probe":
            return x
        t = get(x, "threshold")
        return changed(x, threshold=floor(fraction(t) * 2 ** (44 if scheme == "bf16" else 18) + Fraction(1, 2))) if kind(t) == "real" else x

    return g._replace(items={name: steps(x) for name, x in g.items.items()}, start_token=start if g.start_token == "any" else g.start_token)


def numbers(s):
    """The fields that may be private, and aren't."""
    for x in (x for m in s.families for y in (m.fields, *m.once.values()) for x in parts(y) if kind(x) == "node" and x[1] not in ("model", "RoPE")):
        yield from (f"{x[1]}.{key}" for key, y in x[2] if "private." in fields_of(x)[key].types and {*map(kind, options(y))} & {"int", "list", "file", "by_layer"})


def lowered(s, numerics="int", like=None, context=None):
    """The spec, and what it leaves to private numbers. With 'like' a model becomes a member of that class, and a class takes its formats."""
    own, notes = s, {}
    hides = s.union or any(map(spec.is_open, parts(s.families[0].fields)))
    if members.is_source(s) and hides and like and (bare := next(numbers(like), None)):
        raise Error(f"a source with private parts takes no pattern with public numbers, as in {bare}")
    if members.is_source(s) and like and members.is_closed(s):
        own, notes = members.converted(s, like)
    elif members.is_source(s):
        shorter = lambda m: m._replace(fields=changed(m.fields, context=min(context or 2**40, get(m.fields, "context"))))
        families, patterns, (known, *_), notes = zip(*(family(shorter(m), numerics, like, members.is_closed(s)) for m in s.families))
        lines = any(m.bounds or reach(m) > CHUNK or any(kind(x) == "upto" for x in parts(m.fields)) for m in families)
        families = [m._replace(requires=(t.requires + known.requires * (not s.union)) * lines) for m, t in zip(families, patterns)]
        own = spec.read(spec.canonical(spec.Spec(families, s.union, known.requires * lines * s.union)))
        notes = {key: 1 for x in notes for key in x} | {"the require lines are those of the pattern": 1 for _ in known.requires * lines}
    scheme = lambda m: get(m.fields, "numerics")
    for n in (y[1] for g in s.blocks for x in g.items.values() for y in parts(x) if kind(y) == "tap"):
        if any(grouped(x, scheme(b))[1][:n] != x[1][:n] for a, b in zip(s.families, own.families) for x in options(get(a.fields, "layers"))):
            raise Error(f"layer[{n}].input: blocks ahead of it are joined into layers; write them so, as [[m, e], ...], and count these layers")
    told = [*{dict(m.fields[2]).get("start_token", "any") for m in s.families}]  # A source's own, or else the last token where one is due.
    start = spec.start(own._replace(blocks=())) if like and not members.is_closed(like) or told == ["any"] or told[1:] else told[0]
    return own._replace(blocks=tuple(constraints(g, scheme(own.families[0]), start) for g in s.blocks)), [*notes]


def lower(paths, out, beside=(), numerics="int", like=None, context=None, settings=None, variant=None):
    from statement import schemes
    from statement.specified import given, load, named_files, with_files

    s, par = given(*paths, whole=False, loose=True, beside=beside)
    if not s.families:
        raise Error("a model is due")
    files, like = named_files([*paths, *filter(None, [like])], beside), like and load(like, beside=beside)
    if settings:  # The source must fit the converter's text, which has all numbers.
        from statement.fitted import written

        if not members.is_source(s) or s.union or any(map(spec.is_open, parts(s.families[0].fields))):
            raise Error("--settings makes all numbers public, so it takes a source without private parts")
        text, numbers = written(Path(settings), context and int(context))
        files |= {spec.hashed(x): x for x in numbers.values()}
        like = with_files(spec.read(text), files)
    own, notes = lowered(s, numerics, like, context and int(context))
    own = like._replace(blocks=own.blocks) if settings else own
    own = spec.picked(own, int(variant)) if variant else own
    if own.blocks and own.families[0].variants and not own.prove:
        raise Error("the model has variants, so constraints take --variant 1 (short) or 2 (long)")
    schemes.check(with_files(own, files), bool(like) or par and spec.setting(par, "toy") == "true", lenient=True)
    texts = spec.texts(own)
    files |= spec.arrays_in(spec.read(texts["model"]), own)
    (begun(out := sheltered(out)) / "files").mkdir(exist_ok=True)
    for name, x in ({name: x.encode() for name, x in texts.items()} | {f"files/{key}": x for key, x in files.items()}).items():
        (out / name).write_bytes(x)
    print(*texts.values(), sep="\n", end="")
    like and not settings and members.is_closed(own) and print("A member's text names the model, so keep it like the weights.", file=sys.stderr)
    settings or notes and print("Left to numbers, which are private unless the text has them, or changed:", *notes, sep="\n- ", file=sys.stderr)
