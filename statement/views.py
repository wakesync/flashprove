# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a frame's families are in the words of specs, with values that read its words (spec/COMPILER.md, section 1)."""

from collections import namedtuple
from math import prod

from functions.ints.settings import CODES, GROUP, HEAD, Steps, bits_for, weight_bits
from functions.ints.wide import NORMED
from functions.menu import classes
from functions.menu.angles import loss
from functions.menu.hybrid import MIXERS, epsilon_range
from functions.menu.integer import word_range
from functions.super import format as quick
from statement.fitted import CODE_WORDS, curve
from statement.values import LANGUAGES, changed, parts

SCHEMES = dict(ints="int_transformer", super="int_hybrid", wide="int_general")
HEATS = "model/ints/heats"
# An array has rows of this shape. So many rows make one entry of all masks. Of two masks, 'split' says how many ones one has.
Word = namedtuple("Word", "place range masks unit row split", defaults=[(), 1, None, None])


def count(unit, masks, most, least=None):
    return "count", unit, tuple("mask/" + x for x in masks), most, unit if least is None else least


def cases(*pairs):
    return "cases", pairs


def free(lever, word, idle="private"):
    """The frame has 'idle' by itself."""
    return "free", idle, lever, word


def items(x):
    return ("list", tuple(map(items, x))) if type(x) in (list, range) else x


def in_parts(c, name, key, grain):
    """The masks of Menu.in_parts."""
    if not (most := c.get("columns")):
        return [name]
    return [name] * (c["rooms"][key] // most > 1) + [name + "_groups"] * (most // grain > 1)


class Family:
    def __init__(self, c, name):
        from functions.menu import ranges, rules

        self.c, self.name, self.rooms, self.own, self.far = c, name, c["rooms"], c.get(name), "join" in c
        self.chunk, self.nodes = classes.longest(c), LANGUAGES[SCHEMES[name]].nodes
        self.embedding = self.node("range", low=ranges.EMBEDDING[0], high=ranges.EMBEDDING[1])
        self.head = dict(scale=free("pin", Word("model/gain", (0, 127))), shift=classes.UNIT - 10, max_logit=ranges.MOST_LOGIT)
        self.head_weights, self.mask_bits = self.format("int", 15), rules.WIDTH - 1

    def node(self, name, **given):
        fields = self.nodes[name]
        assert given.keys() <= fields.keys() and all(key in given or x.default is not None for key, x in fields.items()), name
        return "node", name, tuple((key, items(given.get(key, x.default))) for key, x in fields.items())

    def format(self, name, n):
        return self.node(name, **{next(iter(self.nodes[name])): n})

    def pin(self, at, key, masks=(), *more):
        offset, bits = word_range(key)
        return free("pin", Word(f"{at}/{key}", (-offset, 2**bits - 1 - offset), tuple("mask/" + x for x in masks), *more))

    def model(self, switch, **more):
        c, ends, n = self.c, self.c["ends"], classes.reach(self.c, self.name)
        places = (f"layer{i}/{self.name}" for i in range(c["layers"]))
        return self.node(
            "model",
            numerics=SCHEMES[self.name],
            vocab=ends["vocabulary"],
            used_tokens=free("tokens", Word("model/head", (1, ends["vocabulary"]))),
            d_model=count(c["channels"], ["d0"], self.rooms["width"]),
            context=c["host"][-1] if "host" in c else n if n > self.chunk else classes.context(c),
            layers=("stack", tuple((f"mask/{x}/{switch}", self.layer(x)) for x in places)),
            **more,
        )

    def weights(self, key):
        return self.format("int", weight_bits(key, self.own, {}))

    def groups(self, at, key, masks):
        """A word for each group of neurons."""
        steps, row = Steps(self.own["layers"][0]["halves"][0]["stages"]).weights, ()
        if key.endswith("silu"):
            row = 3, bits_for(self.own["limits"][key.replace("silu", "reach")] - sum(steps)) + 2 + len(steps)
        return self.pin(at, key, masks, 1, row, ("parts", self.c.get("columns", 0) // GROUP))

    def averaged(self):
        return dict(pv_shift=self.own["layers"][0]["o"]["shift"], min_reciprocal=classes.LEAST_M * ("finer" in self.c))

    def blockwise(self, x, **more):
        if not self.far:
            return x
        own = self.c["join"]
        sizes = dict(chunk=self.chunk, block=self.chunk // (2 * own["parts"]), rescale_bits=own["live"], guard_bits=own["finer"])
        return self.node("blockwise", curve=x, **sizes | more)


class Transformer(Family):
    def view(self):
        N, c = self.node, self.c
        [self.kind] = self.own["layers"]
        self.coded = N("CodedLinear", weights=self.format("int", 8), max_sum=self.own["sum"], nonlinearity_bound="none")
        turn, amplitude = (
            free("pin", Word("model/ints/" + key, *x)) if c.get("fixed") else "private"
            for key, x in dict(turn=[(-(2**47), 2**47 - 1), (), HEAD // 2, (2,)], amplitude=[(0, 2**46 - 1), (), HEAD // 2, ()]).items()
        )
        self.rope = "once", "angles", N("RoPE", rotation=turn, amplitude=amplitude, table="recurrence", period=self.chunk if self.far else "none")
        head = N("Head", proj=N("Linear", weights=self.head_weights), mask_bits=self.mask_bits, **self.head)
        start = N("Embedding", weights=self.embedding, norm=self.norm("start/ints", "outer", self.own["start"]))
        return self.model("block", range_check="commit_proof", embedding=start, head=head)

    def norm(self, at, name, own=None):
        own, inner = own or self.kind[name], name == "inner"
        code = own.get("code", "THREE") if inner else self.own.get("code", "TWO")
        assert own["target"] % 2 ** own["shift"] == 0 and "extra" not in own, "the language has no words for this norm"
        return self.node(
            "RMSNorm",
            eps=self.pin(at, name + "_eps"),
            target_norm=own["target"] >> own["shift"],
            shift=own["shift"],
            out=self.node("clamped", bits=CODES[code].bits + 3, saturating_bits=own["top"], flag="none"),
            code=CODE_WORDS[code],
            residual_gain="none" if inner else self.pin(at, "gain"),
        )

    def attention(self, at):
        N, x, rooms, heads = self.node, self.kind, self.rooms, ["query", "head0"]
        weights = [1 << i for i in range(self.c.get("join", {"live": 0})["live"], -1, -1)]
        own = N(
            "Attention",
            heads=count(4, heads, rooms["queries"] * rooms["key_heads"]),
            kv_heads=count(4, heads[1:], rooms["key_heads"]),
            head_dim=HEAD,
            qkv=self.coded,
            first_kv=self.weights("first_k"),
            pos="none",
            q_scale=self.pin(at, "q", heads, 4, (HEAD // 2,), ("inner", "kv_heads")),
            k_scale=self.pin(at, "k", heads[1:], 4, (HEAD // 2,)),
            **{key + "_shift": x[key]["shift"] for key in "qkv"},
            q_spectral_bound="implied",
            k_spectral_bound="implied",
            score_scale=self.pin(at, "boost"),
            v=N("clamped", bits=x["v"]["bits"], saturating_bits=x["v"]["top"], flag="none"),
            softmax=self.blockwise(curve(x["exp"]), own_chunk="blocks", rescale_factors=weights),
            pv_scale=self.pin(at, "o", heads, 4, (), ("inner", "kv_heads")),
            **self.averaged(),
            out=N("Linear", weights=self.weights("o")),
            out_scale=self.pin(at, "weight"),
            norm=self.norm(at, "inner"),
        )
        by_turns = lambda yes, no: cases((at + "/turns", yes), (f"!{at}/turns", no))
        if not self.far:
            return changed(own, pos=by_turns(self.rope, "none"))
        late = N("log_position", scale=("real", 1, -1), floor=self.chunk)
        far = changed(own, temperature=("once", "heats", cases((HEATS, late), ("!" + HEATS, "none"))))
        near = (changed(y, mask=N("chunked", length=self.chunk)) for y in (changed(own, pos=self.rope), far))
        return cases((f"mask/{at}/far", far), (f"mask/{at}/near", by_turns(*near)))  # A far layer doesn't turn.

    def neurons(self, at, name, mask, key):
        half, masks = self.kind["halves"][bool(name)], in_parts(self.c, mask, key, GROUP)
        return self.node(
            "MLP",
            hidden=count(GROUP, masks, self.rooms[key]),
            gated=True,
            gate_up=self.coded,
            gate_scale=self.groups(at, name + "times", masks),
            act=self.node("piecewise_bits", steps=half["stages"], coefs=self.groups(at, name + "silu", masks)),
            shift=half["shift"],
            down=self.node("Linear", weights=self.weights("down")),
            down_scale=self.groups(at, name + "counts", masks),
        )

    def layer(self, at):
        dense = self.neurons(at, "", at.removesuffix("ints") + "dense", "dense")
        last = dict(residual_scale=self.pin(at, "keep"), norm=self.norm(at, "outer"))
        experts = self.node(
            "MoE",
            experts=count(4 * self.c["cards"], ["expert0"], self.rooms["experts"]),
            top_k=1,
            weight="on_input",
            router=self.node("Linear", weights=self.weights("router")),
            gate=curve(self.kind["router"]["sigmoid"], self.kind["router"]["bits"]),
            expert=self.neurons(at, "routed_", "routed0", "neurons"),
            shared=dense,
            **last,
        )
        return items([self.attention(at), cases((f"mask/{at}/plain", changed(dense, **last)), (f"mask/{at}/experts", experts))])


class Hybrid(Family):
    def view(self):
        first = free("pin", Word("model/super/start_epsilon", epsilon_range("start")))
        start = self.node("Embedding", weights=self.embedding, norm=self.norm(first))
        return self.model("layer", embedding=start, head=self.node("Head", input="codes", weights=self.head_weights, **self.head))

    def norm(self, eps):
        return self.node("RMSNorm", out=self.format("uint", quick.STREAM.bits), overflow="clamp_high_bits", eps=eps)

    def pin(self, at, key, masks=(), *more):
        """A tensor among the weights."""
        digits, form, bound, _ = quick.WEIGHTS[key]
        low, high = (256**digits // 255 * n for n in (-128, 127))
        own = (0, bound) if form == "count" or key == "floor" else (-bound, bound) if form == "entry" else (low, high)
        return free("pin", Word(f"{at}/{key}", own, tuple("mask/" + x for x in masks), *more))

    def linear(self, key, name="Linear"):
        digits, _, bound, code = quick.WEIGHTS[key]
        own = dict(weights=self.format("bytes", digits), ref_row_norm=bound or 64 * 128 * 257)
        if code:
            return self.node("CodedLinear", input=self.format("uint", code.bits), bytes=len(code.coefs), **own)
        return self.node(name, **own)

    def last(self, at, kind):
        return dict(residual_scale=self.pin(at, quick.LAST[kind] + "_keep"), norm=self.norm(self.pin(at, quick.LAST[kind] + "_least", (), 8, ())))

    def layer(self, at):
        N, c, rooms, on = self.node, self.c, self.rooms, lambda kind: f"mask/{at}/{kind}"
        by_format = lambda high, low: cases((on("wide"), high), (on("narrow"), low))
        heads = lambda key, n=1: self.pin(at, key, ["group", "member0"], 2 * n, (), ("outer", "groups"))
        high, low = (self.last(at, MIXERS[x]) for x in ("wide", "narrow"))
        mixer = N(
            "Mamba2",
            heads=count(2, ["group", "member0"], rooms["groups"] * rooms["members"]),
            groups=c["cards"] if self.far else count(1, ["group"], rooms["groups"]),
            head_dim=quick.CHANNELS,
            state=quick.STATES,
            conv=quick.TAPS,
            precision=by_format("high", "low"),
            in_proj=self.linear("x"),
            out_high=self.linear("wide_out"),
            out_low=self.linear("out"),
            act="silu_tables",
            dt_scale=heads("step_scale"),
            gate_scale=heads("z_scale", quick.CHANNELS),
            state_floor=heads("floor"),
            norm_eps=("once", "groups", free("pin", Word("model/super/group_epsilon", epsilon_range("group")))),
            scan="extended" if c.get("join", {}).get("scan") else "standard",
            **{key: by_format(high[key], low[key]) for key in high},
        )
        attention = N(
            "Attention",
            heads=count(4, ["query0", "key_head"], rooms["queries"] * rooms["key_heads"]),
            kv_heads=count(1, ["key_head"], rooms["key_heads"]),
            head_dim=HEAD,
            q=self.linear("q"),
            kv=self.linear("k"),
            qkv_out=[self.format("int", x.bits + 1) for x in (quick.QUERY, quick.KEY, quick.VALUE)],
            out=self.linear("o"),
            pos="none",
            softmax=self.blockwise("exp", own_chunk="whole"),
            **self.last(at, "*"),
        )
        each = lambda key: self.pin(at, key, ["expert"], c["cards"], ())
        experts = N(
            "MoE",
            experts=count(c["cards"], ["expert"], rooms["experts"]),
            top_k=count(1, ["pick"], min(rooms["picks"], c.get("most_picks", 22))),
            router="sigmoid",
            router_proj=self.linear("router"),
            router_scale=each("router_scale"),
            selection_bias=True,
            normalize="chosen",
            gain=each("expert_scale"),
            latent=rooms["latent"],
            latent_in=self.linear("latent"),
            latent_out=self.linear("routed_out"),
            expert=N(
                "MLP",
                hidden=count(grain := c.get("grain", 256), ["m0"], rooms["neurons"] // grain * grain),
                act="relu2_routed",
                up=cases((on("two_bytes"), self.linear("up")), (on("three_bytes"), self.linear("finer_up"))),
                neuron_scale="private",
                down=self.linear("down", "PackedLinear"),
            ),
            shared=N(
                "MLP",
                hidden=count(256, in_parts(c, "s0", "shared", 256), rooms["shared"]),
                act="relu2_shared",
                up=self.linear("shared_up"),
                down=self.linear("shared_down"),
                out_scale=self.pin(at, "shared_down_scale", ["d0"], c["channels"], ()),
            ),
            **self.last(at, "E"),
        )
        second = cases((on("attention"), attention), (on("experts"), experts))
        return cases((on("state_space"), items([mixer, second])), (on("through"), items([second])))


class General(Family):
    def view(self):
        start = self.node("Embedding", weights=self.embedding, norm=self.norm("start/wide", "outer"))
        last = free("hot", Word("model/wide/last", (0, self.rooms["width"] // self.c["channels"] - 1)))
        head = self.node("Head", input="values", weights=self.head_weights, **self.head)
        return self.model("block", embedding=start, bias_block=last, head=head)

    def norm(self, at, name):
        return self.node(
            "RMSNorm",
            out=self.format("int", CODES[self.own["code"]].bits),
            overflow="clamp_high_bits",
            eps=self.pin(at, name + "_eps"),
            min_rms=self.pin(at, name + "_floor"),
            residual_gain="none" if name == "inner" else self.pin(at, "gain"),
        )

    def linear(self, key):
        return self.node("Linear", weights=self.weights(key), ref_row_norm="implied")

    def coded(self, name):
        own = dict(input=self.format("int", CODES[name].bits), bytes=CODES[name].features, weights=self.format("int", 8))
        return self.node("CodedLinear", **own, ref_row_norm="implied")

    def factor(self, at, x):
        both = {key: self.pin(at, f"{x}_{key}") for key in ("eps", "target")}
        if x in "qk":
            on = self.node("HeadNorm", **both, weight=self.heads(at, x + "_weights", HEAD), norm_groups=self.heads(at, x + "_together", None))
        else:
            on = self.node("OutNorm", **both, stats=self.linear("second_" + x), parallel=self.pin(at, "aside") if x == "o" else "none")
        return cases((f"mask/{at}/{x}", on), (f"!mask/{at}/{x}", self.node("Scale", by=self.pin(at, "plain_" + x))))

    def heads(self, at, key, *row):
        return self.pin(at, key, ["wide_head0"], 4, row)

    def mask(self, at):
        least, most = self.c.get("fixed", 1), self.chunk - 1
        own = ("or", ("causal", self.node("window", length=("upto", least, most, 1)))) if least <= most else "causal"
        lost = loss(self.own["limits"]["score"], self.own["layers"][0]["exp"]["low"])
        return free("window", Word(at + "/far", (least, most), unit=lost), own) if "fixed" in self.c else own

    def layer(self, at):
        N, c, rooms, [kind] = self.node, self.c, self.rooms, self.own["layers"]
        heads, norms = count(4, ["wide_head0"], rooms["heads"]), {x: self.factor(at, x) for x in NORMED}
        rope = N("RoPE", rotation="private", amplitude="private", table="recurrence", head_sets=2)
        attention = N(
            "Attention",
            heads=heads,
            kv_heads=heads,
            head_dim=HEAD,
            qkv=self.coded(self.own["code"]),
            first_kv=self.weights("first_k"),
            q_norm=norms["q"],
            k_norm=norms["k"],
            pos=cases((at + "/still", "none"), *((f"{at}/pick@{j}", ("once", f"angles{j}", rope)) for j in range(2))),
            q_scale=self.heads(at, "q", HEAD // 2),
            k_scale=self.heads(at, "k", HEAD // 2),
            v_out=self.format("int", kind["v"]["bits"]),
            pair_mixing=self.heads(at, "join", 2),
            mask=self.mask(at),
            softmax="exp",
            pv_scale=self.heads(at, "o"),
            **self.averaged(),
            out=self.linear("o"),
            out_norm=norms["o"],
            norm=self.norm(at, "inner"),
        )
        dense = in_parts(c, at + "/dense", "dense", GROUP)
        both = lambda key, f=lambda v: v: (f(self.groups(at, key, dense)), f(self.groups(at, "routed_" + key, ["wide_group"])))
        words = dict(gate_scale=both("times"), act=both("silu", lambda v: N("piecewise_bits", coefs=v)), tile_scale=both("loudness"))
        each = lambda key: self.pin(at, key, ["wide_expert"], c["cards"], ())
        router = N(
            "Router",
            proj=self.linear("router"),
            max_top_k=rooms["ranks"],
            logit_bias=each("bias"),
            logit_offset=self.pin(at, "lift"),
            sigmoid_rank_weight=self.pin(at, "by_sigmoid"),
            selection_bias=each("bonus"),
            routing_coefs=self.pin(at, "rule", (), 7, (rooms["ranks"],), ("spare", 1)),
        )
        tiles = N(
            "TiledMLP",
            tile=GROUP,
            dense_tiles=count(1, dense, rooms["dense"] // GROUP),
            experts=count(c["cards"], ["wide_expert+"], rooms["ranked"]),
            expert_tiles=count(1, ["wide_group+"], rooms["neurons"] // GROUP),
            top_k=count(1, [at + "/experts", at + "/chosen"], rooms["ranks"], 0),
            gate_up=self.coded(kind["inner"]["code"]),
            **{name + key: x for key, own in words.items() for name, x in zip(("", "expert_"), own)},
            down=self.linear("down"),
            out_norm=norms["down"],
            router=router,
            residual_scale=self.pin(at, "keep"),
            norm=self.norm(at, "outer"),
        )
        return items([attention, tiles])


KINDS = dict(ints=Transformer, super=Hybrid, wide=General)


def families(c):
    return [x for x in ("ints", "super", "gained", "wide") if x in c["usual"] and x in c.get("families", c["usual"]) and classes.serves(c, x)]


def viewed(c):
    return [x for x in families(c) if x in KINDS]


def reading(v, value, numbers):
    """What words hold under a view. value(name) is the sum of a run, and numbers(lever, word, idle) a field's value."""
    read, on = lambda x: reading(x, value, numbers), lambda h: 1 - value(h[1:]) if h[0] == "!" else value(h)
    match v:
        case "count", unit, masks, *_:
            return unit * prod(map(value, masks))
        case "cases", pairs:
            return read(next(x for h, x in pairs if on(h)))
        case "stack", pairs:
            return items([read(x) for h, x in pairs if on(h)])
        case "free", idle, lever, word:
            return numbers(lever, word, idle)
        case "once", home, x:
            return ("once", home, y) if "private" in parts(y := read(x)) else y
        case "node", name, fields:
            return "node", name, tuple((key, read(x)) for key, x in fields)
        case "list", inner:
            return items([*map(read, inner)])
    return v


def views(c):
    """By family. One that no scheme names has none."""
    return {x: x in KINDS and KINDS[x](c, x).view() for x in families(c)}
