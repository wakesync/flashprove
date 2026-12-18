# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""What each scheme offers beyond types: single values, roles, forms of layers and ties (spec/MODELS.md). limits.py has sizes."""

import re
from collections import defaultdict
from fractions import Fraction

from statement import budgets, constants, safeguards, spec
from statement.spec import Error, get, kind, options, shown
from statement.values import fields_of

coded = "CodedLinear(input = {}, bytes = {}, weights = {}, ref_row_norm = {})".format
linear = "Linear(weights = {}, ref_row_norm = {})".format
ENDS = """Embedding.weights = range(-4227200, 4226943)
Head.shift = 11
Head.max_logit = 2078277632
blockwise.chunk = 8192
blockwise.block = 2048
blockwise.rescale_bits = 22
blockwise.guard_bits = 5"""
# By road, lines "places = values". Toys needn't keep those behind the empty line.
OFFERED = dict(
    int_transformer="""MoE.top_k = 1
MLP.gated = True
CodedLinear.weights = int(8)
Attention.first_kv = int(23)
Attention.out.weights MLP.down.weights = int(8..10)
MoE.router.weights = int(9..16)
Head.proj.weights = int(8..15)
Attention.v.flag = none | signed
Attention.norm.residual_gain MoE.expert.norm MoE.shared.norm MoE.expert.residual_scale MoE.shared.residual_scale = none
log_position.scale = 1e-1
log_position.offset = 1
""",
    keygen="""Embedding.weights = int(15..23)
CodedLinear.nonlinearity_bound = standard
RoPE.table = nearest
RoPE.scaling = none
Attention.score_scale Head.scale = 1
Attention.min_reciprocal = 0
clamped.flag = signed | symmetric
Attention.v.flag = signed

Head.proj.weights = int(8)""",
    commit_proof=f"""CodedLinear.nonlinearity_bound clamped.flag = none
Attention.q_spectral_bound Attention.k_spectral_bound = implied

{ENDS}
RoPE.table = recurrence
CodedLinear.max_sum = 7900000
Embedding.norm.target_norm MLP.norm.target_norm MoE.norm.target_norm = 110592
Attention.norm.target_norm = 122880
Embedding.norm.shift Attention.q_shift Attention.k_shift = 24
Attention.norm.shift = 29
MLP.norm.shift MoE.norm.shift = 37
Embedding.norm.code = code11x3
Attention.norm.code = code11x2
Embedding.norm.out.saturating_bits MLP.norm.out.saturating_bits MoE.norm.out.saturating_bits = 4
Attention.norm.out.saturating_bits = 5
Attention.v_shift = 8
Attention.v = clamped(bits = 15, saturating_bits = 6, flag = none)
curve = exp16(shift = 17)
blockwise.rescale_factors = {[1 << 22 - i for i in range(23)]}
Attention.out MLP.down = Linear(weights = int(10))
MLP.act.steps = {[[3, 15]] + [[1, k] for k in (16, 16, 16, 17, 17, 18, 18, 18, 18, 19, 19)]}
MLP.shift = 22
MoE.router = Linear(weights = int(16))
MoE.gate = sigmoid11(shift = 32)
Head.proj = Linear(weights = int(15))
Head.mask_bits = 31""",
    int_hybrid=f"""RMSNorm.out = uint(14)
Head.weights = int(15)
Mamba2.head_dim = 64
Mamba2.state = 128
Mamba2.conv = 4
Mamba2.in_proj Attention.q MoE.shared.up = {coded("uint(12)", 3, "bytes(1)", 3680)}
Mamba2.out_high = {linear("bytes(3)", 9955842)}
Mamba2.out_low Attention.out = {linear("bytes(2)", 262144)}
Attention.kv = {linear("bytes(2)", 2105344)}
Attention.qkv_out = [int(12), int(13), int(15)]
MoE.router_proj = {linear("bytes(2)", 260800)}
MoE.selection_bias = True
MoE.latent_in = {linear("bytes(2)", 23000)}
MoE.latent_out = {linear("bytes(2)", 131072)}
MoE.expert.up = {coded("uint(11)", 2, "bytes(1)", 979)} | {coded("uint(11)", 3, "bytes(1)", 845)}
MoE.expert.act = relu2_routed
MoE.shared.act = relu2_shared
MoE.expert.neuron_scale = private
MoE.expert.down = Packed{linear("bytes(1)", 4100)}
MoE.shared.down = {linear("bytes(2)", 196608)}
MoE.expert.out_scale MoE.shared.neuron_scale = none

{ENDS}
MoE.latent = 1024""",
    int_general=f"""RMSNorm.out = int(11)
Head.weights Attention.v_out = int(15)
Attention.qkv = {coded("int(11)", 3, "int(8)", "implied")}
TiledMLP.gate_up = {coded("int(11)", 2, "int(8)", "implied")}
Attention.first_kv = int(23)
Attention.out.weights Attention.out_norm.stats.weights TiledMLP.down.weights = int(10)
TiledMLP.out_norm.stats.weights = int(8)
Router.proj.weights = int(16)
Attention.norm.residual_gain TiledMLP.out_norm.parallel = none
RoPE.head_sets = 2
TiledMLP.tile = 128

{ENDS}
Router.max_top_k = 8""",
    bf16="""relu2.min_step_bits = 20
relu2.clamp_bits = 15
Mamba2.head_dim = 64
Mamba2.state = 128
Mamba2.conv = 4
Mamba2.bc_bits = 14
Mamba2.dt_clamp = [-40, 32768]
Mamba2.decay_cutoff = 24
Mamba2.gate_grid_bits = 29
Mamba2.norm.dim = width
""",
)
DUE = "Embedding.norm.residual_gain MLP.norm.residual_gain MoE.norm.residual_gain TiledMLP.norm.residual_gain MoE.shared.out_scale Attention.out_norm.parallel"
ONE = dict(  # one value in a model
    int_transformer="Attention.heads Attention.kv_heads MoE.experts turns blockwise.chunk inner.max_sum outer.code still.temperature",
    commit_proof="MoE.expert.hidden",
    int_hybrid="Attention.heads Attention.kv_heads Attention.softmax MoE.experts MoE.top_k MoE.latent MoE.expert.hidden MoE.shared.hidden Mamba2.heads Mamba2.groups Mamba2.norm_eps Mamba2.scan",
    int_general="Attention.heads TiledMLP.experts TiledMLP.expert_tiles Router.max_top_k",
)
SHARED = "pos", "temperature", "norm_eps"
WITHIN = {  # public numbers in int_hybrid
    "Mamba2.dt_scale": (-31, 31),
    "Mamba2.gate_scale": (-64, 64),
    "Mamba2.state_floor": (0, 9),
    "Mamba2.norm_eps": (2**20, 2**33 - 1),
    "MoE.gain": (-640, 640),
    "MLP.out_scale": (-3900, 3900),
    "Mamba2.norm.eps Attention.norm.eps MoE.norm.eps": (0, 2**22),
    "Attention.residual_scale MoE.residual_scale": (-256, 256),
}
LAYERS = dict(
    int_transformer="Attention MLP, Attention MoE",
    int_hybrid="Mamba2 Attention, Mamba2 MoE, Attention, MoE",
    int_general="Attention TiledMLP",
    bf16="Attention MLP, Attention MoE",
    mixed="Attention MLP, Attention MoE, Mamba2 MLP, Mamba2 MoE, Attention, Mamba2",
)
SINGLE = dict(top_k=1, router="sigmoid", selection_bias=False, weight="on_input", gain="none", shared_gain="none", input_gains="none")
LATENT = dict(router="sigmoid_lut", selection_bias=True, normalize="chosen", weight="on_output", gain="private", shared_gain="private", input_gains="separate")


def lacks(place, x, offered, beside=""):
    return f"{place} = {shown(x)[:80]} isn't offered{f' {beside}' * bool(beside)}; offered: {offered}"


def flat(x):
    return [z for y in x for z in flat(y)] if type(x) is list else [x] * (type(x) is int)


class Family:
    """Its values at all places, by their paths from each constructor above them."""

    def __init__(self, m, s, lenient):
        self.m, self.written, self.values, self.nodes = m, defaultdict(list), defaultdict(list), defaultdict(list)
        self.place = lambda x, i: spec.placed(x, i, s, m, lenient)
        self.blocks = [(i, x) for i, forms in enumerate(spec.places(m)) for x in dict.fromkeys(x for form in forms for slot in form for x in slot)]
        same = lambda x: all(kind(y) != "by_layer" for y in spec.parts(x))
        alike = {x: same(x) for _, x in self.blocks}
        for i, x in [(None, x) for _, x in m.fields[2][:-1] if kind(x) == "node"] + [*dict.fromkeys((i * (not alike[x]), x) for i, x in self.blocks)]:
            self.walk(self.place(x, i), [])

    def each(self, x):
        return [z for y in options(x) for z in (self.each(self.place(self.m.once[y[1]], 0)) if kind(y) == "var" and y[1] in self.m.once else [y])]

    def walk(self, x, above):
        self.nodes[x[1]].append(x)
        for key, y in x[2]:
            for path in (paths := [f"{z}.{key}" for z in (*above, x[1])]):
                self.add(path, y)
            [self.walk(z, paths) for z in self.each(y) if kind(z) == "node"]

    def add(self, path, *found):
        self.written[path] += found
        self.values[path] += (y for x in found for y in self.each(x) if kind(y) not in ("file", "by_layer"))


def single(F, road, toy):
    for line in filter(None, ("Attention.head_dim = 128\n" + (OFFERED[road].partition("\n\n")[0] if toy else OFFERED[road])).splitlines()):
        paths, _, due = line.partition(" = ")
        spread = re.sub(r"int\((\d+)\.\.(\d+)\)", lambda x: " | ".join(f"int({n})" for n in range(int(x[1]), int(x[2]) + 1)), due).split(" | ")
        yield from ((shown(x) in spread, lacks(path, x, due, f"in {road}")) for path in paths.split() for x in F.values[path])
    for path in ONE.get(road, "").split():
        own = {shown(x): x for x in F.written[path]}
        once = all(kind(x) == "var" or not any(map(spec.is_open, spec.parts(x))) for x in own.values())
        yield len(own) < 2 and once, f"{path} has one value in a model, a literal or a variable"


def common(F, s, road, toy):
    m, most = F.m, spec.depth(F.m)
    used, vocab, start = get(m.fields, "used_tokens"), get(m.fields, "vocab"), spec.start(s)
    yield type(used) is str or used < vocab, lacks("used_tokens", used, "all, private or a number under vocab")
    yield start == "any" or start < vocab, lacks("start_token", start, "any, or a token under vocab")
    yield start != "any" or road == "bf16" and (toy or not spec.mixes(m.fields)), lacks("start_token", start, "a token", "in integers or beside Mamba2")
    forms = LAYERS["mixed" if spec.mixes(m.fields) else road].split(", ")
    for form in (x for own in spec.places(m) for x in own):
        names = [a[1] + "".join(f" {x[1]}" for x in filter(None, [b])) for a in form[0] for b in [*form, [None]][1]]
        odd = [x for x in names if x not in forms] + ["three blocks"] * (len(form) > 2)
        yield not odd, f"layers: the layer [{odd and odd[0]}] isn't offered in {road}; offered: {', '.join(f'[{x}]' for x in forms)}"
    yield from ((x != "none", f"{path} is due") for path in DUE.split() for x in F.values[path])
    read = defaultdict(set)
    for i, x in F.blocks:
        [read[y[1]].add(i) for y in spec.parts(x) if kind(y) == "by_layer"]
    for x, layers in read.items():
        if x[0] == "list" or x[1] in s.files:
            found, none = spec.at(x, None, s), "none" if x[0] == "list" else []
            yield len(found) == most and all(i in layers or y == none for i, y in enumerate(found)), (
                f"by_layer has an entry for each of {most} layers, which is none (in a file []) where nothing reads it"
            )
    for x in F.nodes["Attention"] + F.nodes["Mamba2"]:
        a, b = get(x, "heads"), get(x, key := "groups" if x[1] == "Mamba2" else "kv_heads")
        yield not type(a) is type(b) is int or a % b == 0 or dict(x[2]).get("kv_map") == "private", f"{x[1]}.heads is a multiple of {key}"
    exact = lambda x: x[1] * Fraction(10) ** x[2]
    reals = (y for x in (m.fields, *m.once.values()) for y in spec.parts(x) if kind(y) == "real")
    yield all(x[1] < 10**15 > exact(x) for x in reals), "a decimal has at most 15 digits, and is under 1e15"
    yield all(kind(y) != "or" for x in F.nodes["RoPE"] for _, y in x[2]), "RoPE's fields take no choice"
    yield all(kind(y) != "by_layer" for x in spec.nodes(m.fields, "RoPE") for y in spec.parts(x)), "RoPE takes no by_layer"
    yield all(x == "none" or exact(x) > 1 for x in F.values["RoPE.theta"]), "RoPE.theta is over 1"
    for factor, low, high in ([exact(y) for _, y in x[2][:3]] for x in F.nodes["llama3"]):
        yield factor >= 1 <= (high - low) * 10**9, "llama3: factor is at least 1, and high_freq_factor at least 1e-9 over low_freq_factor"
    for path in "MLP.gate_scale", "TiledMLP.gate_scale", "TiledMLP.expert_gate_scale":
        yield all(x and 96 % x == 0 for x in flat(F.values[path])), f"{path} has divisors of 96"
    for x in (x for own in [*F.nodes.values()] for x in own if road != "bf16"):
        odd = [key for key, y in x[2] for z in options(y) if kind(z) == "var" and z[1] in m.once and key not in SHARED and "size" not in fields_of(x)[key].types]
        yield not odd, f"{x[1]}.{odd and odd[0]}: a variable isn't offered here; offered: for sizes, {', '.join(SHARED)}"
    lines = [*m.requires, *s.requires]
    framed = road != "bf16" and dict(m.fields[2]).get("range_check") != "keygen"
    yield framed or not lines, "require isn't offered in bf16 or beside range_check = keygen"
    yield road == "int_transformer" and F.nodes["blockwise"] or all(x[1] != "causal_layer" for x in lines), "causal_layer is offered in int_transformer beside blockwise alone"
    for x in (F.nodes["TiledMLP"] + F.nodes["MLP"] * (road == "int_transformer")) * any(y[1] == "weights" for y in lines):
        own = dict(x[2]) | dict(get(x, "act")[2])
        n, public = own.get("hidden") or own["dense_tiles"], any(own.get(key, "private") != "private" for key in ("gate_scale", "down_scale", "tile_scale", "coefs"))
        costs = [p * (1 + 2 * budgets.up(g, 32)) for p, g in budgets.parted(n * 128 ** ("tile" in own))] if public and type(n) is int else []
        yield costs[:1] == sorted(costs)[:1], f"require weights isn't offered beside public numbers by group at the size {n}, whose fewest parts aren't the cheapest"
    [F.place(x, None) for x in lines]


def by_context(F, toy):
    """Frames in integers have their forms by the context."""
    context = get(F.m.fields, "context")
    due = {"Attention.pv_shift": 40 + 3 * (context > 1024), "Attention.min_reciprocal": 18 * (context > 1024)}
    due["Mamba2.scan"] = "extended" if context > 8192 else "standard"
    for path, y in due.items():
        yield from ((toy or x == y, lacks(path, x, y, f"at context = {context}")) for x in F.values[path])
    for x in F.values["Attention.softmax"]:
        yield toy or (x[:2] == ("node", "blockwise")) == (context > 8192), "Attention.softmax is blockwise just if context is over 8192"


def int_transformer(F, s, toy):
    road, heads = get(F.m.fields, "range_check"), F.nodes["Attention"]
    F.add("turns", *(y for x in F.written["Attention.pos"] for y in options(x) if y != "none"))
    F.add("inner.max_sum", *F.written["Attention.qkv.max_sum"], *F.written["MLP.gate_up.max_sum"])
    F.add("outer.code", *(get(x, "code") for x in F.nodes["RMSNorm"] if get(x, "residual_gain") != "none"))
    F.add("still.temperature", *(get(x, "temperature") for x in heads if "none" in F.each(get(x, "pos"))))
    F.add("curve", *(get(x, "curve") if x[1] == "blockwise" else x for x in F.values["Attention.softmax"]))
    yield toy or not F.nodes["bit_curve"], "bit_curve is offered in toys alone, beside their parameters"
    yield from single(F, road, toy)
    if road == "keygen":
        yield not s.union and not any(map(spec.is_open, spec.parts(F.m.fields))), "range_check = keygen takes a lone model in which only weights are private"
        yield not F.nodes["piecewise_bits"], "piecewise_bits isn't offered beside range_check = keygen; offered: piecewise"
        yield all((get(x, "q_spectral_bound") == "none") == (get(x, "k_spectral_bound") == "none") and "implied" not in dict(x[2]).values() for x in heads), (
            "beside range_check = keygen, q_spectral_bound and k_spectral_bound are both numbers or both none"
        )
    else:
        yield not F.nodes["piecewise"], "piecewise isn't offered beside range_check = commit_proof; offered: piecewise_bits"
        yield from by_context(F, toy)
    for x in F.nodes["RMSNorm"]:
        bits, code = get(get(x, "out"), "bits"), get(x, "code")
        yield type(bits) is not int or bits == int(code[4:-2]) + 3, lacks("RMSNorm.out.bits", bits, int(code[4:-2]) + 3, f"beside {code}")
    yield all("none" not in (get(x, "norm"), get(x, "residual_scale")) for _, x in F.blocks if x[1] == "MLP"), "an MLP in a layer has residual_scale and norm"
    yield all(get(get(x, "expert"), "down") == get(get(x, "shared"), "down") for x in F.nodes["MoE"]), "MoE: expert and shared have one format of down"
    for x in F.nodes["Head"]:
        plain = get(x, "proj")[1] == "Linear"
        yield plain == (get(x, "max_logit") != "none"), "Head.max_logit is written just beside proj = Linear"
        yield not plain or shown(get(get(x, "proj"), "weights")) != "int(8)", "Head.proj = Linear takes int(9..15)"
    chunk = [*F.values["blockwise.chunk"], "none"][0]
    yield len(F.nodes["blockwise"]) in (0, len(heads)), "all Attention of a model has blockwise, or none has"
    yield chunk == "none" or get(F.m.fields, "context") <= 32 * chunk, "context has at most 32 chunks (lower takes --context)"
    for x in F.nodes["RoPE"]:
        theta = get(x, "theta") != "none"
        yield theta != (get(x, "rotation") != "none"), "RoPE has theta or rotation"
        yield theta or get(x, "scaling") == "none", "RoPE.scaling isn't offered without theta"
        yield get(x, "table") != "nearest" or toy and road != "keygen" or theta and type(get(x, "amplitude")) is int, "table = nearest takes theta and one amplitude"
    for path in "RoPE.period", "chunked.length", "log_position.floor":
        yield from ((x == chunk, lacks(path, x, f"the chunk of blockwise, here {chunk}")) for x in F.values[path])
    for x in heads:
        pos, late, mask = (F.each(get(x, key)) for key in ("pos", "temperature", "mask"))
        yield pos == ["none"] or late == ["none"], "Attention.temperature isn't offered beside RoPE"
        yield chunk == "none" or pos == ["none"] or "causal" not in mask, "beside blockwise, RoPE takes mask = chunked"
        yield road != "keygen" or pos != ["none"] or mask == ["causal"], "beside range_check = keygen, pos = none takes mask = causal"
        if (y := get(x, "softmax"))[1] == "blockwise" and all(type(z) is not tuple for _, z in y[2][1:]):
            first = get(y, "rescale_factors")[:1]
            yield first == [1 << min(get(y, "rescale_bits"), 40)] or not first and get(y, "block") == chunk and "causal" not in mask, "blockwise.rescale_factors starts with 2^rescale_bits"
            yield chunk % get(y, "block") == 0, "blockwise.block divides chunk"
            yield dict(get(y, "curve")[2]).get("cells") != "none", "blockwise takes a curve in cells"
    for path, forms in ("curve", 2), ("MoE.gate", 1):
        for x in (dict(x[2]) for x in F.values[path] if x[1] == "bit_curve"):
            yield len({x[key] == "none" for key in ("cells", "pins", "lengths", "rule")}) == 1, "bit_curve has cells, pins, lengths and rule, or none of them"
            yield (x["out_bits"] != "none") == (forms == 1) and (forms == 2 or x["cells"] == "none"), "bit_curve has out_bits and no cells in MoE.gate, and no out_bits in softmax"
            yield type(x["forms"]) is tuple or len(x["forms"]) == forms, f"bit_curve has {forms} forms here"
            for form in (z for key in ("gates", "forms") if type(x[key]) is list for z in x[key]):
                rising = all(a[:2] < b[:2] for a, b in zip(form, form[1:]))
                yield rising and all(k in (0, 1, 2, 3, 6, 7, 8) and i >= 0 and c and (k in (1, 6, 8) or not i) for k, i, c in form), (
                    "bit_curve: a form has rising [kind, i, coefficient], of known kinds and without zeros"
                )


def int_hybrid(F, s, toy):
    yield from by_context(F, toy)
    long = {x == "extended" for x in F.values["Mamba2.scan"]} | {x != "exp" for x in F.values["Attention.softmax"]}
    yield len(long) < 2, "scan = extended and softmax = blockwise are offered together"
    for paths, (least, most) in WITHIN.items():
        yield from ((all(least <= x <= most for x in flat(F.values[path])), f"{path} lies from {least} to {most}") for path in paths.split())
    for x in F.nodes["Mamba2"]:
        most = 256 if "low" in F.each(get(x, "precision")) else 4096
        yield all(abs(y) <= most for y in flat(F.each(get(x, "residual_scale")))), f"Mamba2.residual_scale lies within {most} here"


def int_general(F, s, toy):
    yield from by_context(F, toy)
    yield all(get(x, "heads") == get(x, "kv_heads") for x in F.nodes["Attention"]), "Attention: kv_heads is heads in int_general"
    yield all(kind(get(x, "length")) in ("int", "upto") for x in F.nodes["window"]), "window takes a number or bounds in place"
    turns = {y for x in F.written["Attention.pos"] for y in options(x)} - {"none"}
    yield len(turns) < 3 and all(kind(x) == "var" and kind(F.m.once[x[1]]) == "node" for x in turns), "Attention.pos takes none and up to two variables with RoPE"
    block = get(F.m.fields, "bias_block")
    yield toy or block == "private" or 512 * block < spec.span(F.m, get(F.m.fields, "d_model"))[0], "bias_block lies under d_model / 512"


def is_norm(x, most):
    """A sum of four bf16 numbers, in steps of 2^-64."""
    left = x
    for _ in range(4):
        left &= (1 << max(left.bit_length() - 8, 0)) - 1
    return not left and 1 <= x <= (most - 1 << 64) + 1


def bf16(F, s, toy):
    m, norm = F.m, get(F.m.fields, "norm")
    sizes = [*m.bounds.values(), *(x[1:] for x in spec.parts(m.fields) if kind(x) == "upto")]
    yield all(x[2] == 1 for x in sizes), "in bf16 private sizes have no step"
    yield not s.union, "a union isn't offered in bf16"
    yield all(kind(x) != "or" or {*map(kind, x[1])} == {"int"} for x in F.written["Attention.heads"]), "Attention.heads: a choice has numbers alone"
    yield kind(get(norm, "dim")) == "str", "RMSNorm.dim takes no choice"
    eps, free = get(norm, "eps"), get(norm, "dim") == "private"
    yield eps == "private" if free else type(eps) is int or kind(eps) == "var" and m.once[eps[1]] == "private", (
        "RMSNorm.eps is a number or a variable beside dim = width, and private beside dim = private"
    )
    yield type(eps) is not int or is_norm(eps, spec.span(m, get(m.fields, "d_model"))[1]), "RMSNorm.eps is a sum of four bf16 numbers, from 1 to 2^64 (d_model - 1) + 1"
    yield len(m.once) == (kind(eps) == "var"), "in bf16 only sizes and eps are offered as variables"
    yield {*F.written["Mamba2.norm.eps"]} <= {"private"}, "Mamba2.norm.eps is private at each place"
    for x in F.nodes["Attention"]:
        own = [F.each(get(x, key)) for key in ("pos", "temperature", "scale")]
        yield own == [["private"]] * 3 or all("private" not in y for y in own), "Attention: pos, temperature and scale are private together"
        yield ["none"] in own[:2] or ["private"] in own, "Attention.temperature isn't offered beside RoPE"
        yield get(x, "kv_map") in ("grouped", "private" * (not F.nodes["chunked"])), "Attention.kv_map takes no choice, and isn't private beside chunked"
    yield all(get(x, "gated") == (get(x, "act") == "silu") for x in F.nodes["MLP"]), "MLP: silu is gated, and relu2 isn't"
    yield all(get(x, "act") == "silu" for _, x in F.blocks if x[1] == "MLP"), "relu2 is offered in a MoE with latent alone"
    for x in F.nodes["MoE"]:
        latent = get(x, "latent") != "none"
        for key, due in (LATENT if latent else SINGLE).items():
            yield get(x, key) == due, lacks(f"MoE.{key}", get(x, key), due, "with latent" if latent else "without latent")
        yield latent or "chosen" not in F.each(get(x, "normalize")), lacks("MoE.normalize", "chosen", "none, unit", "without latent")
        yield all((get(get(x, key), "act") == "silu") != latent for key in ("expert", "shared")), "MoE has relu2 with latent, and else silu"


def rules(s, toy, lenient):
    yield from (x for g in s.blocks for x in safeguards.sound(g))
    probes = spec.of_kind(s.blocks, "Probe").values()
    yield from ((shown(y := get(x, "weights")) == "bytes(2)", lacks("Probe.weights", y, "bytes(2)")) for x in probes)
    for m in s.families:
        if (road := get(m.fields, "numerics")) == "real":
            raise Error("numerics = real only describes a model (./fp lower writes a spec from a source)")
        if own := constants.named(m):
            yield lenient, f"the file 0x{own} is missing"
            continue
        yield dict(m.fields[2]).get("scales") != "private", "scales = private stands beside constants"
        F = Family(m, s, lenient)
        yield from common(F, s, road, toy)
        yield from globals()[road](F, s, toy)
        yield from single(F, road, toy)
        odd = spec.of_kind(s.blocks, "Saturation" if road == "bf16" else "Zero").values()
        yield from ((False, f"{x[1]} isn't offered in {road}") for x in odd)


def check(s, toy=False, lenient=False):
    """Notes, or the first thing that isn't offered. If lenient, files may be missing."""
    if why := next((why for holds, why in rules(s, toy, lenient) if not holds), None):
        raise Error(why)
    read = {name for g in s.blocks for name in (*g.reveal, *(spec.named(g.flag) if "flag" in g.reveal else ()))}
    return [f"{name} tells nothing, since neither reveal nor flag reads it." for g in s.blocks for name in g.items if name not in read]


def missing(s):
    return sorted(spec.files_in(s) - s.files.keys())
