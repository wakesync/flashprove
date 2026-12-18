# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""Membership on texts, and sources.

python3 tests/members.py [PROGRAM]    PROGRAM is Lean's, whose fits must answer alike. CASES=1 prints the cases.
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from statement import members, schemes, sources, spec, specified, weights
from statement.specified import ROOT

TEXT = {x.stem: x.read_text() for at in ("examples", "tests/full") for x in sorted(ROOT.glob(f"{at}/*.model"))}
FILES = dict(specified.load(ROOT / "examples/fastest.model").files)
FILES or TEXT.pop("fastest")  # Its constants may be left out.


def changed(text, changes):
    for old, new in changes.items():
        assert old in text, old
        text = text.replace(old, new)
    return text


def file(numbers):
    FILES[(own := spec.filed(numbers))[1]] = numbers
    return f"file(0x{own[1]})"


def read(text):
    return spec.filled(spec.paired(*spec.blocks(text, True))._replace(files=FILES))


def fit(own, other):
    number, found = members.fits(read(own), read(other))
    return number and [number, found]


def lowered(text, *how, **more):
    schemes.check(own := sources.lowered(read(text), *how, **more)[0], lenient=True)
    return own


def refused(words, f, *given, **more):
    try:
        sys.exit(f"taken: {words}\n{f(*given, **more)}")
    except spec.Error as why:
        assert words in str(why), (words, why)


# Sources as members of the examples
FAMILIES = dict(
    maverick=dict.fromkeys("bf16 bf16-alone bf16-private fastest hidden hidden-8K hidden-128K hidden-bf16 maverick-bf16 maverick-public".split(), 1),
    nemotron={"hidden": 2, "hidden-8K": 2, "hidden-128K": 2, "hidden-bf16": 1, "nemotron-public": 1},
)
DENSE = """model Dense { vocab = 90000 d_model = 4608 context = 16384 norm = RMSNorm(eps = 1e-5)
  a = Attention(heads = 40, kv_heads = 10, head_dim = 128, pos = RoPE(theta = 300000))
  m = MLP(hidden = 16896, act = silu, gated)
  layers = 40 * [[a, m]] }"""
TEXT["dense"], FAMILIES["dense"] = DENSE, {"hidden": 3, "hidden-8K": 3, "bf16-private": 1}
OWN, pairs = {}, []
for own, other in ((a, b) for a in FAMILIES for b in TEXT if b not in FAMILIES):
    found = [i for i, x in enumerate(members.tried(read(TEXT[own]), read(TEXT[other])), 1) if type(x[0]) is dict]
    assert found[:1] == [*filter(None, [FAMILIES[own].get(other)])], (own, other, found)
    if found:
        OWN[own, other] = spec.canonical(lowered(TEXT[own], like=read(TEXT[other])))
for (own, like), text in OWN.items():
    pairs += ((text, TEXT[other], fit(text, TEXT[other])) for other in TEXT if other not in FAMILIES and not {"fastest", "toy"} & {like, other})
    assert fit(text, TEXT[like])[0] == FAMILIES[own][like]
assert all(OWN[x.split("-")[0], x] == spec.canonical(read(TEXT[x])) for x in ("maverick-public", "maverick-bf16", "nemotron-public"))
assert "fastest" not in TEXT or OWN["maverick", "fastest"] == spec.full(read(TEXT["fastest"]))

# Members' texts: changes to the member, to the class, and whether it fits
M, N, G = TEXT["maverick-public"], OWN["nemotron", "hidden"], OWN["dense", "hidden-8K"]
ROPE, STACK = "RoPE(theta = 500000, amplitude = 2048, table = recurrence)", "12 * [[local, mlp], [local, moe], [local, mlp], [global, moe]]"
turn, curve = [[*x[1]] for x in members.turn(("real", 5, 5), "none")[1]], [12, [13, -1], *3 * [[1] + 14 * [0]]]
small = {"hidden = 8192": "hidden = 128", "hidden = 16384, ": ""}
pieces = small | {"piecewise_bits(": "piecewise(", "coefs = private": f"curves = {file([curve])}", "gate_scale = private": "gate_scale = 4"}
coefs = [3 * [43 * [1]]]
CASES = {
    (M, "hidden"): [
        ({}, {}, 1), ({"5120": "5632"}, {}, 1), ({"5120": "4864"}, {}, 0), ({"5120": "6144"}, {}, 0), ({"5120": "512"}, {}, 1), ({"12 *": "13 *"}, {}, 0),
        ({"1024": "1023"}, {}, 0), ({"262144": "131072", "202048": "all"}, {}, 0), ({"202048": "private"}, {}, 1), ({"202048": "all"}, {}, 1),
        ({"kv_heads = 8": "kv_heads = 10"}, {}, 0), ({"40, kv_heads = 8": "44, kv_heads = 8"}, {}, 0), ({"40, kv_heads = 8": "68, kv_heads = 4", "5120": "512"}, {}, 0),
        ({"40, kv_heads = 8": "64, kv_heads = 4", "5120": "512"}, {}, 1), ({"40, kv_heads = 8": "96, kv_heads = 8"}, {}, 0), ({"pos = none": "pos = none, heads = 32"}, {}, 0),
        ({"16384": "8448"}, {}, 1), ({"16384": "8576"}, {}, 0), ({"16384": "16300"}, {}, 0), ({"16384": "32768"}, {}, 0), ({"= 128, top": "= 160, top"}, {}, 0),
        ({"= 128, top": "= 120, top"}, {}, 0), ({STACK: "2 * [[local, mlp]] + 2 * [[global, moe]]"}, {}, 0), ({STACK: "[[local, moe], [global, mlp]]"}, {}, 1),
        ({"pos = none": "pos = " + ROPE.replace("500000", "10000")}, {}, 0), ({"pos = none": "pos = " + ROPE.replace("theta = 500000", f"rotation = {turn}")}, {}, 1),
        ({"pos = none": "pos = " + ROPE.replace("2048", str(64 * [2**42]))}, {}, 1), ({"pos = none": "pos = " + ROPE.replace("2048", "1024")}, {}, 0),
        ({"  rope = RoPE(theta = 500000": "  private rope = RoPE(rotation = private"}, {}, 1), ({"theta = 500000": "rotation = private"}, {}, 0),
        ({"500000": "5e5, scaling = llama3(factor = 8, low_freq_factor = 1, high_freq_factor = 4, original_context = 8192)"}, {}, 1),
        ({"recurrence": "nearest"}, {}, 0), ({"q_shift = 24": "q_shift = 25"}, {}, 0), ({"q_shift = 24": "q_shift = by_layer(48 * [24])"}, {}, 1),
        ({"q_shift = 24": f"q_shift = by_layer({file(48 * [24])})"}, {}, 1), ({"q_shift = 24": "q_shift = by_layer(47 * [24] + [25])"}, {}, 0),
        ({"q_scale = private": "q_scale = 3"}, {}, 1), ({"q_scale = private": f"q_scale = {file(40 * [64 * [3]])}"}, {}, 1),
        ({}, {"q_scale = private, k_scale = private, q_shift": "q_scale = 3, k_scale = private, q_shift"}, 0),
        ({"q_scale = private": "q_scale = 3"}, {"q_scale = private, k_scale = private, q_shift": "q_scale = 3, k_scale = private, q_shift"}, 1),
        ({"q_scale = private": f"q_scale = {file(40 * [64 * [3]])}"}, {"q_scale = private, k_scale = private, q_shift": "q_scale = 3, k_scale = private, q_shift"}, 0),
        ({"out_scale = private": "out_scale = 2"}, {"out_scale = private, norm = inner": "out_scale = 1 | 2, norm = inner"}, 1),
        ({"out = Linear(weights = int(10))": "out = Linear(weights = by_layer(48 * [int(10)]))"}, {}, 1), ({"out = Linear(weights = int(10))": "out = Linear(weights = int(9))"}, {}, 0),
        (pieces, {}, 0), ({"code11x3, residual_gain = private)\n": "code11x3, residual_gain = none)\n"}, {}, 0), ({}, {"max = 576": "max = 485"}, 0), ({}, {"max = 576": "max = 486"}, 1),
        ({}, {"[1792,": "[1599,"}, 0), ({}, {"[1792,": "[1600,"}, 1), ({}, {"[512, 384, 32]": "[512, 100, 32]"}, 0), ({"12 *": "11 *"}, {"[512, 384, 32]": "[0, 0, 0]"}, 1),
        ({}, {"checkpoints = 24": "checkpoints = 19"}, 0), ({}, {"row_scalars = 384": "row_scalars = 76"}, 0), ({}, {"private depth": "private 48 <= depth"}, 1),
        ({"12 *": "11 *"}, {"private depth": "private 48 <= depth"}, 0), ({}, {"private experts <= 512 step 32": "private experts = 64 | 128"}, 1),
        ({}, {"private experts <= 512 step 32": "private experts = 64 | 96"}, 0),
    ],
    (M, "maverick-public"): [
        ({}, {"theta = 500000": f"rotation = {file(turn)}"}, 1), (pieces, small | {"coefs = private": f"coefs = {file(coefs)}"}, 0),
        (small | {"coefs = private": f"coefs = {coefs}"}, small | {"coefs = private": f"coefs = {file(coefs)}"}, 1), (small, small | {"coefs = private": f"coefs = {file(coefs)}"}, 0),
        ({"shift = 29": "shift = by_layer(24 * [29, 28])"}, {"shift = 29": f"shift = by_layer({file(24 * [29, 28])})"}, 1), ({"202048": "202047"}, {}, 0),
    ],
    (N, "hidden"): [
        ({}, {}, 2), ({"2816": "2688"}, {}, 0), ({"= low": "= high"}, {}, 2), ({"bytes = 2, weights = bytes(1), ref_row_norm = 979": "bytes = 3, weights = bytes(1), ref_row_norm = 845", "2816": "2560"}, {}, 2),
        ({"ref_row_norm = 979": "ref_row_norm = 845"}, {}, 0), ({"groups = 8": "groups = 4"}, {}, 0), ({"heads = 128, groups = 8": "heads = 24, groups = 8"}, {}, 0),
        ({"heads = 128, groups = 8": "heads = 48, groups = 8"}, {}, 2), ({"32, kv_heads = 2": "36, kv_heads = 6"}, {}, 0), ({"512, top_k = 22": "16, top_k = 22"}, {}, 0),
        ({"top_k = 22": "top_k = 24"}, {}, 0), ({"  private v1\n": "", "= v1": "= 1048576"}, {}, 2), ({"  private v1\n": "", "= v1": "= private"}, {}, 0),
        ({"selection_bias, ": ""}, {}, 0), ({"[b1, b2]]": "[b1], [b2]]"}, {}, 0), ({}, {"max = 576": "max = 566"}, 0),
    ],
    (G, "hidden-8K"): [
        ({}, {}, 3), ({"softmax = exp": "mask = window(1024), softmax = exp"}, {}, 3), ({"softmax = exp": "mask = window(512), softmax = exp"}, {}, 0), ({"kv_heads = 40": "kv_heads = 20"}, {}, 0),
        ({"top_k = 0": "top_k = 2"}, {}, 3), ({"top_k = 0": "top_k = 9"}, {}, 0), ({"dense_tiles = 132": "dense_tiles = 131"}, {}, 0), ({"Scale(by = private)": "Scale(by = 7)"}, {}, 3),
    ],
    (OWN.get(("maverick", "hidden-128K")), "hidden-128K"): [
        ({}, {}, 1), ({"heads = 40": "heads = 48"}, {}, 0), ({", temperature = log_position(scale = 1e-1, floor = 8192)": ""}, {}, 1), ({", period = 8192": ""}, {}, 0),
        ({"floor = 8192)": "floor = 8192), mask = chunked(8192)"}, {}, 0), ({"[[b1, b2], [b1, b3]": "[[b4, b2], [b1, b3]"}, {}, 0), ({}, {"merge = 1536": "merge = 1487"}, 0),
        ({", [b1, b2], [b4, b3]]": "]"}, {}, 1), ({"[b4, b3]]": "[b1, b3]]"}, {}, 0),
    ],
    (OWN["maverick", "bf16"], "bf16"): [
        ({}, {}, 1), ({"131072": "65536"}, {}, 0), ({"heads = 40": "heads = 41"}, {}, 0), ({"apart": "joint"}, {}, 0), ({"\n}\n": "} prove M.V2"}, {"\n}\n": "} prove Bf16.long"}, 1),
        ({"\n}\n": "} prove M.V1"}, {"\n}\n": "} prove Bf16.long"}, 0), ({"\n}\n": "} prove M.V1"}, {}, 0),
    ],
    (TEXT["maverick-bf16"], "bf16-alone"): [
        ({}, {}, 1), ({"pos = none": "pos = RoPE(theta = 500000)"}, {}, 0), ({"500000": "10000"}, {}, 0), ({"RMSNorm(eps = 9": "RMSNorm(eps = private) # "}, {}, 0),
        ({"heads = 40": "heads = 41, kv_map = private"}, {"head_dim = 128": "head_dim = 128, kv_map = private"}, 1), ({}, {"kv_heads = kv_heads": "kv_heads = heads | kv_heads"}, 1),
        ({}, loose := {"head_dim = 128": "head_dim = 128, kv_map = private", "  private eps": "", "eps = eps": "eps = private, dim = private"}, 0),
        ({"head_dim = 128": "head_dim = 128, kv_map = private"}, loose, 0), ({"RMSNorm(eps = 9": "RMSNorm(eps = private, dim = private) # "}, loose, 0),
    ],
    (OWN.get(("nemotron", "hidden-bf16")), "hidden-bf16"): [({}, {}, 1), ({"groups = 8": "groups = 4"}, {}, 0), ({", b2]]": "]]"}, {}, 1), ({"top_k = 22": "top_k = 23"}, {}, 0)],
}
for (text, name), some in CASES.items():
    for a, b, number in some * bool(text):
        pairs.append((own := changed(text, a), other := changed(TEXT[name], b), found := fit(own, other)))
        assert (found or [0])[0] == number, (name, a, b, members.fits(read(own), read(other)))
assert fit(M, TEXT["hidden"]) == [1, dict(v1=5120, v2=40, v3=8, v5=128, v6=8192, v7=48)]
assert lowered(TEXT["maverick"], like=read(changed(TEXT["bf16-alone"], loose))) and not fit(TEXT["maverick-bf16"], TEXT["bf16-private"])
refused("a member is", fit, TEXT["hidden"], TEXT["hidden"])
refused("a member is", fit, changed(M, {"pos = none": "pos = none | rope"}), TEXT["hidden"])

# Sources give the listed classes, but for the family that has no source.
HEAD = "vocab = 262144 used_tokens = private context = 1024 norm = RMSNorm(eps = 1e-5) private depth <= 48 private kv_heads <= 32 private experts <= 512 private d_expert <= 8192"
CLASS = f"""model A {{ {HEAD} private d_model <= 5632 private heads <= 999
  a = Attention(heads = heads, kv_heads = kv_heads, head_dim = 128, pos = none | RoPE(theta = private))
  m = MLP(hidden = private <= 32768, act = silu | gelu, gated)
  e = MoE(experts = experts, top_k = 1, router = sigmoid, weight = on_input, expert = MLP(m, hidden = d_expert), shared = m)
  layers = depth * [[a, m | e]] }}
model B {{ {HEAD} private d_model <= 5120
  s = Mamba2(heads = private <= 128, head_dim = 64, state = 128, conv = 4, groups = private <= 8)
  a = Attention(heads = private <= 256, kv_heads = kv_heads, head_dim = 128, pos = none)
  e = MoE(experts = experts, top_k = private <= 24, router = sigmoid, normalize = chosen, gain = 5, latent = 1024,
          expert = MLP(hidden = d_expert, act = relu2), shared = MLP(hidden = private <= 8192, act = relu2))
  layers = depth * [[s, a | e] | [a | e]] }}
model C = A | B"""
LATE = "temperature = none | log_position(scale = 0.1, floor = 8192)"
far = {"1024 norm": "131072 norm", "private <= 8)": "8)", "none | RoPE(theta = private)": f"RoPE(theta = private) | none, mask = causal | chunked(8192), {LATE}"}
for name, changes in ("hidden", {}), ("hidden-8K", {"1024 norm": "8191 norm"}), ("hidden-128K", far):
    if name in TEXT:
        assert lowered(changed(CLASS, changes))[:3] == (own := read(TEXT[name]))._replace(families=own.families[:2])[:3], name
alone = {"1024": "8192", "48": "51", "= 32 ": "= 16 ", "512": "152", "<= 8192": "<= 9216", "5632": "6144", "999": "48", "32768": "18432", " | gelu": "", "shared = m": "shared = MLP(m, hidden = d_expert)"}
alone = changed(CLASS.partition("model B")[0], alone)
assert lowered(changed(alone, {"none | RoPE(theta = private)": f"RoPE(theta = 5e5) | none, {LATE}"}), "bf16") == read(TEXT["bf16-alone"])._replace(files={})
assert lowered(alone, "bf16") == read(TEXT["bf16-private"])._replace(files={})
public = lambda name, *how, **more: spec.canonical(lowered(re.sub("start_token = .*", "", TEXT[name]), *how, **more))
assert public("maverick", context=1024) == OWN["maverick", "maverick-public"] and public("maverick", "bf16", context=8192) == OWN["maverick", "maverick-bf16"]
assert public("maverick", "bf16") == OWN["maverick", "bf16"] and "int_general" in public("dense", context=1024)
assert fit(TEXT["nemotron-public"], spec.canonical(lowered(TEXT["nemotron"], context=1024)))
assert lowered(TEXT["hidden"]) == read(TEXT["hidden"])

E = "MoE(experts = 8, top_k = 2, router = softmax, normalize = chosen, expert = MLP(hidden = 1024, act = silu, gated))"
for numerics, changes, words in [
    ("int_transformer", {", gated": ""}, "MLP.gated"), ("int_transformer", {"gated": "gated, bias"}, "MLP.bias"), ("int_transformer", {"= 128": "= 64"}, "head_dim"),
    ("int_transformer", {"000)": "000), mask = window(512)"}, "mask"), ("int_transformer", {"000)": "000), qk_norm = norm"}, "qk_norm"), ("int_transformer", {"m]]": f"m], [a, {E}]]"}, "top_k"),
    ("int_transformer", {"[[a, m]]": "[a, a, m]"}, "layer"), ("int_transformer", {"vocab": "head_bias = true vocab"}, "head_bias"), ("int_hybrid", {}, "pos"),
    ("int_hybrid", {"RoPE(theta = 300000)": "none"}, "MLP"), ("int_general", {"000)": "000), mask = chunked(512)"}, "mask"), ("int_general", {"= 128": "= 512"}, "head_dim"),
    ("int_general", {"m]]": f"m], [a, {E.replace('expert =', 'gain = 2, expert =')}]]"}, "gain"), ("int_general", {"16896": "private <= 16896"}, "class"),
    ("int_general", {"m]]": "m], [Attention(a, pos = RoPE(theta = 5)), m], [Attention(a, pos = RoPE(theta = 6)), m]]"}, "two values"),
    ("bf16", {"silu": "gelu"}, "act"), ("bf16", {"m]]": f"m], [a, {E}]]"}, "top_k"), ("bf16", {"vocab": "residual_scale = 2 vocab"}, "residual_scale"),
    ("bf16", {"000)": "000), temperature = log_position(scale = 0.1, floor = 512)"}, "temperature"), ("bf16", {"000)": "000), mask = window(512)"}, "mask"),
    ("bf16", {"1e-5": "1.0"}, "eps"), ("fp8", {}, "numerics"),
]:
    refused(words, lowered, changed(DENSE, changes | {"= 10,": "= 8,"}), numerics, context=1024)
assert "top_k = 2" in spec.canonical(lowered(changed(DENSE, {"m]]": f"m], [a, {E}]]", "40 *": "20 *"}), context=1024))
refused("temperature", lowered, TEXT["maverick"], "int_transformer", like=read(changed(TEXT["maverick-public"], {"1024": "8192"})))
refused("public numbers", lowered, CLASS, like=read(changed(TEXT["hidden"], {"out_scale = private": "out_scale = 1"})))
assert lowered(CLASS, like=read(TEXT["hidden"]))
refused("context", lowered, DENSE, "int_general")
assert "vocab = 262144" in public("nemotron", context=1024)
deeper = changed(TEXT["hidden"], {"out_scale = private, norm = inner": "out_scale = by_layer(48 * [1]), norm = inner"})
assert fit(spec.canonical(lowered(changed(TEXT["maverick"], {"12 *": "11 *"}), like=read(deeper))), deeper)[0] == 1
refused("no converter", lowered, changed(TEXT["maverick"], {"silu": "gelu"}), like=read(M))

# A sketch in integers with common words is refused by the word. Its source is lowered.
SKETCH = {"  vocab": "  numerics = int\n  vocab", "eps = 1e-5": "eps = 7, out = int(10)"}
for name, scheme in ("maverick", "int_transformer"), ("nemotron", "int_hybrid"):
    refused("numerics = int isn't offered", read, sketch := changed(TEXT[name], SKETCH))
    refused(dict(maverick="silu isn't offered", nemotron="relu2 isn't offered")[name], read, sketch.replace("= int\n", f"= {scheme}\n"))
for text, changes, words in [
    (M, pieces, "piecewise isn't offered"), (M, {"act = act": "act = silu"}, "silu isn't offered"), (TEXT["hidden"], {"act = act": "act = silu | gelu"}, "silu isn't offered"),
    (M, {"weights = int(8)": "weights = int(16)"}, "weights = int(16) isn't offered"), (M, {"qkv = coded": "qkv = coded, weights = int(16)"}, "no field weights"),
    (M, {"clamped(bits = 14, saturating_bits = 5, flag = none)": "int(10)"}, "RMSNorm.out"), (M, {"q_scale = private": "scale = private"}, "no field scale"),
    (M, {"pos = none": "pos = none, temperature = log_position(scale = 205, floor = 8192)"}, "log_position"), (M, {"gate = sigmoid11(32)": "gate = sigmoid"}, "sigmoid isn't offered"),
    (M, (tied := {"gate_scale = private": "gate_scale = 1", "]]\n}": "]] require weights(pair = 3 * [9], last = 3 * [9]) }"}) | {"16384": "8448"}, "fewest parts"),
    (TEXT["nemotron-public"], {"uint(14)": "int(10)"}, "RMSNorm.out"), (TEXT["nemotron-public"], {"+ 4 * [[m, e]]\n": "+ 4 * [m, e]\n"}, "[Mamba2] isn't offered"),
    (TEXT["nemotron-public"], {"in_proj = coded": "in_proj = CodedLinear(coded, weights = int(16))"}, "Mamba2.in_proj"),
]:
    refused(words, lowered, changed(text, changes))
assert lowered(changed(M, tied)) and lowered(changed(TEXT["nemotron-public"], {"eps = private": "eps = 7", "gain = private": "gain = 5", "residual_scale = private": f"residual_scale = by_layer({file(48 * [1])})"}))

RULES = f"""constraints S for Maverick {{ tokenizer = file(0x{'ab' * 32})
  a = Probe(at = layer[9].input, pool = last_token, threshold = private) b = Probe(at = [layer[3].input, final], pool = any_token(window = 4, min_hits = 2), threshold = 4.5)
  c = Probe(at = final, pool = mean, threshold = private) q = Question(length = 9, expect = 3775) r = Regex("key", on = prompt) t = Regex(private(states = 64), on = reply)
  k = Classifier(prompt_length = 12, expect = 3) z = Saturation flag = a or not q or (r and t)
  s = Scored(unit_bits = 10, clip = 2816, padding = 128, sum_levels = [0, 4], outlier_levels = [0], outlier_interval = 1024, end_bound = 512, max_temperature = 256) reveal = [flag, z, s] }}"""
for numerics, x, steps in ("int", "4.5", 9 << 17), ("int", "0.1", 26214), ("int", "-1.9073486328125e-6", 0), ("bf16", "-1.0", -(2**44)), ("bf16", "3", 3):
    own = lowered(TEXT["maverick"] + RULES.replace("4.5", x).replace("Saturation", dict(int="Saturation", bf16="Piece")[numerics]), numerics, context=1024)
    assert spec.get(own.blocks[0].items["b"], "threshold") == steps and spec.start(own) == 200000 and spec.whole("".join(spec.texts(own).values())) == own
for changes, words in [
    ({"last_token": "last_token, weights = int(16)"}, "Probe.weights"), ({", max_temperature = 256": ""}, "max_temperature"), ({"z = S": "numerics = int z = S"}, "numerics"),
    ({"z = S": 'j = Judge(model = "j", prompt_length = 5, expect = 1) z = S'}, "Judge lacks max_input"),
]:
    refused(words, lowered, TEXT["maverick"] + changed(RULES, changes), context=1024)
refused("layer[9].input", lowered, TEXT["nemotron"] + RULES.replace("Maverick", "Nemotron"), context=1024)

# A text against files
[weights.held("int_hybrid", read(x).families[0].fields, "") for x in (TEXT["nemotron"], N)]
refused("chosen", weights.held, "int_hybrid", read(TEXT["nemotron"].replace("22", "20")).families[0].fields, "")
for name in {"maverick", "fastest"} & TEXT.keys():
    said = weights.settings("ints", read(TEXT[name]).families[0].fields)
    assert said["shape"] == dict(queries=5, key_heads=8, experts=128, neurons=8192, width=5120, dense=16384) and said["rotary"] == {"theta": 5e5}

named = lambda *texts: {x: spec.filed(FILES[x])[0].decode() for x in re.findall("0x(\\w{64})", "".join(texts)) if x in FILES}
if os.environ.get("CASES"):
    print(*(json.dumps({"member": a, "class": b, "files": named(a, b), "fits": c}) for a, b, c in pairs), sep="\n")
for program in sys.argv[1:]:
    with TemporaryDirectory() as work:
        for a, b, answer in pairs:
            [Path(work, name).write_text(x) for name, x in (named(a, b) | dict(member=a, model=b)).items()]
            done = subprocess.run([program, "fits", f"{work}/member", f"{work}/model"], capture_output=True, text=True)
            assert json.loads(not done.returncode and done.stdout or "null") == answer, (a, b)
print("ok")
