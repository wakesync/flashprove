#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Texts on both sides of each limit (spec/TAKEN.md): the first is taken, and the second refused by name. With a word: frames, which take minutes, or the keys behind it."""

import re
import sys
from functools import partial
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from statement import derive, keys, limits, spec, specified, weights

PROBE = "p{0} = Probe(at = private, pool = last_token, threshold = private)\n  "
probes = lambda n: "".join(map(PROBE.format, range(n))) + "piece ="
TEXTS = [  # plan, what is replaced, by what passes and what doesn't, and a word of the refusal
    ("fastest", "work = 23", "work = 28", "work = 29", "work"),
    ("fastest", "work = 23", "work = 20", "work = 19", "work"),
    ("fastest", "proofs = 16000", "proofs = 64", "proofs = 17001", "proofs"),
    ("fastest", "security = 128", "security = 128", "security = 100", "security"),
    ("fastest", "proofs = 16000", "proofs = 17000, cards = 8", "proofs = 17000, cards = 4", "cards"),
    ("fastest", "slots = 344", "slots = 8", "slots = 12", "Key.slots"),
    ("fastest", "length = 1024", "length = 2048", "length = 1000", "Key.length"),
    ("fastest", "length = 1024", "length = 8191", "length = 8192", "Key.length"),
    ("fastest", r"Key\(", 'Key(name = "1k", ', 'Key(name = "1024", ', "Key.name"),
    ("bf16-alone", r"used_tokens = \w+(.*)expect = 3775", r"used_tokens = 262\1expect = 9", r"used_tokens = 261\1expect = 9", "used_tokens"),
    ("fastest", r"reveal = \[", "flag = piece or unclear  reveal = [flag, ", "flag = not unclear  reveal = [flag, ", "filler"),
    ("fastest", "lengths, ", "lengths, ", "", "shown"),
    ("fastest", "piece =", probes(7), probes(8), "Probe"),
    ("fastest", "length = 23", "length = 63", "length = 64", "Question.length"),
    ("fastest", "expect = 3775", "expect = 202047", "expect = 202048", "Question.expect"),
    ("fastest", r"d_model = 5120(.*)after_question(.*?)\w+ = Question.*?\)(.*)unclear, ", r"d_model = 5120 used_tokens = 3776\1last_token\2\3", r"d_model = 5120 used_tokens = 3775\1last_token\2\3", "used_tokens"),
    ("fastest", "min_hits = private, threshold = private", f"threshold = {2**65}", f"threshold = -{2**65}", "filler"),
    ("fastest", "at = private", "at = layer[47].input", "at = layer[48].input", "layer[48]"),
    ("fastest", "after_question", "after_question, window = 64", "after_question, window = 65", "Probe.window"),
    ("fastest", "id = 1, states = 64", "id = 1, states = 64", "id = 1, states = 32", "states"),
    ("fastest", "max_temperature = 320", "max_temperature = 0", "max_temperature = 321", "max_temperature"),
    ("fastest", "clip = 2816", "clip = 2816", "clip = 2817", "Scored.clip"),
    ("fastest", r"\[0, 1, any]", "[0, 1]", "[0, any]", "outlier_levels"),
    ("fastest", "d_model = 5120", "d_model = 5632", "d_model = 5696", "d_model"),
    ("fastest", "vocab = 202048", "vocab = 202080", "vocab = 202050", "vocab"),
    ("fastest", r"context = \d+", "context = 1025", "context = 1024", "blockwise"),
    ("fastest", "experts = 128", "experts = 8", "experts = 12", "experts"),
    ("hidden", "length = 28", "length = 28", "length = 29", "Question.length"),
    ("hidden", "at = private", "at = final", "at = layer[0].input", "public depth"),
    ("hidden", "max_temperature = 256", "max_temperature = 256", "max_temperature = 257", "max_temperature"),
    ("bf16-alone", "after_question, min_hits = private", "last_token", "mean", "mean"),
    ("bf16-alone", "d_model <= 6144", "d_model <= 256", "d_model <= 128", "channels"),
    ("bf16-alone", "renewals]", "renewals, roots] linked = 17000", "renewals, roots] linked = 17001", "linked"),
]


def texts():
    for plan, old, good, bad, word in TEXTS:
        whole, par = (ROOT.joinpath(f"examples/{plan}.model").read_text() + ROOT.joinpath(f"examples/{plan}.constraints").read_text(), ROOT.joinpath(f"examples/{plan}.par").read_text())
        assert re.search(old, whole + par, re.S), old
        told = lambda new: limits.on_text(spec.whole(re.sub(old, new, whole, flags=re.S)), spec.read(re.sub(old, new, par, flags=re.S)))
        yield (lambda: told(good)), (lambda: told(bad)), word


def public_numbers():
    sys.path.insert(0, str(ROOT / "tests/unseen"))
    from draw_ints import numbers
    from functions.ints.takes import RANGES

    rows = re.findall(r"^\| (.*) \| (.*); (.*) \|$", ROOT.joinpath("spec/TAKEN.md").read_text().partition("## 3")[2].partition("Further")[0], re.M)
    assert RANGES == {x: tuple(eval(y.replace("^", "**").replace(",", "")) for y in ends) for fields, *ends in rows for x in fields.split(", ")}

    def told(path, x, sizes, **keys):
        own = s = numbers(**sizes)
        for key in (path := [int(y) if y.isdigit() else y for y in path.split()])[:-1]:
            own = own[key]
        own.update({path[-1]: x(own[path[-1]]) if callable(x) else x}) if path else None
        return limits.check({"function": "ints", "settings": s, "slots": 1, "positions": 1024} | keys)

    long, far = dict(long=True, kv_heads=8), dict(spread=True, rooms=[["a", 1, 2048]])
    for path, good, bad, word, sizes in [
        ("layers 0 q shift", 31, 32, "q_shift", {}),
        ("layers 0 q shift", 25, 23, "q_scale", {}),
        ("layers 1 q shift", 14, 8, "q_shift", dict(width=5632)),
        ("layers 1 q shift", 16, 21, "log_position", long),
        ("layers 1 q shift", 16, 20, "less than", long),
        ("layers 0 v shift", 15, 16, "v_shift", {}),
        ("layers 0 v top", 3, 2, "v.saturating_bits", {}),
        ("layers 0 o shift", 48, 42, "pv_shift", {}),
        ("layers 0 o scale", [2**41] * 8, [2**40] * 8, "pv_scale", {}),
        ("layers 0 o weight", 2, 64, "RMSNorm.target_norm", {}),
        ("layers 0 k reach", [2**36] * 8, [2**40 - 1] * 8, "k_spectral_bound", long),
        ("layers 0 exp cell", 12, 13, "bit_curve", {}),
        ("layers 0 outer eps", 2**30, 0, "eps", dict(layers=[[1, 32768]] * 2)),
        ("layers 1 outer gain", 1, 0, "residual_gain", {}),
        ("start top", 12, 13, "clamped.saturating_bits", {}),
        ("layers 0 inner top", 13, 14, "clamped.saturating_bits", {}),
        ("layers 0 halves 0 shift", 20, 12, "MLP.act", {}),
        ("layers 0 halves 0 groups 0 gate", 6, 5, "gate_scale", {}),
        ("layers 0 halves 0 groups 0 line", lambda x: x + [0, 1], lambda x: x + [2**15 + 1], "line", {}),
        ("layers 0 halves 0 groups 0 line", lambda x: x + [2], lambda x: x + [128], "odd", {}),
        ("layers 0 halves 0 groups 0 cut", 15, 16, "cut", {}),
        ("layers 1 router sigmoid low", 29, 49, "gate.shift", {}),
        ("layers 1 join keys", 2048, 4096, "block", long),
        ("warmth", lambda x: x, [2048] * 33, "temperature", long),
        ("layers 1 join finer", 8, 9, "guard_bits", long),
        ("rotary amplitude", 512, 511, "amplitude", {}),
        ("rotary theta", 500000.0, 10000.5, "theta", {}),
        ("unit", 13, 14, "max_sum", {}),
        ("logit", 2**22, 2**31, "mask_bits", {}),
        ("logit", 2**20 - 2**17, 2**20 - 2**16 - 1, "used_tokens", dict(vocab=32001)),
    ]:
        yield *(partial(told, path, x, sizes, **far if "long" in sizes else {}) for x in (good, bad)), word
    wide = dict(width=5120, heads=40, kv_heads=8, experts=128, layers=[[1, 16384], [0, 8192, 8192]] * 2)
    for par in map(Path.read_text, ROOT.glob("examples/fastest*.par")):
        keys = [(int(n) + 1 & ~31, int(slots)) for n, slots in re.findall(r"length = (\d+), slots = (\d+)", par)]
        spread = keys[0][0] > 8192
        told("", 0, wide | dict(vocab=202048, long=True), spread=spread, rooms=[["", *((x, n // 8) if spread else (x // 8, n))] for n, x in keys])
    for good, bad, word in [
        ((wide, dict(slots=43)), (wide, dict(slots=50)), "Key.slots"),
        ((wide, dict(slots=3, positions=8192)), (wide, dict(slots=4, positions=8192)), "Key.slots"),
        (({}, dict(positions=2304)), ({}, dict(positions=2336)), "Key.length"),
        (({}, dict(turns=1024)), ({}, dict(turns=992, positions=992)), "context"),
        ((wide | dict(experts=512), {}), (wide | dict(experts=520), {}), "experts"),
        ((dict(layers=[[1, 128]] * 2), {}), (dict(layers=[[1, 128]]), {}), "layers"),
        ((dict(layers=[[1, 128]] * 96), {}), (dict(layers=[[1, 128]] * 97), {}), "layers"),
        ((long | dict(heads=48), far), (long | dict(heads=56), far), "heads"),
        ((long, far), (long | dict(heads=24, kv_heads=24), far), "kv_heads"),
        ((long, far | dict(rooms=[["a", 12, 2048]])), (long, far | dict(rooms=[["a", 13, 2048]])), "Key.slots"),
        ((long, far), (long, dict(spread=True, positions=2048)), "Key.name"),
        ((long, far | dict(rooms=[["a", 1, 4096]])), (long, far | dict(rooms=[["a", 1, 6144]])), "powers of two"),
        ((long | dict(heads=16, kv_heads=16), far | dict(rooms=[["a", 8, 2048]])), (long | dict(heads=16, kv_heads=16), far | dict(rooms=[["a", 9, 2048]])), "Key.slots"),
    ]:
        yield *(partial(told, "", 0, sizes, **keys) for sizes, keys in (good, bad)), word


def told(name, old, new):
    whole, par = (ROOT.joinpath(f"tests/unseen/{name}.model").read_text() + ROOT.joinpath(f"tests/unseen/{name}.constraints").read_text(), ROOT.joinpath(f"tests/unseen/{name}.par").read_text())
    assert re.search(old, whole + par), old
    derive.derive(spec.whole(re.sub(old, new, whole)), spec.read(re.sub(old, new, par)))


def derived(name, old, new):
    from statement import derive, specified

    whole, par = ("".join(ROOT.joinpath(f"tests/unseen/{name}.{x}".replace("-128K.c", ".c")).read_text() for x in y) for y in (("model", "constraints"), ("par",)))
    assert re.search(old, whole + par), old
    derive.derive(spec.whole(re.sub(old, new, whole), specified.load(ROOT / f"tests/unseen/{name}.model").files), spec.read(re.sub(old, new, par)))


def frames():
    pool, found = Pool(6, maxtasksperchild=1), []
    lines = "layers = depth * [[attn, mlp | moe]]\n  require activations(head_weight = 17, max = {}, tail = [64, 64, 32], checkpoints = 24, row_scalars = 384)\n  require weights(pair = [{}, 64, 256], last = [16, 64, 256])"
    for name, old, good, bad, word in [
        ("hybrid", "d_model = 1536", "d_model = 5120", "d_model = 5632", "d_model"),
        ("hybrid", "heads = 24, groups = 3", "heads = 128, groups = 8", "heads = 18, groups = 3", "heads / groups"),
        ("hybrid", "heads = 12, kv_heads = 3", "heads = 256, kv_heads = 32", "heads = 272, kv_heads = 17", "heads"),
        ("hybrid", "heads = 12, kv_heads = 3", "heads = 4, kv_heads = 1", "heads = 6, kv_heads = 3", "Attention.heads"),
        ("hybrid", "experts = 24, top_k = 3", "experts = 24, top_k = 24", "experts = 8, top_k = 9", "top_k"),
        ("hybrid", "hidden = 768", "hidden = 1152", "hidden = 640", "hidden"),
        ("hybrid", "slots = 32", "slots = 288", "slots = 304", "Key.slots"),
        ("hybrid", "slots = 32", "slots = 16", "slots = 24", "Key.slots"),
        ("hybrid", "vocab = 32768", "vocab = 262144", "vocab = 49152", "vocab"),
        ("framed", "d_model <= 4096", "d_model <= 5632", "d_model <= 6144", "d_model"),
        ("framed", "private <= 4096 step 128", "24192", "8576", "hidden"),
        ("framed", "depth <= 3", "depth <= 64", "depth <= 65", "layers"),
        ("framed", "heads <= 24", "heads <= 64", "heads <= 68", "heads"),
        ("framed", "experts = 32", "experts = 480", "experts = 48", "experts"),
        ("framed", "layers = .*", lines.format(1384, 16), lines.format(1392, 16), "activations"),
        ("framed", "layers = .*", lines.format(256, 2016), lines.format(256, 2032), "weights"),
        ("hybrid", "layers = (.*)", r"layers = \1", r"layers = \1 | [[moe]]", "stacks"),
        ("framed", "layers = .*", lines.format(256, 16), lines.format(256, 16).replace("[64, 64", "[257, 64"), "tail"),
        ("framed", "= recurrence", *(f"= recurrence, scaling = llama3(factor = 2, low_freq_factor = 1, high_freq_factor = 2, original_context = {n})" for n in (16384, 16385)), "llama3"),
        ("framed", "d_model <= 4096 step 512", "d_model <= 3072 step 1024", "d_model <= 2048 step 1024", "three values"),
        ("hybrid", r"(?s)(\[moe\]\])(.*)at = private", r"\1\2at = layer[2].input", r"\1 | 3 * [moe]\2at = layer[2].input", "one stack"),
        ("hybrid", r"(\[moe\]\])", r"\1 | 3 * [moe]", r"\1 | 2 * [moe]", "one written depth"),
        ("framed", r"(  attn = .*pos = )none \| (RoPE.*?\))", r"\1\2", r"  private r = none | \2\n\1r", "variable for pos"),
        ("../../examples/hidden-128K", r"(?s)depth <= 48(?=.*depth <= 48)", "depth <= 44", "depth <= 46", "greatest depth"),
        ("../../examples/hidden-128K", "score_scale = private", "score_scale = 4", "score_scale = 3", "score_scale"),
        ("framed", "down_scale = private", "down_scale = 5", "down_scale = 0", "down_scale"),
        ("framed", "hidden = 1152", "hidden = 256, down_scale = [2, 6]", "hidden = 384, down_scale = [2, 6, 2]", "down_scale"),
        ("framed", "residual_scale = 3", "residual_scale = 256", "residual_scale = 600", "public numbers"),
        ("framed", "pv_scale = private", "pv_scale = 17179869184", "pv_scale = 1000", "public numbers"),
        ("framed", "coefs = private", "coefs = private", "coefs = 0", "coefs"),
        ("general", "heads <= 20", "heads <= 40", "heads <= 128", "activations"),
        ("general", r"(?s)private (expert_tiles) <= 5(.*)0 <= 3(.*)mlp]]", *(rf"{x}\2<= 3\3mlp | TiledMLP(mlp, expert_tile_scale = 3)]]" for x in (r"private \1 <= 5", r"\1 = 2")), "by expert"),
        ("general", "window.1500", "window(1024", "window(1000", "window"),
        ("general", r"(?s)private d_model <= 3072 step 512(.*)bias_block = private", r"d_model = 1024\1bias_block = 1", r"d_model = 1024\1bias_block = 0", "bias_block"),
        ("general", r"(?s)private heads <= 20 step 4(.*)pair_mixing = private", r"heads = 4\1pair_mixing = 2 * [[3, 0], [0, 3]]", r"heads = 4\1pair_mixing = 4 * [[3, 1]]", "pair_mixing"),
        ("general", "slots = 16.]", "slots = 16)]", "slots = 24)]", "Key.slots"),
    ]:
        found.append((*(pool.apply_async(derived, (name, old, x)).get for x in (good, bad)), word))
    return found


def floats():
    for name, old, good, bad, word in [
        ("floats", "d_model = 1280", "d_model = 16128", "d_model = 1408", "d_model"),
        ("floats", r"(?s)65536(.*)1280", r"262144\g<1>14336", r"262144\g<1>14592", "beside vocab"),
        ("floats", "vocab = 65536", "vocab = 131072", "vocab = 98304", "vocab"),
        ("floats", "heads = 12, kv_heads = 4", "heads = 128, kv_heads = 128", "heads = 132, kv_heads = 132", "kv_heads"),
        ("floats", "heads = 12, kv_heads = 4", "heads = 4, kv_heads = 2", "heads = 4, kv_heads = 1", "kv_heads"),
        ("floats", "heads = 12, kv_heads = 4", "heads = 8, kv_heads = 1", "heads = 10, kv_heads = 5", "heads"),
        ("floats", "heads = 12, kv_heads = 4", "heads = 8, kv_heads = 4, kv_map = private", "heads = 8, kv_heads = 3, kv_map = private", "divides"),
        ("floats", "experts = 24", "experts = 80", "experts = 96", "experts"),
        ("floats", "hidden = 3456", "hidden = 24576", "hidden = 24704", "MLP.hidden"),
        ("floats", "hidden = 896", "hidden = 16256", "hidden = 16384", "expert.hidden"),
        ("floats", "experts = 24", "experts = 8", "experts = 20", "experts"),
        ("floats", r"(?s)896(.*)= 24,", r"8192\1= 256,", r"8320\1= 256,", "experts"),
        ("floats", "layers = ", "layers = 91 * [[near, moe]] + ", "layers = 92 * [[near, moe]] + ", "layers"),
        ("floats", "scale = 0.2", "scale = 1.3", "scale = 1.4", "log_position.scale"),
        ("floats", "scale = 0.2", "scale = 0.0002", "scale = 0.0001", "log_position.scale"),
        ("floats", r"250000(.*)= 8", r"10000\1= 2", r"10000\1= 1", "turn alike"),
        ("floats", r"original_context = \d+", "original_context = 49152", "original_context = 49153", "llama3"),
        ("floats", "context = 4096", "context = 8192", "context = 4608", "context"),
        ("floats", "length = 2304", "length = 2048", "length = 2336", "Key.length"),
        ("floats", "2304, slots = 16", "1024, slots = 512", "1024, slots = 520", "Key.slots"),
        ("floats", "2304, slots = 16", "4096, slots = 96", "4096, slots = 104", "Key.slots"),
        ("chunks", "heads <= 16", "heads <= 48", "heads <= 20", "heads"),
        ("chunks", "kv_heads <= 6", "kv_heads <= 16", "kv_heads <= 17", "kv_heads"),
        ("chunks", "kv_heads <= 6", "kv_heads <= 2", "kv_heads <= 1", "kv_heads"),
        ("chunks", "<= 768", "<= 6144", "<= 6400", "d_model"),
        ("chunks", "<= 2176", "<= 18432", "<= 18560", "MLP.hidden"),
        ("chunks", r"(?s)private heads.*<= 6(.*)layers = ", r"heads = 48 kv_heads = 6\1layers = 8 * [[global, mlp]] + ", r"heads = 48 kv_heads = 6\1layers = 9 * [[global, mlp]] + ", "causal"),
        ("mixed", " heads <= 16", " heads <= 8", " heads <= 12", "heads"),
        ("mixed", "groups = 2", "groups = 12", "groups = 1", "groups"),
        ("mixed", "<= 5,", "<= 32,", "<= 33,", "top_k"),
        ("mixed", r"(?s)<= 128,(.*)<= 640", r"<= 1024,\1<= 2048", r"<= 1024,\1<= 2176", "experts"),
        ("mixed", "32767", "32000", "any", "start_token"),
        ("mixed", r"(?s)  square =.*(  mixer.*) \| many", r"\1", r"\1 | MLP(hidden = 640, act = silu, gated)", "hidden"),
        ("mixed", "depth <= 4", "depth <= 2", "depth <= 1", "layers"),
        ("mixed", "<= 128,", "<= 64,", "<= 96,", "experts"),
        ("mixed", "whole", "whole", "shared", "batching"),
    ]:
        yield partial(told, name, old, good), partial(told, name, old, bad), word


for key in map(Path, sys.argv[2:]):  # Verifier keys pass with their own texts.
    derive.derive(*specified.given(*(key / x for x in keys.names(key)), beside=[key, ROOT / "examples"]))
for cases in [] if sys.argv[2:] else [frames] if sys.argv[1:] else [floats, texts, public_numbers]:
    for good, bad, word in cases():
        good()
        try:
            sys.exit(bad() or f"FAIL: taken, where {word} is off")
        except spec.Error as why:
            assert word in str(why), (word, why)
own = specified.load(ROOT / "tests/unseen/floats.model", member=True).families[0].fields
files = dict(num_hidden_layers=5, moe_layers=[], unshared_layers=[], rope_by_layer=[False] * 5, late_by_layer=[False] * 5)
assert {"blocks", "frequencies", "late"} < {x.split(":")[0].split("/")[-1] for x in weights.differences(*weights.by_layer(own, files))}
specified.read_by_lean = lambda *_: sys.exit("FAIL: Lean reads whole specs alone")
specified.checked([ROOT / "examples/bf16-alone.model", ROOT / "examples/bf16-alone.par"], None)
few = spec.whole((ROOT / "examples/hidden.model").read_text().replace("used_tokens = private", "used_tokens = 3775"))
limits.meet(limits.suited(few, "menu"))  # as for a frame, whose block is set aside
print("ok")
