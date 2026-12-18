# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""From texts in bf16 to frames and pins (statement/FIXES.md): python3 tests/pins_read.py

With CASES=1 it prints a line of JSON for each case.
"""

import json
import os
import sys
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parent.parent)
from statement import fixed, floats, schemes, spec

SIZES = "private d_model <= 512 private h <= 12 private k <= 4 private n <= 256 private e <= 16 private eps"
WORDS = dict(
    rope="Attention(heads = h, kv_heads = k, head_dim = 128, pos = RoPE(theta = 500000))",
    other="Attention(rope, pos = RoPE(theta = 10000))",
    plain="Attention(rope, pos = none)",
    late="Attention(plain, temperature = log_position(scale = 0.1, floor = 512, rounding = joint))",
    local="Attention(rope, pos = RoPE(theta = 500000, period = 8192), mask = chunked(8192))",
    free="Attention(rope, pos = private, temperature = private, scale = private)",
    half="MLP(hidden = n, act = silu, gated)",
    mlp="MLP(hidden = private <= 512, act = silu, gated)",
    moe="MoE(experts = e, top_k = 1, router = sigmoid, weight = on_input, expert = half, shared = half)",
    whole="MoE(moe, normalize = unit)",
    mamba="Mamba2(heads = 16, head_dim = 64, state = 128, conv = 4, groups = 8, bc_bits = 14, dt_clamp = [-40, 32768], decay_cutoff = 24, gate_grid_bits = 29, norm = RMSNorm(eps = private))",
    square="MLP(hidden = 128, act = relu2(min_step_bits = 20, clamp_bits = 15))",
    many="MoE(experts = 32, top_k = private <= 6, router = sigmoid_lut, selection_bias, normalize = chosen, gain = private, shared_gain = private, "
    "input_gains = separate, weight = on_output, latent = 128, expert = square, shared = square)",
    few="MoE(many, top_k = private 2 <= 4)",
)


def text(layers, *changes):
    """With just the names that it reads."""
    lines = [f"norm = RMSNorm(eps = eps) layers = {layers}"]
    for name, x in reversed(WORDS.items()):
        lines[:0] = [f"{name} = {x}"] * (name in " ".join(lines).translate(dict.fromkeys(b"[](),", " ")).split())
    sizes = SIZES if "half = " in (body := " ".join(lines)) else SIZES.replace("private n <= 256 private e <= 16 ", "")
    found = f"model M {{ numerics = bf16 vocab = 32768 used_tokens = private context = 1024 softmax = exact_scores {sizes} {body} }}"
    for old, new in zip(changes[::2], changes[1::2]):
        assert old in found, old
        found = found.replace(old, new)
    return found


BOTH, MIXED = "2 * [[rope | plain, mlp | moe]]", "[[rope | mamba, mlp | moe | many] | [rope | mamba], "
FAR = "512, rounding = joint", "8192, rounding = apart", "context = 1024", "context = 8191"
CASES = {  # a text, and its pins: those of the model with the kinds, then by layer; or words of the refusal
    "free": (text(BOTH), {}),
    "depth": (text("z * [[rope, moe]]", "private eps", "private eps private 2 <= z <= 3"), {}, *[dict(dense=0)] * 3),
    "width": (text(BOTH, "private d_model <=", "d_model ="), dict(width=512)),
    "least-width": (text(BOTH, "private d_model", "private 100 <= d_model"), dict(width=100)),
    "eps": (text(BOTH, "private eps", "eps = 94447327271452672"), dict(epsilon=94447327271452672)),
    "tokens": (text(BOTH, "tokens = private", "tokens = 30000"), dict(used=30000)),
    "all-tokens": (text(BOTH, "tokens = private", "tokens = all"), dict(used=32768)),
    "keys": (text(BOTH, "private k <=", "k ="), dict(groups=[4])),
    "heads": (text(BOTH, "private h <= 12", "h = 8"), dict(groups=[1, 2, 4])),
    "least-heads": (text(BOTH, "private h <= 12 private k <= 4", "private 11 <= h <= 12 private k <= 8"), dict(groups=[1, 2, 3, 4, 6])),
    "some-keys": (text(BOTH, "private k <= 4", "private k = 2 | 4"), "variables"),
    "tied": (text(BOTH, "private k <= 4", "k = h"), dict(groups=[7, 8, 9, 10, 11, 12])),
    "map": (text(BOTH, "private k <= 4", "k = private <= 4", "128, pos", "128, kv_map = private, pos"), {}),
    "dim": (text(BOTH, " private eps", "", "eps = eps", "eps = private, dim = private", "private d_model <=", "d_model ="), {}),
    "rows": (text("[[late, moe | mlp], [other | rope, mlp | moe], [rope | other | late, mlp | moe]]"), {}, dict(rows=[1]), dict(rows=[0, 2]), {}),
    "alone": (text("[[rope, mlp], [rope, moe], [rope, MLP(mlp, hidden = 640)]]"), {}, {}, dict(dense=0), {}),
    "dense": (text("[[rope, mlp]]"), {}),
    "stacks": (text("[[rope, moe]] | [[rope | plain, moe], [plain, mlp | moe]]"), {}, dict(dense=0), dict(rows=[1])),
    "chosen": (text("[[rope, whole | mlp], [rope, moe], [rope, moe | whole], [rope, mlp]]"), {}, dict(dense=1), dict(dense=0), {}, {}),
    "tables": (text("[[free, mlp | moe]]"), {}),
    "far": (text("[[local, moe], [late, mlp | moe]]", *FAR), {}, dict(dense=0), {}),
    "mixed": (text(MIXED + "[mamba, few], [mamba], [rope, many] | [rope], [rope | mamba, mlp]]"), dict(kinds="M*GE ME M *E M*G"), {}, dict(picks=[2, 4]), {}, {}, dict(dense=1)),
    "top": (text("[[mamba, many], [rope, many]]", "private <= 6", "6"), dict(kinds="ME *E"), dict(picks=[6, 0]), dict(picks=[6, 0])),
    "kinds": (text("[[mamba, many], [mamba], [plain, many]]"), dict(kinds="ME M *E")),
    "all-kinds": (text(MIXED + "[mamba | rope, many | moe]]"), {}, {}, dict(dense=0)),
    "no-rope": (text("[[plain, moe | mlp], [plain | late, moe | mlp]]"), {}, dict(rows=[0]), {}),
    "other-stack": (text("[[plain, moe]] | [[rope, moe], [rope, moe]]"), "layers[0]"),
    "bound-choice": (text("[[rope, moe] | [plain, mlp]]"), "layers[0]"),
    "fewer-heads": (text(BOTH, "pos = none", "pos = none, heads = 8"), "heads"),
    "gap-heads": (text(BOTH, "private h <= 12 private k <= 4", "h = 5 | 12 private k <= 5"), "kv_heads = 5"),
    "keys-anew": (text(BOTH, "private k <= 4", "k = private <= 4"), "kv_heads"),
    "odd-heads": (text(BOTH, "private h <= 12 private k <= 4", "h = 8 k = 3"), "multiple"),
    "shared-width": (text(BOTH, "private <= 512, act", "d_model, act"), "d_model"),
    "shared-heads": (text(BOTH, "private e <= 16", "e = h"), "heads"),
    "hidden": (text(BOTH, "private <= 512, act", "384, act"), "hidden"),
    "shared": (text(BOTH, "shared = half", "shared = mlp"), "hidden"),
    "step": (text(BOTH, "n <= 256", "n <= 256 step 128"), "step"),
    "eps-anew": (text(BOTH, " private eps", "", "eps = eps", "eps = private"), "eps"),
    "eps-choice": (text(BOTH, "private eps", "private eps = 5 | 6"), "eps"),
    "eps-long": (text(BOTH, "private eps", f"eps = {2**40 + 2**30 + 2**20 + 2**10 + 1}"), "eps"),
    "eps-large": (text(BOTH, "private eps", f"eps = {2**73}"), "eps"),
    "mixed-map": (text(BOTH, "pos = none", "pos = none, kv_map = private"), "kv_map"),
    "mixed-tables": (text("[[free | rope, moe]]"), "scale"),
    "ropes": (text("[[rope | other | plain, moe]]", "pos = none", "pos = RoPE(theta = 7)"), "RoPE"),
    "one-rope": (text("[[rope, moe]]", "private eps", "private eps private r = none | RoPE(theta = 500000)", "pos = RoPE(theta = 500000)", "pos = r"), "variables"),
    "late-rope": (text("[[late, moe]]", "Attention(rope, pos = none)", "rope"), "temperature"),
    "too-late": (text("[[rope | late, moe]]", "floor = 512", "floor = 1025"), "temperature"),
    "unchosen": (text("[[rope, whole], [rope, mlp | moe]]"), "layers[1]"),
    "far-choice": (text("[[local | plain, moe]]"), "mask"),
    "far-turns": (text("[[local, moe], [rope, moe]]"), "mask"),
    "far-floor": (text("[[local, moe], [late, moe]]", "joint", "apart"), "floor"),
    "digits": (text(BOTH, "500000", "500000.00000000000001"), "digits"),
    "period": (text(BOTH, "500000)", "500000, period = 512)"), "period"),
    "tokens-over": (text(BOTH, "tokens = private", "tokens = 40000"), "used_tokens"),
    "unstrict": (text("[[rope, whole]]", " private eps", "", "eps = eps", "eps = private, dim = private", "128, pos", "128, kv_map = private, pos"), "kv_map"),
    "far-long": (text("[[local, moe], [plain, moe]]", "1024", "131072", "exact_", "rounded_"), {}, dict(dense=0), dict(dense=0)),
    "far-context": (text("[[local, moe], [late, moe]]", *FAR[:2]), "context"),
    "far-chunk": (text("[[local, moe]]", "8192", "4096", "1024", "4095"), "context"),
    "far-warm": (text("[[local, moe], [late, moe]]", *FAR, "0.1", "0.4"), "under 2"),
    "rounded": (text(BOTH, "exact_", "rounded_"), "softmax"),
    "mixed-free": (text("[[free | mamba, many]]"), "Mamba2"),
    "two-tops": (text("[[rope | mamba, many | few]]"), "top_k"),
    "lone": (text("[[rope, moe], [rope]]"), "layers"),
    "no-latent": (text("[[rope | mamba, moe]]"), dict(kinds="M*G"), dict(dense=0)),
    "top-gap": (text("[[rope | mamba, many]]", "private <= 6", "2 | 4"), "top_k"),
    "top-once": (text("[[rope | mamba, many]]", "private <= 6", "t", "private eps", "private eps private t <= 6"), "top_k"),
}

if __name__ == "__main__":
    for name, (own, due, *layers) in CASES.items():
        s = spec.whole(own)
        try:
            schemes.check(s)
            function, sizes, fixes = found = floats.of(s.families[0])
        except spec.Error as why:
            assert type(due) is str and due in (found := str(why)), (name, why)
        else:
            pins = fixes.get("pins", {"layers": []}) | {"kinds": " ".join(sizes.get("kinds", ""))}
            assert ({key: x for key, x in pins.items() if x and key != "layers"}, pins["layers"] * any(pins["layers"])) == (due, layers), (name, pins)
            found = dict(function=function, sizes=sizes, fixes=fixes, pins=fixed.numbers(pins) if pins["layers"] else [])
        os.environ.get("CASES") and print(json.dumps([name, own, found]))
    print("ok")
