# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""Cases of the compiler, each in the frame of a listed class.

    python3 tests/narrow/cases.py [OUT]

Each must compile and have a member, or be refused with these words. OUT gets NAME.model, NAME.lines ("refused" or the lines) and files/, for Lean's klv narrow, and no members are sought.
"""

import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[0] = str(ROOT)
from functions.menu import classes
from functions.menu.crowd import least_line
from statement import narrow, spec

FILES = {}


def file(numbers):
    FILES[own := spec.filed(numbers)[1]] = numbers
    return f"file(0x{own})"


def family(name, of="hidden"):
    return re.search(rf"^model {name} .*?^}}\n", (ROOT / f"tests/full/{of}.model").read_text(), re.M | re.S)[0]


def changed(text, *pairs, **sizes):
    """Sizes become public. What isn't used goes."""
    for old, new in zip(pairs[::2], pairs[1::2]):
        assert old in text, old
        text = text.replace(old, new)
    for name, n in sizes.items():
        text = re.sub(rf"private {name}\b.*", f"{name} = {n}", text)
    while True:
        try:
            return spec.read(text) and text
        except spec.Error as why:
            text, n = re.subn(rf"^  (private )?{str(why).split()[0]}\b.*\n(    .*\n)*", "", text, flags=re.M)
            assert n and "isn't used" in str(why), why


T, H, G = map(family, ("Transformer", "Hybrid", "General"))
ANY, MIXED = "depth * [[attn, mlp | moe]]", "depth * [[mamba, attn | moe] | [attn | moe]]"
DENSE, ROPE = "private <= 32768 step 128", "RoPE(theta = 500000, amplitude = 2048, table = recurrence)"
P = changed(T, ANY, "[[attn, mlp], [attn, moe]]", DENSE, "256", d_model=1024, heads=8, kv_heads=4, experts=32, d_expert=128)
Q = changed(H, MIXED, "[[mamba, moe], attn]", d_model=1024, heads=8, kv_heads=2, experts=16, top_k=2, d_expert=256, d_shared=512, groups=2, ssm_heads=8)
R = changed(G, "private <= 256", "2", "private 0 <= 8", "2", d_model=1024, heads=4, experts=8, expert_tiles=2, depth=2)
LINE = [[0, 0, 0, *[1 << i for i in range(13)], *[0] * 27], [0] * 43, [5, *[0] * 42]]
union = lambda *texts: "".join(re.sub("model \\w+", f"model M{i}", x) for i, x in enumerate(texts)) + "model U = " + " | ".join(f"M{i}" for i in range(len(texts)))
CASES = {
    "hidden": union(T, H, G),
    "public": P,
    "all-places": changed(P, "[[attn, mlp], [attn, moe]]", "48 * [[attn, mlp]]"),
    "depth": changed(T, "depth <= 48", "depth <= 12"),
    "depth-from": changed(T, "depth <= 48", "3 <= depth <= 5"),
    "stacks": changed(T, ANY, "[[attn, mlp]] | [[attn, moe], [attn, mlp]]"),
    "forms": changed(H, MIXED, "depth * [[mamba, attn] | [moe]]"),
    "shared": changed(T, DENSE, "d_expert"),
    "steps": changed(T, "d_model <= 5632 step 512", "2048 <= d_model <= 4096 step 1024", DENSE, "private 512 <= 1024 step 256", "kv_heads <= 32", "8 <= kv_heads <= 16"),
    "numbers": changed(T, "experts = experts", "experts = 128 | 64"),
    "once-numbers": changed(T, "experts <= 512 step 32", "experts = 128 | 64"),
    "turning": changed(T, "none | rope", "rope"),
    "theta": changed(T, "none | rope", "none | " + ROPE),
    "scaled": changed(P, "none | rope", ROPE.replace("ampl", "scaling = llama3(factor = 8, low_freq_factor = 1, high_freq_factor = 4, original_context = 8192), ampl")),
    "thetas": changed(T, "RoPE(rotation = private, amplitude = private, table = recurrence)", f"{ROPE} | {ROPE.replace('500000', '10000')}"),
    "turns": changed(T, "rotation = private", f"rotation = {file([[2**46, 0]] * 63 + [[0, -(2**46)]])}"),
    "amplitudes": changed(T, "amplitude = private", f"amplitude = {[2**41 + i for i in range(64)]}"),
    "amplitude-choice": changed(T, "amplitude = private", f"amplitude = 2000 | {[2**41] * 64}"),
    "tokens": changed(H, "used_tokens = private", "used_tokens = 131072"),
    "all-tokens": changed(H, "used_tokens = private", "used_tokens = all"),
    "twins": union(P, changed(P, "[attn, moe]", "[attn, mlp]"), Q),
    "bare": changed(T, "score_scale = private,", "", "q_scale = private", "q_scale = 3", "gate_scale = private", "gate_scale = 4", "coefs = private", "coefs = 0"),
    "long-words": changed(T, "eps = private, target_norm = 122880", f"eps = {2**70 + 5}, target_norm = 122880", "scale = private, shift = 11", "scale = 64, shift = 11"),
    "by-layer": changed(T, "residual_scale = private", f"residual_scale = by_layer({file([*range(48)])})", "out_scale = private", "out_scale = by_layer(24 * [1, 2])"),
    "picked": changed(T, "residual_scale = private", "residual_scale = 1 | 2", "depth <= 48", "depth <= 2"),
    "arrays": changed(
        P,
        *("q_scale = private", f"q_scale = by_layer({file([[[i + j] * 64 for i in range(8)] for j in range(2)])})", "k_scale = private", f"k_scale = {file([[*range(64)]] * 4)}"),
        *("pv_scale = private", f"pv_scale = {[2**40 + i for i in range(8)]}", "hidden = d_expert", "hidden = d_expert, gate_scale = [3], down_scale = [7], act = act"),
        *("gate_scale = private, act = act", f"gate_scale = [1, 2], act = piecewise_bits(act, coefs = {file([LINE] * 2)})", "down_scale = private", "down_scale = [1, 9]"),
    ),
    "parts": changed(P, "hidden = 256", "hidden = 8960", "down_scale = private", f"down_scale = {[2] + 69 * [1]}", "[attn, moe]", "[attn, mlp]"),
    "hybrid": changed(
        Q,
        *("dt_scale = private", f"dt_scale = {[*range(-4, 4)]}", "gate_scale = private", f"gate_scale = {file([*range(64)] * 8)}", "state_floor = private", "state_floor = 9"),
        *("router_scale = private", f"router_scale = {[*range(16)]}", "gain = private", "gain = -640", "out_scale = private", f"out_scale = {file([*range(1024)])}"),
        *("norm_eps = ssm_eps", "norm_eps = 1048576", "residual_scale = private, norm = rms", f"residual_scale = -3, norm = RMSNorm(rms, eps = {[*range(8)]})"),
        *("norm = rms", f"norm = RMSNorm(rms, eps = {2**68})", "up2 | up3", "up3"),
    ),
    "precision": changed(Q, "high | low", "high", "standard,\n            residual_scale = private", "standard, residual_scale = 4096"),
    "general": G,
    "general-small": changed(G, "5632", "4096", "heads <= 128", "heads <= 32", "48", "24", "experts <= 256", "16 <= experts <= 64", "0 <= 8", "0 <= 2"),
    "general-public": changed(
        R,
        *("bias_block = private", "bias_block = 1", "q_norm = qk", "q_norm = Scale(16)", "none | rope_a | rope_b", "rope_a", "min_rms = private", "min_rms = 9"),
        *("k_norm = qk", f"k_norm = HeadNorm(eps = 9, target = 64, weight = 2, norm_groups = {[[int(i == j) for i in range(4)] for j in range(4)]})"),
        *("pair_mixing = private", f"pair_mixing = {[[1, 0], [0, 1]] * 2}", "expert_gate_scale = private", "expert_gate_scale = [2, 3]"),
        *("logit_bias = private", f"logit_bias = {[*range(8)]}", "routing_coefs = private", f"routing_coefs = {[[x] * 8 for x in (1, 0, 0, 2**32, 0, 0, 0)]}"),
        *("parallel = private", "parallel = 3", "sigmoid_rank_weight = private", "sigmoid_rank_weight = 1", "tile_scale = private", "tile_scale = 5"),
    ),
}
CASES["pins"] = union(*map(CASES.get, ("arrays", "hybrid", "general-public")))
CASES["words"] = changed(CASES["steps"], "depth <= 48", "depth <= 2", "residual_scale = private", "residual_scale = 1 | 2", "experts <= 512 step 32", "experts = 64 | 32", "none | rope", "none | " + ROPE)
REFUSED = {
    "vocab": (changed(H, "262144", "131072"), "vocab = 131072"),
    "context": (changed(H, "context = 1024", "context = 512"), "context = 512"),
    "deep": (changed(T, "depth <= 48", "depth <= 49"), "layers"),
    "depth-step": (changed(T, "depth <= 48", "depth <= 48 step 2"), "layers"),
    "width": (changed(H, d_model=4000), "d_model = 4000"),
    "step": (changed(T, "252 step 4", "252"), "Attention.heads"),
    "bound": (changed(T, "experts <= 512", "experts <= 1024"), "MoE.experts"),
    "padded": (changed(P, "hidden = 256", "hidden = 250"), "MLP.hidden"),
    "latent": (changed(H, "latent = 1024", "latent = 512"), "MoE.latent"),
    "lone-mixer": (changed(H, MIXED, "[mamba]", d_model=512), "Mamba2"),
    "picks": (changed(H, top_k=25), "MoE.top_k"),
    "dropped": (changed(T, "experts = experts", "experts = 512 | 1024"), "1024"),
    "dropped-family": (union(T, changed(H, "state = 128", "state = 64")), "family 2, Mamba2.state"),
    "chunk": (changed(T, "none | rope", "none, mask = chunked(512)"), "Attention.mask"),
    "shift": (changed(T, "q_shift = 24", "q_shift = 23"), "Attention.q_shift"),
    "format": (changed(T, "int(16)", "int(15)"), "width"),
    "curve": (changed(T, "exp16(17)", "exp18(17)"), "Attention.softmax"),
    "strays": (changed(T, "nonlinearity_bound = none", "nonlinearity_bound = standard"), "nonlinearity_bound"),
    "ungated": (changed(T, "gated, ", ""), "MLP.gated"),
    "nearest": (changed(T, "none | rope", ROPE.replace("recurrence", "nearest")), "RoPE.table"),
    "in-place": (changed(T, "private rope", "rope"), "one value"),
    "two-tables": (changed(T, "none | rope", "rope | other", "  coded", "  private other = RoPE(rotation = private, amplitude = 512, table = recurrence)\n  coded"), "one variable"),
    "one-number": (changed(T, "residual_scale = private, norm = outer)\n  expert", "residual_scale = keep, norm = outer)\n  expert", "  coded", "  private keep\n  coded"), "each place"),
    "type": (changed(T, "out_scale = private", f"out_scale = {2**22}"), "Attention.out_scale"),
    "wraps": (changed(H, "gain = private", f"gain = {2**128 - 159}"), "MoE.gain"),
    "divisor": (changed(T, "gate_scale = private", "gate_scale = 5"), "divisors"),
    "shape": (changed(P, "pv_scale = private", "pv_scale = [1, 2, 3]"), "shape"),
    "open-axis": (changed(T, "pv_scale = private", f"pv_scale = {[1] * 8}"), "public sizes"),
    "dear": (changed(CASES["parts"], "8960", "9216", "[2,", "[2, 1, 1,"), "three parts"),
    "no-entry": (changed(P, "out_scale = private", "out_scale = by_layer([1, none])"), "in layer 1"),
    "unread": (changed(G, "logit_offset = private", "logit_offset = 1"), "top_k that may be 0"),
    "dead-eps": (changed(T, "eps = private, target_norm = 122880", "eps = 1, target_norm = 122880"), "no member has these public numbers"),
    "dead-keep": (changed(T, "residual_scale = private", "residual_scale = 4000000"), "no member has these public numbers"),
    "dead-turn": (changed(T, "rotation = private", f"rotation = {2**45}", "none | rope", "rope"), "no member has these public numbers"),
}
G, WINDOW = family("General", "hidden-8K"), "causal | window(private 1024 <= 8191)"
CASES |= {
    "rooms-hidden": union(family("Transformer", "hidden-8K"), family("Hybrid", "hidden-8K"), G),
    "rooms-causal": changed(G, WINDOW, "causal"),
    "rooms-windows": changed(G, WINDOW, "window(4096) | window(private 1024 <= 2048) | causal"),
}
REFUSED["rooms-short"] = changed(G, WINDOW, "window(512)"), "Attention.mask"
T, H = (family(x, "hidden-128K") for x in ("Transformer", "Hybrid"))
ANY, LATE = "depth * [[turning | still, mlp | moe]]", "log_position(scale = 0.1, floor = 8192)"
CASES |= {
    "far-hidden": union(T, H),
    "far-public": changed(T, ANY, "12 * [[turning, mlp], [turning, moe], [turning, mlp], [still, moe]]", "= heat, mask = causal | chunked(8192)", f"= {LATE}, mask = causal"),
    "far-cold": changed(T, "temperature = heat", "temperature = none"),
    "far-theta": changed(T, "rotation = private, amplitude = private", "theta = 500000, amplitude = 2048", "private rope", "rope"),
}
REFUSED |= {
    "far-whole": (changed(T, "pos = rope, mask = chunked(8192)", "pos = rope"), "Attention"),
    "far-offset": (changed(T, "floor = 8192", "floor = 8192, offset = 0"), "offset"),
    "far-groups": (changed(H, "groups = 8", "groups = 4"), "Mamba2.groups"),
}


def case(name, text, words, out):
    host = classes.listed(ROOT / f"examples/{dict(rooms='hidden-8K', far='hidden-128K').get(name.split('-')[0], 'hidden')}.model")
    c, lines = host | {"pattern": spec.canonical(spec.read(text)), "files": FILES}, "refused\n"
    try:
        lines = "".join(narrow.printed(x) + "\n" for x in narrow.lines(c))
        assert (out or least_line(c)) and (not words or out and name.startswith("dead")), f"{name} has no member, or isn't refused"
    except spec.Error as why:
        assert words and words in str(why), f"{name}: {why}"
    for folder in out:
        Path(folder, f"{name}.model").write_text(c["pattern"])
        Path(folder, f"{name}.lines").write_text(lines)
    return name, lines.count("\n")


if __name__ == "__main__":
    for folder in (out := sys.argv[1:2]):
        Path(folder, "files").mkdir(parents=True, exist_ok=True)
        [Path(folder, "files", name).write_bytes(spec.filed(x)[0]) for name, x in FILES.items()]
    every = [(name, *x, out) for name, x in ({key: (x, None) for key, x in CASES.items()} | REFUSED).items() if re.search(os.environ.get("ONLY", ""), name)]
    with ProcessPoolExecutor(4) as pool:
        [print(*x, flush=True) for x in pool.map(case, *zip(*every))]
    print("ok")
