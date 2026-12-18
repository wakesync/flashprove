# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""The languages: reading, files, what the schemes offer, and the examples.

python3 tests/spec.py [PROGRAM]    PROGRAM is Lean's, which must answer print, digest and blocks alike. CASES=1 prints the cases.
"""

import json
import os
import random
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from statement import arrays, schemes, spec, specified
from statement.specified import ROOT
from statement.values import FIELDS, LANGUAGES, number

BASE = """model A { numerics = bf16 vocab = 100 d_model = 64 context = 128 softmax = exact_scores norm = RMSNorm(eps = 9)
  a = Attention(heads = 4, kv_heads = 2, head_dim = 16, pos = RoPE(theta = 10000))
  m = MLP(hidden = 128, act = silu, gated)
  layers = 2 * [[a, m]] }
"""
GUARDS = """constraints G for A { p = Probe(at = final, weights = bytes(2), pool = mean, threshold = -5) q = Question(length = 3, expect = 9)
  r = Regex("a\\\\.b", on = reply) z = Piece flag = p or q and not r reveal = [flag, z] }
"""
PAR = 'protocol P { commitment = Commitment(field = prime128_binary128, code = reed_solomon, hash = blake2b, security = 128, proofs = 9) work = 21 batching = whole keys = [Key(name = "a", length = 64, slots = 8)] shown = [] }'
D, OTHER = "0x" + "ab" * 32, BASE.replace("model A", "model B").replace("d_model = 64", "used_tokens = private private d_model <= 99")
SCORED = "Scored(unit_bits = 0, clip = 1, padding = 2, sum_levels = [1, any], outlier_levels = [], outlier_interval = 3, end_bound = 4, max_temperature = 6, noise = gumbel)"
JUDGE = f"Judge(model = file({D}), max_input = 9, prompt_length = 1, question_length = 1, expect = 0, start_token = 3)"
U, TWO = "used_tokens = all ", "variant s { context = 1 softmax = exact_scores } variant t { softmax = exact_scores context = 2 }"
VARIED = BASE.replace("context = 128 softmax = exact_scores ", "").replace("]] }", f"]] {TWO} }}")
EXAMPLES = {path.name: path.read_text() for path in sorted(ROOT.glob("examples/*")) if path.suffix in (".model", ".constraints", ".par")}
FULL = {path.name: path.read_text() for path in sorted(ROOT.glob("tests/full/*.model"))}  # The same without files of constants.
TOY, (INT, HYBRID, GENERAL, _) = FULL["toy.model"], re.split("(?<=\n}\n)\n", FULL["hidden.model"])
SHORT, LIKE = EXAMPLES["toy.model"], EXAMPLES["hidden.model"].partition("\nmodel N")[0]
NEEDS = "require weights(pair = [1, 2, 3], last = [1, 2, 3])"
ROOM = "require activations(head_weight = {}, max = 1, tail = [1, 2, 3], checkpoints = 0, row_scalars = 1)".format
READ = [  # old, new
    ("10000", "0.000010"), ("10000", "10e-6"), ("= 9", "= private"), ("= 9", "= 9 | 8"), ("= 9", "= 0"), ("= 9", "= " + "9" * 40), ("10000", "1e4"), ("10000", "1.50e1"),
    ("2 * [[a, m]]", "[a, m, a | m]"), ("2 * [[a, m]]", "[2 * [a, m], a]"), ("2 * [[a, m]]", "[(2 * [a, m]), a]"),
    ("2 * [[a, m]]", "[[a]] + [[m]] + 2 * [m]"), ("2 * [[a, m]]", "[[a, m] | [a]] | [m]"), ("2 * [[a, m]]", "256 * [[a, m]]"), ("2 * [[a, m]]", "[m, a, MLP(m)]"),
    ("2 * [[a, m]]", "2 * ([a] + [m])"), ("2 * [[a, m]]", "[[a] + [m]]"), ("2 * [[a, m]]", "([[a]] | [[m]]) | [[a, m]]"),
    ("layers = 2", "n = 2 layers = n"), ("layers = 2", "used_tokens = 5 private n <= 1 layers = [a] | n"), ("layers = 2", U + "private 3 <= n <= 9 layers = n"),
    ("layers = 2", U + "private n <= 8 step 2 layers = n"), ("d_model = 64", "used_tokens = private private d_model <= 64"), ("hidden = 128", "hidden = d_model"),
    ("d_model = 64", U + "private w <= 64 d_model = w"), ("d_model = 64", U + "private 2 <= d_model <= 64"), ("d_model = 64", U + "private 16 <= d_model <= 64 step 8"),
    ("d_model = 64", U + "private d_model <= 64 step 1"), ("hidden = 128", "hidden = private <= 128"), ("hidden = 128", "hidden = 64 | private <= 9"),
    ("hidden = 128", "hidden = private 2 <= 128"), ("hidden = 128", "hidden = private 1 <= 128"), ("hidden = 128", "hidden = private 4 <= 128 step 4"), ("hidden = 128", "hidden = private 8 <= 128 step 4"),
    ("norm = RMSNorm(eps = 9)", U + "private e norm = RMSNorm(eps = e)"), ("norm = RMSNorm(eps = 9)", U + "private e = private norm = RMSNorm(eps = e)"),
    ("norm = RMSNorm(eps = 9)", U + "private e = 1 | 2 norm = RMSNorm(eps = e | 3)"), ("norm = RMSNorm(eps = 9)", U + "private e private f = e | 2 norm = RMSNorm(eps = f | e)"),
    ("norm = RMSNorm(eps = 9)", U + "private e private f norm = RMSNorm(eps = f | e)"), ("  m = MLP(hidden = 128", U + "private h = 1 | 2 m = MLP(hidden = h"),
    ("hidden = 128, act = silu, gated", "gated, act = silu, hidden = 128"), ("RoPE(theta = 10000)", "none | (private | RoPE(theta = 1))"),
    ("10000)", "10000), mask = chunked(8)"), ("10000)", "10000), mask = chunked(length = 8)"), ("10000)", "10000), mask = causal"),
    ("10000)", "10000), temperature = log_position(scale = 0.1, floor = 8, offset = 1, rounding = apart)"),
    ("10000)", "10000, scaling = llama3(factor = 8, low_freq_factor = 1, high_freq_factor = 4, original_context = 64))"),
    ("vocab", "used_tokens = 7 # \"x\n vocab"), ("{ num", "{num"), ("  m = MLP(hidden = 128", "  gate = 128 m = MLP(hidden = gate"),
    ("  m = MLP(hidden = 128", "  mean = 1 int = mean m = MLP(hidden = int"), ("  m = MLP(hidden = 128", "x = 1099511627775 m = MLP(hidden = x"),
    ("layers = 2 * [[a, m]]", "n = MLP(m, hidden = 3) o = MLP(n, gated, act = relu2(min_step_bits = 0, clamp_bits = 1)) layers = [a, o]"),
    ("numerics = bf16 vocab = 100", "vocab = 100 numerics = bf16"), ("]] }", f"]] {NEEDS} {ROOM(2)} require causal_layer(group = 1) {ROOM(1)} }}"), ("{ num", f"{{ {NEEDS} num"),
    ("at = final", "at = [layer[0].input, final]"), ("at = final", "at = layer [ 1 ] . input"), ("at = final", "at = private"), ("bytes(2)", "int(width = 3)"),
    ("= -5", "= -" + "1" * 40), ("z = Piece", f'z = Piece tokenizer = file("a-b.c", {D})'),
    ("pool = mean", "pool = any_token(window = 2)"), ("pool = mean", "pool = any_token(min_hits = private)"),
    ("pool = mean", "pool = any_token(window = 2, min_hits = 1)"), ("pool = mean", "pool = mean, compare = mean_at_most"),
    ('"a\\\\.b"', "private(states = 64)"), ("z = Piece", "z = Piece w = Regex(private(states = 1), on = reply) y = Regex(private(id = 0, states = 1), on = reply) x = Regex(private(states = 2), on = prompt)"),
    ("[flag, z]", "[z, flag, q, p]"), ("[flag, z]", "[q]"), ("p = Probe", f"j = {JUDGE} p = Probe"), ("z = Piece", f"z = {SCORED}"), ("z = Piece", "z = Zero"),
    ("= -5", "= 0"), ("= -5", "= private, min_hits = -3, bias = private, window = 1"), ('"a\\\\.b"', 'private(id = 0, states = 64)'), ('"a\\\\.b"', '"\\"#"'),
    ('"a\\\\.b", on = reply', 'on = reply, pattern = ""'), ("p or q and not r", "(p or q) and not not r or p"), ("p or q and not r", "((p))"),
    ("flag = p or q and not r reveal = [flag, z]", "reveal = [z]"), ("z = Piece", f"z = Piece s = Saturation tokenizer = file({D})"), ("z = Piece", "z = Piece tokenizer = none"),
    ("z = Piece", "z = Piece items = Classifier(prompt_length = 1, expect = 0)"), ("z = Piece", f"z = {SCORED} y = {SCORED.replace(', noise = gumbel', '')}"), ("weights = bytes(2), ", ""),
    ("z = Piece", "z = Piece start_token = 0"), ("z = Piece", "z = Piece start_token = any"), (" for A", ""), ("[flag, z]", "[]"), (GUARDS[22:-2], "reveal = []"), ("p = Probe", f"j = {JUDGE[:-18]}) p = Probe"),
    ("p or q and not r", " or ".join(33 * ["p"])), ("[flag, z]", "[flag] + [z]"), ("[flag, z]", "[z] y = Saturation"), ("[flag, z]", "([y]) y = Piece"),
    ("for A", "for B"), ("z = Piece", "z = Piece silu = Saturation gated = Saturation whole = Saturation score = Piece"),
]
REFUSED = [
    ("numerics = bf16", ""), ("= bf16", "= real"), ("= bf16", "= int"), ("= bf16", "= bf16_long"), ("= bf16", "= fp8"), ("= bf16", "= (bf16)"), ("numerics = bf16", "x = bf16 numerics = x"),
    ("= bf16", "= bf16 numerics = bf16"), ("vocab", "start_token = 1 vocab"), ("vocab", f"constants = file({D}) vocab"), ("vocab", "scales = public vocab"), ("softmax = exact_scores", ""), ("exact_scores", "exact_scores | rounded_scores"),
    ("= 9", "= 1e-5"), ("= 9", "= -1"), ("= 9", "= " + "9" * 41), ("= 9", "= constants"), ("= 9", "= [9]"), ("= 9", f"= file({D})"), ("= 9", "= by_layer([1, 2])"), ("= 9", "= private <= 9"),
    ("= 9", "= private(near = 1)"), ("= 9", "= 9 | 9"), ("= 9", "= none"), ("= 9", "= 9,"), ("= 9", "= 9, out = int(10)"), ("d_model = 64", "private d_model <= 64"),
    ("10000", "0"), ("10000", "-1"), ("10000", "01"), ("10000", "1e05"), ("10000", "1e100"), ("10000", "1."), ("10000", ".5"), ("10000", "1x"), ("10000", "private"),
    ("10000", "0." + "0" * 38 + "1"), ("10000", "0.01e-99"), ("10000", "1 | 2"), ("vocab = 100", "vocab = 0"), ("vocab = 100", "vocab = 1e2"), ("vocab = 100", "vocab = 1 | 2"),
    ("vocab = 100", ""), ("vocab = 100", "vocab = 100 vocab = 100"), ("vocab = 100", U + "private vocab <= 100"), ("vocab = 100", "vocab = 1099511627776"),
    ("vocab", "x = 1 vocab"), ("vocab", U + "private x <= 1 vocab"), ("vocab", U + "private x vocab"), ("vocab", "silu = 1 vocab"), ("vocab", "step = 1 vocab"), ("vocab = 100", "file = 100 vocab = file"), ("vocab", "\tvocab"), ("vocab", "\rvocab"),
    ("vocab", "# \u00e9\n vocab"), ("vocab", "; vocab"), ("vocab", "residual_scale = 1 vocab"), ("vocab", "private used_tokens vocab"), ("vocab", "used_tokens = all | 5 vocab"),
    ("d_model = 64", "d_model = private <= 64"), ("d_model = 64", U + "private 0 <= d_model <= 64"), ("d_model = 64", U + "private d_model <= 0"), ("d_model = 64", U + "private d_model"),
    ("d_model = 64", U + "private d_model = 1 | 2"), ("d_model = 64", U + "private d_model <= 64 step 0"), ("d_model = 64", U + "private d_model <= 64 step 3"), ("d_model = 64", U + "private 3 <= d_model <= 64 step 2"),
    ("d_model = 64", U + "private 3 <= d_model"), ("norm = RMSNorm(eps = 9)", U + "private e = 1 norm = RMSNorm(eps = e)"), ("norm = RMSNorm(eps = 9)", U + "private e <= 9 norm = RMSNorm(eps = e)"),
    ("norm = RMSNorm(eps = 9)", U + "private e norm = RMSNorm(eps = e, dim = e)"), ("norm = RMSNorm(eps = 9)", U + "private e private f = e norm = RMSNorm(eps = f)"),
    ("norm = RMSNorm(eps = 9)", U + "private e n = RMSNorm(eps = e) norm = RMSNorm(n, eps = 9)"), ("norm = RMSNorm(eps = 9)", U + "private norm = RMSNorm(eps = private)"),
    ("  m = MLP(hidden = 128", U + "private h = private <= 9 m = MLP(hidden = h"), ("  m = MLP(hidden = 128", U + "private h m = MLP(hidden = h"), ("  m = MLP(hidden = 128", U + "private m = MLP(hidden = private <= 9"),
    ("RMSNorm(eps = 9)", "RMSNorm(eps = 9) | RMSNorm(eps = 1)"), ("RMSNorm(eps = 9)", "LayerNorm(eps = 9)"), ("RMSNorm(eps = 9)", "RMSNorm"), ("RMSNorm(eps = 9)", "RMSNorm()"), ("RMSNorm(eps = 9)", "RMSNorm(9)"),
    ("gated", "gated = true"), ("gated", "gated, gated"), ("gated", "(gated)"), ("gated", "sinks"), ("gated", "softcap = 5"), ("gated", "selection_bias"), ("gated", "bias"),
    ("silu", "relu"), ("silu", "gelu"), ("silu", "relu2"), ("silu", "silu | relu2(min_step_bits = 0, clamp_bits = 1)"), ("silu", "[silu]"), ("silu", "mean"), ("silu", '"silu"'), ("silu", "layer[0].input"), ("silu", "flag"),
    ("hidden = 128", "hidden = private <= 0"), ("hidden = 128", "hidden = private 0 <= 8"), ("hidden = 128", "hidden = private 9 <= 8"), ("hidden = 128", "hidden = private"), ("hidden = 128", "hidden = 2 * 64"),
    ("hidden = 128", "hidden = later"), ("hidden = 128", "a, hidden = 128"), ("head_dim = 16", "head_dim = private <= 16"), ("RoPE(theta = 10000)", "private(states = 1, id = 0)"), ("RoPE(theta = 10000)", "private(per = block)"),
    ("10000)", "10000), mask = chunked"), ("10000)", "10000), mask = chunked(8, 8)"), ("10000)", "10000), mask = chunked(= 8)"), ("10000)", "10000), mask = chunked(8 | 9)"),
    ("10000)", "10000), mask = window(8)"), ("10000)", "10000), mask = causal | chunked(8)"), ("10000)", "10000), temperature = log_position(scale = 0.1, floor = 8)"),
    ("2 * [[a, m]]", "0 * [[a, m]]"), ("2 * [[a, m]]", "257 * [[a, m]]"), ("2 * [[a, m]]", "[[a, m], []]"), ("2 * [[a, m]]", "[[a, m]] | []"), ("2 * [[a, m]]", "[[[a, m]]]"), ("2 * [[a, m]]", "a | m"),
    ("2 * [[a, m]]", "[[a, m] | a]"), ("2 * [[a, m]]", "2 * a + [m]"), ("2 * [[a, m]]", "2 * ([a] | [m])"), ("2 * [[a, m]]", "[a, m] | [[a], [m]]"), ("2 * [[a, m]]", "[a, m | MLP(m)]"),
    ("2 * [[a, m]]", "2 * 2 * [[a, m]]"), ("2 * [[a, m]]", "[[a, m]] * 2"), ("2 * [[a, m]]", "[[a, m, norm]]"), ("2 * [[a, m]]", "1.0 * [[a, m]]"), ("2 * [[a, m]]", "[a, MLP((m))]"),
    ("2 * [[a, m]]", "[a, MLP(gated, m)]"), ("2 * [[a, m]]", "[a, MLP(m, hidden = 1, hidden = 2)]"),
    ("2 * [[a, m]]", "(" * 31 + "[[a, m]]" + ")" * 31), ("2 * [[a, m]]", "256 * [256 * [a, m]]"), ("2 * [[a, m]]", "256 * [(128 * [a, m])]"),
    *(("layers = 2 * [[a, m]]", U + "private n <= 9 layers = " + x) for x in ("n * [a, m]", "[n * [a], m]", "n * [a] + [m]", "n * [a] | n * [m]", "n * [[a, MLP(m, hidden = n)]]")),
    ("layers = 2", U + "private 3 <= n <= 2 layers = n"), ("layers = 2", U + "private 0 <= n <= 2 layers = n"), ("layers = 2", U + "private n = 1 | 2 layers = n"),
    ("model A", "model for"), ("model A", "model A = B"), ("model A", "Model A"), ("]] }", f"]] {NEEDS} {NEEDS} }}"), ("]] }", f"]] {ROOM(1)} {ROOM(1)[:-2]}2) }}"), ("]] }", f"]] {ROOM('vocab')} }}"),
    ("]] }", "]] require a }"), ("]] }", "]] require causal_layer(4) }"), ("]] }", f"]] {NEEDS.replace('[1, 2, 3]', '1')} }}"), ("]] }", f"]] {TWO} }}"),
    ("= -5", "= 4.5"), ("= -5", "= -1e2"), ("= -5", "= 0.0"), ("= -5", "= -0"), ("= -5", "= -5 | 5"), ("= -5", "= -5, bias"), ("= -5", "= -5, unit_bits = 0"), ("expect = 9", "expect = 9, tokens = private"),
    ("bytes(2)", "range(1, 2)"), ("bytes(2)", "bytes(0)"), ("bytes(2)", "bytes"), ("bytes(2)", "private"), ("for A", "for"), ("for A", "for A for A"), ("for A", "for A.s"),
    ("z = Piece", f"z = Piece tokenizer = {D}"), ("z = Piece", f'z = Piece tokenizer = file("../a", {D})'), ("z = Piece", f'z = Piece tokenizer = file("", {D})'), ("z = Piece", f"z = Piece tokenizer = file({D}0)"),
    ("z = Piece", f'z = Piece tokenizer = file({D}, "a")'), ("z = Piece", 'z = Piece tokenizer = file("a")'), ("z = Piece", f"z = Piece tokenizer = file({D.upper()})"), ("z = Piece", "z = Piece tokenizer = 5"),
    ("z = Piece", "z = Piece start_token = private"), ("z = Piece", "z = Piece start_token = 1 start_token = 1"), ("[flag, z]", "[start_token] start_token = 1"), (GUARDS[22 : GUARDS.index("flag")], ""), ("z = Piece", "z = Piece numerics = int"), ("z = Piece", "z = Piece any = Saturation"), ("z = Piece", "z = Piece file = Saturation"), ("constraints", "safeguards"), ("z = Piece", f"z = {JUDGE.replace('file', '')}"),
    ("z = Piece", "z = MLP(hidden = 1, act = silu)"), ("p = Probe", "P = Probe"), ("z = Piece", "z = Piece()"), ("z = Piece", "z = Piece z = Piece"), ("z = Piece", "z = p"), ("z = Piece", "z = Probe(p)"),
    ("z = Piece", "z = Piece | Saturation"), ("z = Piece", "z = Piece mean = Piece"), ("z = Piece", "z = Search"), ("z = Piece", "z = Logit(at_most = 1)"), ("z = Piece", "z = int(3)"),
    ("z = Piece", f"z = {SCORED.replace('any', 'all')}"), ("z = Piece flag = p", f"z = {SCORED} flag = z"), ("z = Piece", "z = JudgeAnswer"),
    ("at = final", "at = []"), ("at = final", "at = [final, final]"), ("at = final", "at = layer[0].output"), ("at = final", "at = final | private"), ("at = final", "at = [private]"),
    ("pool = mean", "window = 3, pool = any_token(window = 2)"), ("pool = mean", "min_hits = 1, pool = any_token(window = 2)"), ("pool = mean", "pool = mean, compare = sum_at_least"),
    ("pool = mean", "pool = any_token()"), ("pool = mean", "pool = mean(window = 2)"), ('"a\\\\.b"', "private(id = none, states = 1)"), ('"a\\\\.b"', "automaton(states = 1)"),
    ('"a\\\\.b"', '"a\\.b"'), ('"a\\\\.b"', '"a\nb"'), ('"a\\\\.b"', "private"), ('"a\\\\.b", on = reply', 'on = reply, "a"'),
    ("p or q and not r", "p or y"), ("p or q and not r", "flag"), ("p or q and not r", "true"), ("p or q and not r", "p | q"),
    ("p or q and not r", " or ".join(34 * ["p"])), ("p or q and not r", "not " * 33 + "p"), ("p = Probe", "flag = q p = Probe"), ("[flag, z]", "[flag] reveal = [z]"),
    ("flag = p or q and not r", ""), ("reveal = [flag, z]", ""), ("[flag, z]", "[z, z]"), ("[flag, z]", "[(256 * " * 9 + "[z]" + ")]" * 9), ("[flag, z]", "[y]"), ("[flag, z]", "z"), ("[flag, z]", "[none]"),
    ("[flag, z] }", "[flag, z] } x"), ("[flag, z] }", "[flag, z] } " + BASE),
]
texts = [((BASE if a in BASE else GUARDS).replace(a, b, 1), good) for good, some in enumerate((REFUSED, READ)) for a, b in some if a in BASE + GUARDS or 1 / 0]
texts = [(x if "z =" in x else x.replace("[flag, z]", "[flag]"), good) for x, good in texts]
union = BASE.replace("vocab", "used_tokens = private vocab") + OTHER + "model U = "
nested = lambda n: "[" * n + "1" + "]" * n
for base, changes in {
    VARIED: [("", "", 1), ("= 2 }", "= 1 }", 0), ("variant t", "variant s", 0), (TWO, TWO[:48], 0), ("context = 1 ", "", 0), ("= 1 ", "= 1 vocab = 100 ", 0), ("= 1 ", "= vocab ", 1), ("= 1 ", "= 1 context = 1 ", 0),
        ("= 2 }", "= 2 } x = 1", 0), ("= 2 }", f"= 2 }} {NEEDS}", 0), ("vocab", "context = 1 vocab", 0), ("variant t", "variant a", 1), ("= 2 }", "= 2 } variant u { context = 2 softmax = rounded_scores }", 1)],
    TOY: [("= 21", "= by_layer(2 * [1, none])", 1), ("= 21", f"= by_layer(file({D}))", 1), ("= 21", f"= file({D})", 0), ("= 21", "= by_layer(1)", 0), ("= 21", "= by_layer([0])", 0), ("= 21", "= by_layer([])", 1),
        ("= 21", "= by_layer([[1]])", 0), ("= 21", "= by_layer([by_layer([1])])", 0), ("= 21", "= by_layer([1], [1])", 0), ("= 21", "= by_layer(x = [1])", 0), ("= 21", "= by_layer", 0), ("= 21", "= 21 | 22", 0), ("= 21", "= private", 0),
        ("heads = 4", "heads = by_layer([4])", 0), ("= 500000", "= by_layer([1])", 0), ("pos = rope", "pos = by_layer([rope])", 0), ("pos = rope", "pos = rope | by_layer([none])", 1), ("= 728775799", "= by_layer([1])", 0),
        ("eps = 1000", "eps = by_layer([private])", 0), ("eps = 1000", "eps = by_layer([1 | 2])", 0), ("eps = 1000", "eps = by_layer([1]) | private", 1), ("= code9x3", "= by_layer([code9x3, none])", 1), ("= code9x3", f"= by_layer(file({D}))", 0),
        ("= int(9)", "= by_layer([int(9), uint(8)])", 1), ("int(9)", "int(by_layer([9]))", 0), ("int(9)", "range(1, 2)", 0), ("= int(23), norm", "= range(high = -2, low = 1), norm", 1), ("= int(23), norm", "= range(1, high = 2), norm", 1),
        ("= int(23), norm", "= range(1), norm", 0), ("= int(23), norm", "= range(1, 2, 3), norm", 0), ("= all_pv_scale", "= 5", 1), ("= all_pv_scale", "= -5", 0), ("= all_pv_scale", "= [1, [], [[2]]]", 1), ("= all_pv_scale", "= [-1]", 0),
        ("= all_pv_scale", f"= file({D})", 1), ("= all_pv_scale", f"= [file({D})]", 0), ("= all_pv_scale", f"= by_layer([file({D})])", 0), ("= all_pv_scale", "= by_layer([1, [2], none])", 1), ("= all_pv_scale", "= [none]", 0),
        ("= all_pv_scale", "= [private]", 0), ("= all_pv_scale", f"= {nested(8)}", 1), ("= all_pv_scale", f"= {nested(9)}", 0), ("= all_pv_scale", f"= by_layer({nested(9)})", 1), ("= all_pv_scale", "= [1] | [2]", 1),
        ("[2, 13]", "[2, 0]", 0), ("[2, 13]", f"[2, {2**40}]", 0), ("theta = 500000", "theta = none", 0), ("theta = 500000, ", "", 1), ("flag = signed", "flag", 0), ("range_check = keygen", "", 0), ("act = piecewise", "act = silu", 0),
        ("mask_bits = 23", "mask_bits = 23, max_logit = none", 0), ("]]\n}", f"]] {TWO} }}", 0), ("= table,", "= blockwise(table, chunk = 1, block = 1, own_chunk = blocks, rescale_factors = [], rescale_bits = 0, guard_bits = 0),", 1)],
    INT: [("", "", 1), ("rotation = private", "rotation = by_layer([1])", 0), ("rotation = private, amplitude = private", "rotation = 1, amplitude = 1", 0), ("none | rope", "rope | rope", 0), ("amplitude = private", "amplitude = [1] | 2", 1)],
    GENERAL: [("", "", 1), ("private 0 <= 8", "0", 1), ("private 0 <= 8", "depth", 0), ("tile = 128", "tile = 0", 0), ("bias_block = private", "bias_block = 1 | 2", 0), ("= causal", "= window(private 2 <= 4 step 2)", 1),
        ("private experts", "private 0 <= experts", 0), ("Scale(private)", "Scale(by = 1 | 2)", 1), ("= implied", "= 5", 0)],
    HYBRID: [("", "", 1), ("out_low = out", "out_low = none", 0), ("[int(12), ", "[", 1), ("[int(12), ", "[12, ", 0), ("pos = none", "pos = RoPE(theta = 1)", 0), ("= 3680", "= implied", 0), ("= private, norm =", "= -1, norm =", 1)],
    union + "B | A": [("", "", 1), ("B | A", "A", 0), ("B | A", "A | A", 0), ("| A", "| A | B", 0), ("| A", "| A | U", 0), ("| A", "| A model V = A | B | U", 0), ("= 128 soft", "= 64 soft", 0), ("= 100", "= 99", 0),
        ("| A", "| A {}", 1), ("| A", f"| A {{ {NEEDS} {ROOM(1)} }}", 1), ("| A", "| A { x = 1 }", 0), ("used_tokens = private ", "", 0), ("exact", "rounded", 1), ("model B", "model A", 0), ("model U", "model A", 0)],
    SHORT: [("heads = 4, ", "", 0), ("head_dim = 128, ", "", 0), ("pos = rope, ", "", 0), (", softmax = bit_curve", "", 0), (", act = piecewise", "", 0), ("top_k = 1, ", "", 0), ("pos = none", "pos = none, temperature = log_position(floor = 1)", 0), ("first_kv = int(23), ", "", 1), ("  head = Head(proj = CodedLinear)", "", 0), ("vocab = 1248", "", 0),
        ("Head(proj = CodedLinear)", "Head", 0), ("gated,", "gated, down = Linear,", 1), ("gated,", "gated, norm = RMSNorm,", 1), ("gated,", "gated, norm = RMSNorm(out = clamped),", 1), ("gated,", "gated, down = Linear(weights = int),", 0),
        ("gated,", "gated, down = Linear(),", 0), ("  vocab", "embedding = Embedding(norm = RMSNorm) vocab", 1), ("RoPE(theta = 500000, table = nearest)", "RoPE", 1), ("[attention, mlp]", "[attention, mlp, MLP]", 0), ("expert = expert,", "", 0),
        ("  constants = ", "  constants = none # ", 0), ("  constants = ", "  # ", 0), ("  constants = ", f"  x = file({D}) constants = x # ", 0), ("  vocab", "scales = private vocab", 1), ("  vocab", "scales = none vocab", 0)],
    LIKE: [(", table = recurrence", "", 0), ("(coefs = private)", "", 1), ("exp16", "exp16(17)", 1), ("none | rope", "none | rope | RoPE", 1)],
    PAR: [("", "", 1), ("[]", "[] start_token = any", 0), (", proofs = 9", "", 0), ("work = 21", "", 0), ("work = 21", "work = 0", 0), ("[]", "[] cards = 8", 0), ("proofs = 9", "proofs = 0", 0), ("blake2b", "sha256", 0),
        ("[]", "[roots, pairs, places] linked = 5", 1), ("[]", "[] linked = true", 0), ("= 9", "= 9, cards = 8, toy = true, circuit = [1, 2]", 1), ("= 9", "= 9, circuit = 1", 0), ("= 9", f"= 9, circuit = file({D})", 0), ("= 9", "= 9, byte_price = 1", 0),
        ("= 8", "= 8, byte_price = 1, circuit = search, matrices = [[1, 2, 3, 4]]", 1), ("[]", "[] judge_key = Key(length = 1, slots = 1)", 1), ("[]", "[pairs, pairs]", 0), ("[]", "[] x = 1", 0), ("[Key", "2 * [Key", 1),
        ("whole", "whole | shared", 0), ('name = "a", ', "", 1), ('[Key(name = "a", length = 64, slots = 8)]', "[]", 0), ("protocol P", "protocol P for A", 0)],
}.items():
    texts += [(base.replace(a, b, 1), good) for a, b, good in changes if a in base or 1 / 0]
mixed = re.sub(r"= 100\b", "= 262144", OTHER).replace("= 128 s", "= 1024 s")
texts += [("", 0), (GUARDS + PAR, 0), (BASE + BASE, 0), ("model U = A | B " + BASE + OTHER, 0), (BASE + PAR, 0), (PAR + PAR, 0), (INT + mixed + "model U = B | Transformer", 0)]
texts += [(y, name[:-6] not in ("maverick", "nemotron")) for name, x in EXAMPLES.items() for y in [re.sub("prove .*", "", x)]] + [(x, 1) for x in FULL.values()]


def printed(text):
    try:
        return spec.canonical(spec.read(text))
    except spec.Error:
        return None


for text, good in texts:
    assert bool(found := printed(text)) == good and (not good or repr(spec.read(found)) == repr(spec.read(text))), text  # All that follows reads this value.

assert "pool = mean, threshold = -5, compare = mean_at_least" in printed(GUARDS) and "reveal = [z, flag, q, p]" in printed(GUARDS.replace("[flag, z]", "[z, flag, q, p]"))
assert "used_tokens = all" in printed(BASE.replace("d_model = 64", U + "private d_model <= 64")) and "used_tokens" not in printed(BASE.replace("vocab", U + "vocab"))
WHOLE = [(BASE, 1), (BASE + GUARDS + GUARDS, 0), (BASE + GUARDS + "constraints H for A { y = Piece reveal = [y] }", 0), (BASE + GUARDS.replace(" for A", ""), 1), (OTHER + GUARDS, 0), (union + "A | B " + GUARDS, 0), (union + "A | B " + GUARDS.replace("for A", "for U"), 1), (GUARDS, 0), (PAR, 0)]
WHOLE += [(f"{VARIED} {x} {GUARDS}", good) for x, good in (("prove A.t", 1), ("prove A . s", 1), ("prove A.u", 0), ("prove B.s", 0), ("prove A", 0), ("prove A.s prove A.s", 0), ("", 0))]
WHOLE += [(BASE + "prove A.s", 0), (VARIED + GUARDS + "prove A.s", 0), (VARIED, 0), (VARIED + "prove A.t", 1)]
many = INT.replace("Transformer", "A").replace("out_scale = private", "out_scale = " + " | ".join(f"by_layer(file(0x{i:064}))" for i in range(56)))
WHOLE += [(many + GUARDS.replace("z = Piece", f"z = Piece tokenizer = file(0x{i:064})"), i < 56) for i in (55, 56)]


def whole(text):
    try:
        return "".join(spec.texts(spec.whole(text)).values())
    except spec.Error:
        return None


assert all(bool(x := whole(text)) == good and (not good or whole(x) == x) for text, good in WHOLE)
FILES = [("[]", 1), ("[0,-1,[],[[2]]]", 1), (nested(8), 1), (f"[{'9' * 40},-{'9' * 40}]", 1), (nested(9), 0), ("[1," * 9 + "1" + "]" * 9, 0), (f"[{'9' * 41}]", 0)]
FILES += [(x, 0) for x in ("", "1", "[1]\n", "[1, 2]", "[-0]", "[01]", "[1,]", "[,1]", "[1]]", "[[1]", "[1][1]", "[-]", "[1-1]", "[1.0]", "[1e1]", '["1"]', "[true]", "[" * 10**5)]
for text, good in FILES:
    try:
        assert spec.filed(spec.unfiled(text.encode()))[0] == text.encode() and good
    except spec.Error:
        assert not good, text

far, soft = FULL["hidden-128K.model"], "blockwise(exp16(17), chunk = 8192, block = 2048, own_chunk = blocks, rescale_factors = [4], rescale_bits = 2, guard_bits = 0)"
rules = lambda name, *items, more="": f"constraints C for {name} {{ start_token = 5 {more} {' '.join(items)} reveal = [{', '.join(x.split()[0] for x in items)}] }}"
PROBE = "p = Probe(at = final, weights = bytes(2), pool = last_token, threshold = 0)"
OFFERED = {  # text: old, new, and words of the refusal
    TOY: [("", "", None), ("head_dim = 128", "head_dim = 64", "head_dim"), ("top_k = 1", "top_k = 2", "top_k"), ("512, gated", "512", "gated"), ("int(9)", "int(11)", "out.weights"), ("int(9)", "uint(9)", "out.weights"),
        ("residual_gain = none", "residual_gain = 1", "residual_gain"), ("= 36439", "= none", "residual_gain"), ("bits = 12", "bits = 13", "out.bits"), ("eps = 1000", "eps = private", "keygen"), ("pos = rope", "pos = rope | none", "keygen"),
        ("= standard", "= none", "nonlinearity_bound"), ("= nearest", "= recurrence", "table"), ("amplitude = 512", "amplitude = by_layer(2 * [512, none])", "RoPE"), ("theta = 500000", "rotation = 1", "theta"), ("500000", "500000, rotation = 1", "theta or rotation"), ("= nearest", "= nearest, period = 8", "period"),
        ("heads = 4", "heads = 6", "q_scale"), ("k_spectral_bound = none", "k_spectral_bound = 1", "both"), ("none,\n      k_spectral_bound = none", "implied, k_spectral_bound = implied", "both"), ("= all_pv_scale", "= [1, 2, 3]", "pv_scale"), ("= all_pv_scale", "= 7", "by_layer"),
        ("v_shift = 3", "v_shift = by_layer(2 * [3, none])", None), ("v_shift = 3", "v_shift = by_layer(4 * [3])", "by_layer"), ("v_shift = 3", "v_shift = by_layer([3, none, 3])", "by_layer"), ("v_shift = 3", "v_shift = by_layer([3, 3 * [none]])", "by_layer"),
        (", residual_scale = 1, norm = outer", "", "MLP in a layer"), ("all_expert_down_scale)", "all_expert_down_scale, norm = outer)", "expert.norm"), ("[attention, mlp]", "[mlp, attention]", "layer"), ("[attention, mlp]", "[attention, mlp, mlp]", "three"),
        ("[2, 13]", "[1, 13]", "curves"), ("[2, 13]", "[2]", "steps"), ("d_model", "used_tokens = 1248 d_model", "used_tokens"), ("scale = 1, shift = 5", "scale = 2, shift = 5", "Head.scale"),
        ("proj = coded", "proj = Linear(weights = int(9))", "max_logit"), ("softmax = table,", f"softmax = {soft},", "blockwise"), ("pos = rope", "pos = rope, mask = chunked(8)", "chunked"), ("qkv = coded", "qkv = CodedLinear(coded, max_sum = 5)", "max_sum"),
        ("]]\n}", f"]] {NEEDS} }}", "require"), ("offset = -1", "offset = -1, out_bits = 9", "out_bits"), ("offset = -1", "offset = -1, pins = 1", "cells"),
        ("", rules("Toy", PROBE.replace("last_token", "after_question")), "Question"), ("", rules("Toy", PROBE.replace("bytes(2)", "int(16)")), "weights"), ("", rules("Toy", PROBE, more=f"s = {SCORED}"), "revealed"),
        ("", rules("Toy", PROBE, f"j = {JUDGE}", "flag = p or j"), None), ("", rules("Toy", PROBE, more=f"j = {JUDGE}"), "revealed"), ("", rules("Toy", f"j = {JUDGE}", "flag = p or j", more=PROBE), "revealed"),
        ("", rules("Toy", "z = Zero"), "Zero"), ("", rules("Toy", PROBE, more=f"tokenizer = file({D})"), "tokenizer"), ("", rules("Toy", 'r = Regex("a", on = reply)'), "tokenizer"),
        ("", rules("Toy", "r = Regex(private(states = 64), on = reply, control = read)"), "control"), ("", rules("Toy", f"r = Regex(private(id = {2**31}, states = 64), on = reply)"), "ids"), *(("", rules("Toy", PROBE).replace("= 5", x), "start_token") for x in ("= any", "= 1248")), ("  vocab", "scales = private vocab", "scales")],
    INT: [("", "", None), ("commit_proof", "keygen", "keygen"), ("= 40", "= 43", "pv_shift"), ("= 1024", "= 8191", "pv_shift"), ("exp16(17)", "exp18(17)", "exp16"), ("sigmoid11", "sigmoid10", "gate"), ("= 7900000", "= 7900001", "max_sum"),
        ("q_scale = private", "q_scale = 65535", None), ("q_scale = private", "q_scale = 65536", "q_scale"), ("q_scale = private", "q_scale = [64 * [1]]", "public sizes"), ("gate_scale = private", "gate_scale = 5", "96"),
        ("eps = private", f"eps = {2**90}", "eps"), ("out_scale = private", "out_scale = by_layer(48 * [1])", None), ("out_scale = private", "out_scale = by_layer(47 * [1])", "by_layer"), ("private rope", "rope", "turns"), ("amplitude = private", "amplitude = 512 | 1024", "RoPE"), ("<= 48", f"<= {2**39}", "depth"),
        ("experts = experts", "experts = experts | 32", "experts"), ("hidden = d_expert", "hidden = d_expert | 128", "hidden"), ("flag = none", "flag = signed", "flag"), ("= implied", "= none", "q_spectral_bound"), ("-4227200", "-4227199", "Embedding"),
        ("  outer = RMSNorm(eps = private", "private e outer = RMSNorm(eps = e", "variable"), ("]]\n}", f"]] {NEEDS[:-2]}, 4]) }}", "last"), ("none | rope", "none | rope, temperature = log_position(scale = 0.1, floor = 8192)", "floor")],
    HYBRID: [("", "", None), ("[attn | moe]]", "[mamba]]", "layer"), ("= 64", "= 32", "head_dim"), ("selection_bias, ", "", "selection_bias"), ("up2 | up3", "up2 | up3 | coded", "up"), ("= standard", "= extended", "scan"), ("= 1024,", "= 512,", "latent"),
        ("dt_scale = private", "dt_scale = 32", "dt_scale"), ("relu2_routed", "relu2_shared", "act"), ("relu2_shared", "relu2_routed", "act"), ("= private, norm =", "= 257, norm =", "residual_scale"), ("norm_eps = ssm_eps", "norm_eps = ssm_eps | 1048576", "norm_eps"), ("eps = private", "eps = 4194305", "eps"),
        ("eps = private", "eps = 4194304", None), ("eps = private", "eps = 8 * [1]", "eps"), (",\n                         out_scale = private", "", "out_scale"), ("]]\n}", "]] require causal_layer(group = 4) }", "causal_layer")],
    GENERAL: [("", "", None), ("kv_heads = heads", "kv_heads = 4", "kv_heads"), ("private rope_a", "rope_a", "pos"), ("mask = causal", "mask = window(1024 | 1025)", "window"), (", parallel = private", "", "parallel"), ("norm = inner", "norm = RMSNorm(inner, residual_gain = 1)", "residual_gain"),
        ("bias_block = private", "bias_block = 1", "bias_block"), ("max_top_k = 8, logit_bias = private", f"max_top_k = {2**39}, logit_bias = 1", "max_top_k"), ("routing_coefs = private", "routing_coefs = 7 * [(8 * [1])]", None), ("routing_coefs = private", "routing_coefs = 7 * [1]", "routing_coefs")],
    far: [("", "", None), (", period = 8192", "", "period"), ("floor = 8192", "floor = 8192, offset = 0", "offset"), ("private heat", "heat", "temperature"), ("rope, mask = chunked(8192)", "rope", "chunked"),
        ("pos = none, t", "pos = none | rope, t", "beside RoPE"), ("= extended", "= standard", "scan"), ("2, 1]", "2]", "rescale_factors")],
    EXAMPLES["bf16-alone.model"]: [("", "", None), ("<= 6144", "<= 6144 step 256", "step"), ("eps = eps", "eps = eps, dim = private", "eps"), ("  private eps", "eps = private", "eps"), ("  private eps", "eps = 1", None), ("  private eps", "eps = 0", "eps"),
        ("  private eps", f"eps = {2**40 - 1}", "eps"), ("pos = none)", "pos = private)", "together"), ("pos = none, t", "pos = RoPE(theta = 5), t", "beside RoPE"), ("silu, gated", "silu", "gated"), ("heads = heads", "heads = heads | 8", "heads"), ("500000", "1", "theta"), ("500000", "5.000000000000001", "digits"), ("500000", "1e15", "digits"), ("pos = none)", "pos = none, mask = chunked(8192), kv_map = private)", "kv_map"),
        *(("500000", f"5, scaling = llama3(factor = {a}, low_freq_factor = 1, high_freq_factor = {b}, original_context = 64)", why) for a, b, why in ((1, 1.000000001, None), (0.9, 2, "llama3"), (1, 1.0000000009, "llama3"))), ("top_k = 1", "top_k = 2", "top_k"),
        ("on_input", "on_output", "weight"), ("on_input", "on_input, normalize = none | unit", None), ("on_input", "on_input, normalize = chosen", "normalize"), ("mlp | moe]", "mlp | moe] | [plain]", "layer"), ("]]\n}", f"]] {NEEDS} }}", "require"), ("", rules("Bf16", "z = Zero"), None), ("", rules("Bf16", "z = Saturation"), "Saturation")],
    EXAMPLES["hidden-bf16.model"]: [("", "", None), ("32768", "15", "dt_clamp"), ("= chosen", "= unit", "normalize"), ("gain = private, ", "", "gain"), ("act = square", "act = silu, gated", "relu2"), ("(eps = private)", "(eps = eps)", "eps"), ("(eps = private)", "(eps = private, dim = private)", "dim")],
}
files = specified.named_files([ROOT / "tests/full/toy.model"])
offered = [(text.replace(a, b, 1) if a else text + b, why) for text, some in OFFERED.items() for a, b, why in some if a in text or 1 / 0]
for text, why in offered:
    try:
        schemes.check(specified.with_files(spec.whole(text), files), "bit_curve" in text, "Judge" in text)
        assert not why, text
    except spec.Error as found:
        assert why and why in str(found), (text, found)

assert all(specified.load(ROOT / "examples" / x).families == spec.read(y).families for x, y in FULL.items() if x != "toy.model")
FILLED = [  # changes to the toy's text and to its constants, and words of the refusal
    ("", "", "", "", None), ("", "", '"Head.shift":5,', "", "Head.shift"), ("CodedLinear", "CodedLinear, shift = 5", "", "", "nothing reads"), ("CodedLinear", "CodedLinear, shift = 5", '"Head.shift":5,', "", None),
    ("", "", '"Head.shift":5', '"Head.shift[]":[5,5,5,5]', "by layer"), ("", "", '"MLP.shift":21', '"MLP.shift":21,"MLP.shift[]":[21,[],21,[]]', "once"), ("", "", '"MLP.shift":21', '"MLP.shift[]":[21,[],20,[]]', None),
    *(("", "", '"MLP.shift":21', '"MLP.shift[]":' + x, "MLP.shift") for x in ("[21,21,21,21]", "[21,[],21]", "[21,[],[],[]]", "21", '[21,"none",21,[]]', "[21,[],0,[]]")),
    *(("", "", '"MLP.down.weights":"int(8)"', '"MLP.down.weights":' + x, "") for x in ('"int(08)"', '"int( 8)"', '"int(width = 8)"', '"int"', "8", '"signed"', '"int(8) "', '["int(8)"]', "null", "8.0", '{"width":8}', '"\\u0061"')),
    ("", "", '"MLP.down.weights":"int(8)"', '"MLP.down.weights[]":["int(8)",[],"int(9)",[]]', None), ("", "", '"MLP.norm.eps":1000', '"MLP.norm.eps":"private"', "scales"), ("  vocab", "scales = private vocab", "", "", "scales"),
    *(("", "", '"MLP.norm.eps":1000', f'"MLP.norm.eps":"{x}"', "as it is printed") for x in ("private ", " private", "(private)", "1000")), ("", "", '"none"', '"none "', "as it is printed"),
    ("  vocab", "scales = private vocab", '"MLP.norm.eps":1000', '"MLP.norm.eps":"private"', "in the text"), ("", "", '"MLP.residual_scale":1,', "", "MLP in a layer"), ("", "", '"MoE.expert.shift"', '"MoE.expert.residual_scale":1,"MoE.expert.shift"', "residual_scale"),
    ("", "", '"MoE.expert.shift"', '"MoE.expert.norm.eps":1,"MoE.expert.shift"', "MoE.expert.norm"), ("", "", '"MLP.norm.code"', '"MLP.hidden":512,"MLP.norm.code"', "nothing reads"), ("expert = expert,", "", "", "", "lacks"),
    ("theta = 500000, ", "", '"Attention.pv', '"Attention.pos.theta":500000,"Attention.pv', "nothing reads"), ("", "", "{", "{ ", "JSON"), ("", "", '"Head.scale":1,"Head.shift":5', '"Head.shift":5,"Head.scale":1', "JSON"),
    ("", "", '"Head.shift":5', '"Head.shift":5,"Head.shift":5', "JSON"), ("", "", ":1000", ":-0", "JSON"), ("", "", ":1000", ":" + nested(9), "JSON"),
]
table = (ROOT / "examples/toy.constants").read_text()
with TemporaryDirectory() as work, TemporaryDirectory() as beside:  # as the converter names it
    Path(work, "model").write_text(SHORT), Path(beside, "constants").write_text(table)
    assert specified.load(Path(work, "model"), beside=[beside]).written
FILLED = [(SHORT.replace(a, b, 1), table.replace(c, d, 1), why) for a, b, c, d, why in FILLED if a in SHORT and c in table or 1 / 0]
FILLED = [(text.replace(spec.hashed(table.encode()), spec.hashed(x.encode())), x, why) for text, x, why in FILLED]
for text, x, why in FILLED:
    try:
        schemes.check(own := specified.with_files(spec.read(text), {spec.hashed(x.encode()): x.encode()}), True)
        assert why is None and spec.canonical(own) == printed(text) and spec.read(spec.full(own)).families == own.families, (why, text, x)
    except spec.Error as found:
        assert why is not None and why in str(found), (why, found)

# Fields and axes that are read by name are the catalog's.
known = {(name, key): f for own in LANGUAGES.values() for name, x in own.nodes.items() for key, f in x.items()}
for path in ROOT.glob("statement/*.py"), ROOT.glob("functions/*/takes.py"):
    for name, key, more in {x for y in path for x in re.findall(r"\b(\w+)\.([a-z_]+)((?:\.[a-z_]+)*)", y.read_text()) if (x[0][0].isupper() or x[0] in ("blockwise", "clamped")) and any(x[0] == z for z, _ in known)}:
        assert (name, key) in known and {*more.split(".")[1:]} <= {"n", *(z for _, z in known)}, (name, key, more)
read = {x for y in ROOT.glob("statement/*.py") for x in re.findall(r'\[2]\)\.get\("(\w+)"', y.read_text())}
axes = {y for x in FIELDS.values() for f in x.values() for y in (number(f.types)[1] or "_").split(",") if not y.isdigit()}
assert read <= {z for _, z in known} and axes == {*arrays.SIZES, *"_ d_model tiles channels planes curve terms".split()}

# A change of these that moves a meaning raises the number in spec.digest.
catalog = re.sub("#.*\n", "", (ROOT / "statement/catalog.txt").read_text())
assert (found := spec.hashed(catalog.encode())[:16]) == "e4fc0da273acf08b", found

draw, words = random.Random(0), [re.findall(r'\s+|\w+|.', text) for text, good in texts if good and len(text) < 7000]
for _ in range(2000):  # Changed texts are read or refused, and nothing else happens.
    own, other = [*draw.choice(words)], draw.choice(words)
    at = draw.randrange(len(own))
    own[at : at + draw.randrange(3)] = other[(start := draw.randrange(len(other))) : start + draw.randrange(4)]
    texts.append(("".join(own), found := printed("".join(own))))
    assert not found or printed(found) == found
    try:
        found and found[0] == "m" and schemes.check(specified.with_files(spec.read(found), files), lenient=True)
    except spec.Error:
        pass

if os.environ.get("CASES"):
    cases = [{"text": x, "canonical": (y := printed(x)), "digest": y and spec.digest(y)} for x, _ in texts]
    cases += [{"spec": x, "canonical": (y := whole(x)), "digest": y and spec.whole_digest(spec.whole(x))} for x, _ in WHOLE]
    cases += [{"file": x, "read": bool(y)} for x, y in FILES] + [{"offered": x, "toy": "bit_curve" in x, "refused": y} for x, y in offered]
    cases += [{"filled": x, "constants": y, "refused": z} for x, y, z in FILLED]
    print(*map(json.dumps, cases), sep="\n")
for program in sys.argv[1:]:
    with TemporaryDirectory() as work:

        def ask(task, text):
            Path(work, "text").write_text(text)
            done = subprocess.run([program, task, f"{work}/text"], capture_output=True, text=True)
            return None if done.returncode else done.stdout

        for text, _ in texts:
            assert ask("print", text) == (found := printed(text)), text
            assert not found or spec.digest(found) in ask("digest", text), text
        assert all(ask("blocks", text) == whole(text) for text, _ in WHOLE)
print("ok")
