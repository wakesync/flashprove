# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""reference/bf16.py, bf16_mixed.py and bf16_long.py against the calls of the planned programs, on made-up weights that the commit proof admits.

    python3 tests/reference_bf16.py [prove] [CASE:KIND[:SEED] ...]

With prove the CPU prover makes and checks commit proofs and batch, so all rules hold on what is compared. Without it only the pass runs.
"""

import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
from functions.exact import ends, gadgets, model as exact
from functions.exact.format import NORM_GRID, POINT, sigmoid_steps
from functions.exact.ends_model import read
from plan.extra import extra

LONG = os.environ.get("SEEN_LONG")
own = extra("functions.far.model") if LONG else extra("functions.hybrid.model") or exact
RAW_BF16, HALVED = True, getattr(own, "HALVED", ())


def call(name, args, bufs, config):
    """For the prover. It keeps what norms, probes and head give."""
    if os.environ.get("SEEN_PASS") and (name in ("exact_lay", "exact_squares") or name.startswith("far_") and name != "far_attend"):
        return
    own.call(name, args, bufs, config)
    match name:
        case "exact_qkv" | "scan_in" | "ends_exact_margins":
            x, r = exact.normed(bufs)
            found = x * np.ldexp(r.astype(float), NORM_GRID)
        case "ends_exact_level":
            found = read(bufs["table"], ends.LEVEL_LIMBS)
        case _:
            return
    if "ceiling" in bufs:
        rows = args["first"] * args["rows"] + np.arange(args["slots"] * args["rows"])
        rows = (rows + np.c_[: len(found) : bufs["factor"].shape[1]]).ravel()
        margins = exact.get(bufs).part("sum")[0].reshape(len(rows), -1)
        most = read(bufs["ceiling"], ends.CEILING_LIMBS)[:, None] - bufs["values"].reshape(margins.shape).astype(object)
        found = found, rows, most - (margins >> POINT - 10)
    with open(os.environ["SEEN"], "a") as file:
        print(json.dumps([name, found], default=np.ndarray.tolist), file=file)


HEAD = """model Toy {{ numerics = bf16 vocab = 512 used_tokens = {used} {variant}
    {sizes} {norm} half = MLP(hidden = n, act = silu, gated) mlp = MLP(hidden = {hidden}, act = silu, gated)
    moe = MoE(experts = e, top_k = 1, router = sigmoid, weight = on_input, expert = half, shared = half{more})"""
CLASS = dict(used="private", context=64, norm="private eps norm = RMSNorm(eps = eps)", hidden="private <= 256", more="")
CLASS["sizes"] = "private d_model <= 128 private h <= 4 private k <= 3 private n <= 128 private e <= 4"
PUBLIC = CLASS | dict(used=200, norm=f"norm = RMSNorm(eps = {0xA7C5AC << 31})", hidden=256, sizes="d_model = 128 h = 4 k = 2 n = 128 e = 4")
ROPE, attention = "RoPE(theta = 500000)", lambda *words: " | ".join(f"Attention(heads = h, kv_heads = k, head_dim = 128, {x})" for x in words)
SCALED = "RoPE(theta = 1e4, scaling = llama3(factor = 8, low_freq_factor = 1, high_freq_factor = 4, original_context = 512))"
ALONE = "private depth <= 3 layers = depth * [[%s, mlp | moe]] }"
PAIRED = f"""local = {attention("pos = RoPE(theta = %s, period = 64), mask = chunked(64)")}
    global = {attention("pos = none, temperature = log_position(scale = 0.1, floor = 64, rounding = apart)")}
    body = 3 * [[local, mlp | moe]] + [[global, mlp | moe]] layers = body + [[local, mlp | moe]] | body
    variant short {{ context = 63 softmax = exact_scores }} variant long {{ context = 1024 softmax = rounded_scores }} }} prove Toy.%s"""
MENU = attention(f"pos = {SCALED} | {ROPE}", "pos = none, temperature = none | log_position(scale = 0.3, floor = 20, offset = 2, rounding = joint)")
TWO, MAPPED = attention(f"pos = none | {ROPE}"), attention(f"pos = none | {ROPE}, kv_map = private")
FREE = dict(norm="norm = RMSNorm(eps = private, dim = private)", more=", normalize = none | unit")
SHOWN = f"""local = {attention("pos = " + ROPE)} global = {attention("pos = none, temperature = log_position(scale = 0.1, floor = 48, rounding = joint)")}
    layers = [[local, mlp], [global, moe], [local, moe]] }}"""
MIXED = """private depth <= 3 square = relu2(min_step_bits = 20, clamp_bits = 15)
    mixer = %s | Mamba2(heads = 4, head_dim = 64, state = 128, conv = 4, groups = 2, bc_bits = 14, dt_clamp = [-40, 32768], decay_cutoff = 24,
    gate_grid_bits = 29, norm = RMSNorm(eps = private%s))
    many = MoE(experts = private <= 8, top_k = private <= 3, router = sigmoid_lut, selection_bias, normalize = chosen, gain = private, shared_gain = private,
    input_gains = separate, weight = on_output, latent = 128, expert = MLP(hidden = private <= 128, act = square), shared = MLP(hidden = private <= 256, act = square))
    layers = depth * [[mixer, mlp | moe | many] | [mixer]] }"""
SOME = MIXED.replace("private depth <= 3", "").replace("mixer = %s |", "a = %s m =").split("depth *")[0] + "%s }"
CASES = {  # the text, its function, and the program's settings
    "alone": (CLASS, ALONE % MENU, "exact", {}),
    "short": (CLASS | dict(context=128), ALONE % MENU, "exact", dict(slots=2)),
    "cards": (CLASS | dict(context=128), ALONE % MENU, "exact", dict(positions=128, cards=4)),
    "packed": (CLASS | dict(context=128), ALONE % MENU, "exact", dict(positions=128, packed=True)),
    "private": (CLASS, ALONE % attention("pos = private, temperature = private, scale = private"), "exact", dict(cards=1)),
    "free": (CLASS | FREE, ALONE % MAPPED, "exact", {}),
    "public": (PUBLIC, SHOWN, "exact", {}),
    "laid": (CLASS, ALONE % TWO, "exact", dict(model=dict(layers=2, heads=2, sources=2, vocabulary=222))),
    "mixed": (CLASS, MIXED % (MENU, ""), "hybrid", {}),
    "states": (CLASS | dict(context=256), MIXED % (TWO, ""), "hybrid", dict(positions=256, cards=1, sides=0)),
    "shared": (CLASS | FREE | dict(context=128), MIXED % (MAPPED, ", dim = private"), "hybrid", dict(positions=128, packed=True)),
    "llama": (CLASS, MIXED % (TWO, ""), "hybrid", dict(model=dict(blocks="*G*G", heads=2, sources=2, vocabulary=222))),
    "nemotron": (CLASS, MIXED % (TWO, ""), "hybrid", dict(model=dict(blocks="MEM*E", heads=2, sources=1, width=64, pool=6, chosen=2, vocabulary=222))),
    "some": (CLASS, SOME % (MENU, "", "[[m, many] | [m], [a], [m | a, moe], [a, mlp | many], [m, mlp | moe]]"), "hybrid", {}),
    "still": (CLASS, SOME % (attention("pos = none"), "", "[[m, many], [m], [a, many], [a, mlp | moe]]"), "hybrid", dict(model=dict(blocks="MEM*E", heads=2, sources=1, vocabulary=222))),
    "paired": (CLASS, PAIRED % (500000, "short"), "paired", dict(long=True)),
    "long": (CLASS, PAIRED % (500000, "long"), "far", dict(slots=2, length=128)),
    "longer": (CLASS, PAIRED % (777, "long"), "far", dict(slots=2, length=256)),
    "total": (CLASS, PAIRED % (500000, "long"), "far", dict(length=128, total=True)),
}
if not (ROOT / "functions/far").exists():
    CASES = {name: x for name, x in CASES.items() if x[2] in ("exact", "hybrid")}
FAST = "usual rare steep wild sparse tiny huge ties zero".split()
PROVED = dict(x.split(":") for x in "alone:wild short:sparse cards:steep packed:ties private:huge free:rare public:steep laid:usual".split())
PROVED |= dict(mixed="wild", states="usual", shared="rare", llama="steep", nemotron="usual", some="rare", still="steep")
PROVED |= dict(paired="tiny", long="usual", longer="rare", total="wild")
LARGE = "long", "longer", "total"


def made_up(draw, c, fixes, function, kind):
    """All files, with any numbers wherever the commit program leaves them free."""
    from functions.exact.frame import pieces
    from functions.hybrid.rules import shared
    from reference.bf16_mixed import VACANT
    from statement import turns
    from statement.fixed import in_four

    W, H, S, N, E, V, T = (*map(c.get, ("width", "heads", "sources", "neurons", "experts")), c["ends"]["lines"], c["turns"])
    strict, pins, paired = fixes.get("strict", []), fixes.get("pins", {}), function in ("paired", "far")
    d = max(int(draw.choice([W, 1, 100, 100, 77])), pins.get("width", 0)) if "width" in strict else W
    K, used = int(draw.choice(pins.get("groups") or range(1, S + 1))), pins.get("used") or int(draw.choice([V, 12, 200]))

    def numbers(W=W, d=d):
        fine = lambda most: np.minimum(2.0 ** draw.uniform(-64, 8, 4), most / 4.01) // 2.0**-64 * 2.0**-64
        width = [d, 0, 0, 0] if "width" in strict else np.eye(4)[0] + [fine(W - 2) * [0, 1, 1, 1], 0, [0, W - 1, 0, 0]][draw.integers(3)]
        e = [[2.0**-64, 0, 0, 0], [W - 1, 0, 2.0**-64, 0], [1e-3, 0, 0, 0], fine(W - 1) + 2.0**-64][draw.integers(4)]
        return pieces([width, np.array(in_four(pins["epsilon"])) / 2**64 if pins.get("epsilon") else e])

    live, words, sides = np.arange(W) < d, numbers(), []
    files = {"embedding/lines": kind((V, W)) * live, "head/lines": kind((V, W)) * np.c_[np.arange(V) < used], "last/gain": kind((W,))}
    files = {key: pieces(x) for key, x in files.items()} | {"head/unused": pieces(np.arange(V) >= used), "last/numbers": words}
    rows = "rotary" in fixes and [*turns.floats(fixes, T, 64, 8, not paired).values()]
    for i in range(c["layers"]):
        pin, alone = pins["layers"][i] if pins else {}, c.get("alone", [0] * 9)[i]
        dense, heard, sources = pin.get("dense", draw.integers(2)), np.ones(H, bool), draw.integers(S, size=H)
        if "groups" in strict:
            heard = (np.arange(H) < H // K * K) & (draw.random(H) < 0.8)
            sources = np.where(heard | (i < 2), np.arange(H) % K, sources)  # The prover finds K in the first layer with heads.
        x = {f"rest/{key}": kind((n * 128, W)) for key, n in zip("qkv", (H, S, S))} | {f"rest/gain{j}": kind((W,)) for j in "12"}
        x |= {"rest/o": kind((W, H * 128)) * np.c_[live] * heard.repeat(128), "mlp/down": kind((W, alone or N)) * np.c_[live]}
        x |= {"rest/router": kind((E, W)) * (not dense or "routers" not in strict), "mlp/routed_down": kind((E * N, W)) * live}
        x |= {f"mlp/{key}": kind((alone or N, W)) for key in ("gate", "up")} | {f"mlp/routed_{key}": kind((E * W, N)) for key in ("gate", "up")}
        x |= {"sources": np.eye(S)[sources], "dense": [dense, *draw.integers(2, size=7)]}
        x = {key: pieces(y) for key, y in x.items()} | {f"numbers{j}": words if "width" in strict else numbers() for j in "12"}
        if rows:
            row = rows[draw.choice(pin.get("rows", len(rows)))]
            tables = [pieces((y if y.ndim > 1 else y[:, None, None] * np.eye(2)[0] + np.zeros((T, 64, 2))) / 2**52, 2)[..., ::-1] for y in row]
        else:
            tables = pieces(kind((2, T * 128, 2)).clip(-7, 7))
        x |= dict(zip(("turn_k", "turn_q"), tables))
        if paired:
            public = extra("functions.far.tokens").public_words(i, c)
            heat = np.append(public["heat"], draw.integers(-(2**17), 2**17, 256) // 2**10 * 2**10)[:256] / 2**16
            x |= {"heat": pieces(heat, 2), "far": pieces([public["far"]] * 8), "heard": pieces(np.eye(S)[sources] * np.c_[heard])}
            x |= {key: pieces(np.tile([public[key] / 2**16, 0], (T * 64, 1)), 2) for key in public.keys() & {"turn_k", "turn_q"}}
        if function == "hybrid":
            size = c["scan_heads"] // c["groups"] * 64
            x |= mixed(draw, c, kind, live) | {"scan_numbers": next(y for y in map(numbers, [size] * 99, [size] * 99) if exact.floats(y, 4).sum(1) @ [-1, 2**20] >= 0)}
            sides += (own := draw.integers(2, size=2) * c.get("sides", 1)).tolist()
            x |= {key: 0 * x[key] for keys, side, y in zip(VACANT, own, "MG") for key in keys[side].split() if shared(c["kinds"][i], y)}
            files["all/tenants"] = pieces(sides)
        files |= {f"layer{i}/{key}": y for key, y in x.items()}
    return files, used, [f"{i}:{x}" for i, x in enumerate(sides)]


def mixed(draw, c, kind, live):
    """The files of a layer's state space and squared experts."""
    from functions.exact.frame import pieces

    W, M, X, BC = c["width"], c["scan_heads"], 64 * c["scan_heads"], 256 * c["groups"]
    P, L, A, S, picks = *map(c.get, ("pool", "latent", "picked", "shared")), np.arange(32) < draw.integers(c["chosen"]) + 1
    shapes = {"rest/scan_x": (X, W), "rest/scan_z": (X, W), "rest/scan_bc": (BC, W), "rest/scan_step": (M, W), "rest/scan_gain": (X,)}
    shapes |= {f"rest/scan_{key}_{part}": (n * k,) for key, n in (("x", X), ("bc", BC)) for part, k in (("taps", 4), ("bias", 1))}
    shapes |= {"scan_bias": (M,), "scan_skip": (M,), "bonus": (P, 4), "rest/sorter": (P, W), "rest/latent_in": (L, W), "mlp/shared_up": (S, W)}
    shapes |= {"rest/latent_gain": (W,), "rest/shared_gain": (W,), "mlp/picked_up": (P * L, A), "mlp/picked_down": (P * A, L)}
    x = {key: kind(shape) for key, shape in shapes.items()}
    x |= {key: kind((W, n)) * np.c_[live] for key, n in (("rest/scan_out", X), ("mlp/latent_out", L), ("mlp/shared_down", S))}
    factor = lambda: draw.choice([5, 1, 1, 0, 2.0**-64, 255 * 2.0**48, 2.0**-9])
    rate = draw.integers(-255, 256, (M, 4)) * 2.0 ** np.array([-20, -12, -8, -6]) + draw.choice([-3, -3, -1, 0, -28, 6, -120, 120], (M, 1)) * np.eye(4)[3]
    x |= {"scan_rate": rate, "live": picks, "scale": picks * factor(), "lift": [factor()] * 32, "awake": draw.random(c["heads"]) < 0.8}
    return {key: pieces(y) for key, y in x.items()}


def places(c, i, request):
    """The request's rows among those of all cards and slots."""
    if "length" in c:
        number, position = extra("functions.far.tokens_model").positions(c)
        return np.flatnonzero(number == i)[np.argsort(position[number == i])]
    spans = c["positions"] // 32 if c.get("packed") else 1
    slot, card = divmod((number := request.get("number", i)) // spans, c["cards"])
    return (card * c["slots"] + slot) * c["positions"] + number % spans * 32 + np.arange(c["positions"])


def case(name, kind, seed, prove, folder):
    import exact as toy
    from functions.ends import layout, patterns, safeguard
    from reference import member
    from reference.opening import Opening
    from statement import floats, spec

    (head, layers, function, settings), draw = CASES[name], np.random.default_rng(seed)
    variant = "" if "variant" in layers else f"context = {head['context']} softmax = exact_scores"
    s, toy.rng = spec.whole(HEAD.format(**head, variant=variant) + layers), draw
    _, sizes, fixes = floats.of(s.families[0], True)
    c = toy.SMALL | sizes | dict(everywhere=True, ends=dict(lines=512, at_once=1)) | settings
    q, Batch, Once = 3 * prove, toy.Exact, toy.Once
    if function == "hybrid":
        import hybrid as both
        from functions.hybrid.rules import TOY, with_kinds

        c, Batch, Once, toy.write_weights = with_kinds(TOY | c | dict(idle=True, tenants=True)), both.Hybrid, both.Once, both.write_weights
    if function in ("paired", "far"):
        Batch, Once = extra("functions.far.tokens").Paired, extra("functions.far.once").Once
    if function == "far":
        rules = extra("functions.far.rules")
        c, Batch = c | rules.TOY, extra("functions.far.total").Total if c.get("total") else rules.Far
    if "model" in c:
        toy.write_weights(c | dict(fixes=fixes, model=c.pop("model")), folder, toy.KINDS[kind])
    else:
        files, used, vacant = made_up(draw, c, fixes, function, toy.KINDS[kind])
        for key, x in files.items():
            (folder / key).parent.mkdir(parents=True, exist_ok=True)
            x.tofile(folder / key)
        (folder / "private.json").write_text(json.dumps(dict(config=dict(padding={}, vacant=vacant), ends=dict(used=used, stops=[2]))))
    lines = draw.choice([-32896, -32895, 32639, 0, 1, 777], (c["layers"] + 1, 1, c["width"]))
    if prove:
        c["safeguard"] = dict(question=q, clear=9)
        safeguard.write(folder, lines, [0], [1], range(q), patterns.made_up(512))
    most = c.get("length", c["positions"]) - q - (function == "paired")
    count = c["cards"] * c["slots"] * c["positions"] // c.get("length", c["positions"])
    texts = [draw.integers(512, size=most - i * 11 % 20).tolist() for i in range(count)]
    asked = [dict(prompt=[c["ends"].get("start", x[0]), *x[1:9]], reply=x[9:], seed="07" * 32, temperature=256) for x in texts]
    if c.get("packed"):
        asked = layout.place([x | dict(reply=x["reply"][:n]) for x in asked for n in (40, 5)], count, c["positions"] // 32, q)
        (folder / "layout").write_bytes(layout.layout_bytes(asked, c["cards"], c["slots"], c["positions"] // 32))
    (folder / "requests").write_text("".join(json.dumps(x) + "\n" for x in asked))

    env = os.environ | dict(SEEN=str(folder / "seen"), SEEN_LONG="1" * (function == "far"), SEEN_PASS="1" * (not prove))
    engine = dict(fixes=fixes, toy=True, weight_running=2**15 - 512)  # Four cards share its places.
    if function == "far" and not prove:
        sites = type("Staying", (Batch.sites_kind,), dict(park=lambda *_: None))
        Batch = type("Pass", (Batch,), dict.fromkeys(("beside_last", "close_held"), lambda *_: None) | dict(sites_kind=sites))
    F = (batch := Batch(c, **engine if prove else dict(plan=False))).run()
    if prove:
        F.finish(folder / "program", setup=folder / "setup")
        Once(c | (dict(length=64, slots=1) if function == "paired" else {}), **engine).run().finish(folder / "once")
        subprocess.run([sys.executable, ROOT / "tests/prove.py", folder, folder / "out", ROOT / "cpu/prove", "--model", __file__], env=env, check=True)
    else:
        F.program.write(folder / "program")
        (folder / "replay").mkdir()
        given = [y for x in ("requests", "replay", *["layout"] * bool(c.get("packed"))) for y in ("--" + x, folder / x)]
        subprocess.run([ROOT / "cpu/prove", folder / "program", folder / "proof", "--test-keys", "--weights", folder, "--model", __file__, *given], env=env, check=True)
    seen = {}
    for key, x in map(json.loads, open(folder / "seen")):
        seen.setdefault(key, []).append(x)
    first = {x: iter(seen.get(y, ())) for x, y in {"M": "scan_in", "*": "exact_qkv"}.items()}
    taps = [[next(first[x]) for x in own if x in first][0] for own in c.get("kinds", "*" * len(seen["exact_qkv"]))]
    taps, logits = [*map(np.array, [*taps, seen["ends_exact_margins"][0][0]])], {}
    for _, rows, x in seen["ends_exact_margins"]:
        logits |= zip(rows, x)

    m = member.member(s, Opening(folder))
    d, used = m["d_model"], m["used_tokens"]
    for i, request in enumerate(asked):
        run = member.run(m, tokens := request["prompt"] + request["reply"] + [*range(q)])
        rows, level = places(batch.config, i, request)[: len(tokens)], 0
        for j, (tap, theirs) in enumerate(zip(run.taps, taps, strict=True)):
            assert (tap.rows == theirs[rows, :d]).all() and not theirs[rows, d:].any(), f"request {i} differs at tap {j}"
            level = level + (tap @ lines[j, 0, :d])
            assert not prove or (level << 2 == np.array(seen["ends_exact_level"][j], object)[rows]).all(), f"request {i} differs in level {j}"
        ours, theirs = run.logits(range(len(tokens))), np.array([logits[x] for x in rows], object)
        assert (ours[:, :used] == theirs[:, :used]).all(), f"request {i} differs in logits"
        assert (ours[:, used:] < ours[:, :used].min() - 2**31).all()
    print(name, kind, seed, "proved" * prove, f"d {d}, used {used}, distinct logits {len({*ours.ravel().tolist()})}", flush=True)


def mixed_curves(unit):
    from fractions import Fraction

    from functions.hybrid import format, scan_model
    from reference.bf16 import given
    from reference.bf16_mixed import TABLES, gated, relu2, score

    assert TABLES["score"] == [[start, *more] for start, _, *more in format.experts_format.SIGMOID.keys]
    assert TABLES["cells"][1:] == [*map(list, scan_model.STARTS[1:])]
    for name, x in format.scan_format.CONFIG["scan"].items():
        assert type(x) is not dict or TABLES[name] == json.loads(json.dumps(x | {"steps": [y[:2] for y in x["steps"]]}))
    ends = [sign * m * Fraction(2) ** e for e in range(-50, 140) for m in (256, 257, 259, 511, 1023, 2047, 4095) for sign in (1, -1)]
    S = np.array([[x - step for x in ends] for step in (0, Fraction(1, 2**547))], object)
    square, sigmoid, store = format.experts_format.SQUARE, format.experts_format.SIGMOID, format.SITES["scan_gated"].cell
    for f, cell, value in (
        (relu2, square, lambda key, x: x["size"] ** 2 * square.F1[key] * square.F2[key]),
        (gated, store, lambda key, x: x["size"] * store.E1[key] * store.E2[key]),
    ):
        assert all(a == value((code := cell.code(int(x / unit)))[0], cell.numbers(*code)) * unit for a, x in zip(given(S, S.shape).step(f).flat, S.flat))
    c = np.arange(-88 * 8192 - 1, 18 * 8192 + 1, 7)
    codes = (sigmoid.code(int(x) << POINT - 13) for x in c)
    assert all(a * 2 ** (POINT - 175) == (x := sigmoid.numbers(key, n))["size"] * x["rate"] * sigmoid.E1[key] * sigmoid.E2[key] for a, (key, n) in zip(score(c), codes))


def curves():
    """At every end of a cell, and just under it."""
    from fractions import Fraction

    from reference.bf16 import TABLES, bf16, given, sigmoid, silu

    gate, exp, unit = gadgets.GATE, gadgets.EXP, Fraction(1, 2**POINT)
    assert TABLES["exp2"] == [exp.numbers(0, 2 * c)["size"] for c in range(256)]
    ends = [Fraction(c, 256) for c in range(-25400, 4200)] + [Fraction(c, 2**16) for c in range(-33100, 33100, 7)]
    floats = [m * Fraction(2) ** e for e in range(-150, 270) for m in (1, Fraction(257, 256), Fraction(511, 256), Fraction(255, 128))]
    ends += [x * sign + shift for x in floats for sign in (1, -1) for shift in (0, Fraction(1, 256))]
    S = np.array([[x - step for x in ends] for step in (0, Fraction(1, 2**547))], object)
    value = lambda key, n: (x := gate.numbers(key, n))["size"] * x["rate"] * gate.E1[key] * gate.E2[key] * unit
    assert all(a == value(*gate.code(int(x / unit))) for a, x in zip(silu(given(S, S.shape)).flat, S.flat))
    assert all(a * 2**133 == exact.nearest(int(x / unit)) for a, x in zip(given(S, S.shape).step(bf16).flat, S.flat))
    for (least, share), (_, before) in zip(sigmoid_steps()[1:], sigmoid_steps()):
        t = given(np.array([[Fraction(least, 2**133), Fraction(least, 2**133) - Fraction(1, 2**547)]], object), (1, 2)).step(bf16)[0]
        assert [sigmoid(x) * 2**133 for x in t] == [share, before]
    mixed_curves(unit)
    print("curves")


if __name__ == "__main__":
    prove, asked = "prove" in sys.argv, [x for x in sys.argv[1:] if x != "prove"]
    if not asked:  # Cases run side by side. The first long program refuses wild rows.
        curves()
        kinds = lambda i, name: [FAST[(4 * i + j) % (3 if name in ("long", "longer") else 9)] for j in (0, 1, 5)]
        cases = [f"{name}:{kind}" for i, name in enumerate(CASES) for kind in ([PROVED[name]] if prove else kinds(i, name))]
        env = os.environ | dict(OMP_NUM_THREADS="3", OPENBLAS_NUM_THREADS="1")
        with ThreadPoolExecutor(max(len(os.sched_getaffinity(0)) // 3, 1)) as pool:
            run = lambda x: subprocess.run([sys.executable, __file__, x, *["prove"] * prove], env=env).returncode
            large = [x for x in cases if prove and x.split(":")[0] in LARGE]  # up to 33 GB each
            ends = [*map(run, large), *pool.map(run, [x for x in cases[::-1] if x not in large])]
        any(ends) and sys.exit("failed")
    for name, kind, seed in ((x + ":0").split(":")[:3] for x in asked):
        with TemporaryDirectory() as folder:
            case(name, kind, int(seed), prove, Path(folder))
    asked or print("ok")
