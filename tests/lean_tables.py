# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tables, curves and codes of spec/semantics/*.json and the reference equal Lean's definitions, on all entries or at all ends of cells.

    python3 tests/lean_tables.py KLE [PART ...]
"""

import subprocess
import sys
from fractions import Fraction
from itertools import islice, pairwise, repeat
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT)]


def same(name, given, due):
    """Rows of arguments, and rows of values."""
    given, due = ([[*np.atleast_1d(np.array(y, object))] for y in x] for x in (given, due))
    asked = "".join(" ".join([name, *map(str, x)]) + "\n" for x in given)
    with NamedTemporaryFile("w") as file:
        print(asked, end="", file=file, flush=True)
        found = subprocess.check_output([sys.argv[1], "apply", file.name], text=True).splitlines()
    wrong = [(x, y, z) for x, y, z in zip(given, found, due, strict=True) if [*map(Fraction, y.split())] != z]
    assert given and not wrong, f"{name}: {len(wrong)} differ, first {wrong[0]}"
    print(name, len(given))


def noise():
    from functions.ends.gumbel import table
    from reference.constraints import noise

    ends = np.array([x for e in range(31) for i in range(2**10, 2**11) for x in {i << e >> 11, (i + 1 << e >> 11) - 1} if 0 <= x < 2**30])
    cell = lambda k: 2**10 * (e := np.searchsorted(2 ** np.arange(32), k, "right")) + (k << 11 >> e) % 2**10
    for high, a in enumerate((ends, 2**31 - 1 - ends)):
        [same("noise", W.tolist(), np.array(table())[2**15 * high + cell(ends)].tolist()) for W in (a, 2**32 - 1 - a)]
    seed = bytes(range(200, 232))
    same("noise_at", [(int.from_bytes(seed, "little"), 77, 70000, u) for u in range(999)], noise(seed, 70000, 999, 77).tolist())


def transformer():
    from reference import int_transformer as own

    draw, flat = np.random.default_rng(0), lambda *x: [int(z) for y in x for z in (len(y), *y)]
    near = lambda ends: np.unique(np.r_[ends - 1, ends, ends + 1])
    for name in "exp16", "exp18":
        for shift in 6, 14, 17:
            a = np.r_[near(np.arange(2051) << shift - 6)[1:], 2**40]
            same(name, [(shift, x) for x in a.tolist()], own.exp({"is": name, "shift": shift})(a).astype(int).tolist())
    for name, n in ("sigmoid10", 11), ("sigmoid11", 12):
        for shift in n, 29, 33:
            a = np.r_[near(np.arange(-2 << n, 2 << n) << shift - n), -(2**45), 2**45]
            same(name, [(shift, x) for x in a.tolist()], own.gate({"is": name, "shift": shift}, a)[0].tolist())
    for i, (name, code) in enumerate(own.C["codes"].items()):
        r, _, b = (coefs := np.array(code["coefs"])).shape
        n = np.stack(np.meshgrid(*[np.arange(2**b)] * r), -1).reshape(-1, r)
        same("byte_code", np.c_[0 * n[:, 0] + i, n].tolist(), own.coded(n - 2 ** (b - 1), name).tolist())
        same("gauge", [i], [[code["strays"], *np.vstack([coefs[:, :, -1], 64 * np.array(code["across"])]).ravel().tolist()]])
    for bits, top in (13, 3), (12, 5), (14, 4), (15, 6), (13, 2):
        y = near(np.arange(-2 << top, 3 << top) << bits - top)
        for i, flag in enumerate(("none", "signed", "symmetric")):
            value, counts = own.clamped(y[:, None], dict(bits=bits, saturating_bits=top, flag=flag))
            same("clamped", [(bits, top, i, x) for x in y.tolist()], np.c_[value, counts].tolist())
    same("round", [(k, x) for k in (1, 7, 46) for x in range(-300, 300)], [own.rnd(x, k) for k in (1, 7, 46) for x in range(-300, 300)])
    same("log_position", [(8, t) for t in range(263)], own.log_position(dict(scale="1e-1", floor=8, offset=1), 263).tolist())
    table, rows = own.circle("5e5", 2048, 8192), [0, 1, 2, 4095, 8191]
    same("nearest", [(5, 5, 2048, 8192, t) for t in rows], table[:, rows].transpose(1, 2, 0).reshape(5, -1).tolist())
    turn, amplitude = own.circle("5e5", 2**46, 2)[:, 1].T.tolist() + [[0, 0]], [*draw.integers(2**40, 2**44, 65).tolist()]
    table, rows = own.recurrence(turn, amplitude, 8192), [0, 1, 31, 32, 33, 1023, 8191]
    same("recurrence", [(*turn[p], amplitude[p], t) for p in range(65) for t in rows], [table[:, t, p].tolist() for p in range(65) for t in rows])
    for steps in [[3, 15], [1, 16], [1, 16], [1, 17], *[[1, 18]] * 4, *[[1, 19]] * 2], [[3, 15], *[[1, 16]] * 3, *[[1, 17]] * 2, *[[1, 18]] * 4, *[[1, 19]] * 2]:
        starts, packed, n = own.cells(steps, np.zeros(1, int))[3], [64 * a + b for a, b in steps], sum(a for a, _ in steps)
        x = np.r_[near(np.r_[starts, -starts]), draw.integers(-(2**26), 2**26, 999), 2**27 - 256, 256 - 2**27]
        x = np.repeat(x[:, None], 128, 1)
        for cut in 9, 13:
            curve = [cut, draw.integers(-99, 99, cut - 5).tolist(), *draw.integers(-99, 199, (3, n + 1)).tolist()]
            same("piecewise", [(y, cut, *flat(packed, *curve[1:])) for y in x[:, 0].tolist()], own.piecewise(dict(steps=steps, curves=[curve]), x)[:, 0].tolist())
        coefs = draw.integers(-(2**20), 2**20, (1, 3, n + 29))
        same("piecewise_bits", [(y, *flat(packed, *coefs[0])) for y in x[:, 0].tolist()], own.piecewise_bits(dict(steps=steps, coefs=coefs), x)[:, 0].tolist())


def general():
    """LIFT shows in passes alone, and limits, max_sum, exp_most, FINER and ROOT_* in ranges."""
    from reference import int_general as g, int_transformer as t

    draw, near, m = np.random.default_rng(0), lambda x: np.add.outer(x, [-1, 0, 1]).ravel(), dict(bias_block=0, block=512)
    any_size = lambda bits, *shape: draw.integers(-(2**bits), 2**bits, shape) >> draw.integers(bits, size=shape)
    big, far = lambda bits: int(draw.integers(2**30)) << bits >> 30 + int(draw.integers(bits)), [-(2**50), 2**50]
    same("general_exp", x := near([*range(-(2**22), 2**23, 2**11), *far]) + 1, g.exp(x - 1))
    assert g.C["exp_top"] == g.exp(np.array([-1]))[0]
    same("general_sigmoid", x := near([*range(-3 * 2**31, 3 * 2**31, 2**20), *far]), g.sigmoid(x))
    given = [(big(90), big(60), big(90)) for _ in range(999)]
    same("general_factor", given, [g.factor({"is": "", "eps": a, "target": b}, lambda: np.array([c], object))[0] for a, b, c in given])
    n = np.add.outer(np.arange(0, 2400, 480), np.arange(512)) % 2048
    [same(f"general_{x}_bytes", n, g.features(n - 1024, m, dict(bytes=i))) for i, x in ((2, "two"), (3, "three"))]
    g.linear, code = lambda X, W: X * W, draw.integers(2**14, size=(40, 512))
    X, head = g.biased(2 * code - 2**14 - 4 >> 3, m, 2 * g.C["ONES"]), dict(scale=127, shift=11, W=dict(lines=-16001))
    same("general_head", np.c_[[[127, -16001]] * 40, code], g.head(head, X, np.arange(512) % 2)(slice(None)))
    ends = np.cumsum([0, *(2**step for bits, step in g.C["stages"] for _ in range(2**bits - 1)), 2**26])
    x = np.resize(np.r_[near(ends), -near(ends), any_size(27, 200)], (3, 128))
    for c in any_size(12, 9, 1, 3, 43):
        act, up = t.piecewise_bits(dict(steps=g.C["stages"], coefs=c), x).ravel(), any_size(22, x.size)
        same("general_act", [[*c.ravel(), y] for y in x.ravel()], act)
        same("general_neuron", [[*c.ravel(), 1, *y] for y in zip(x.ravel(), up)], t.rnd(act * up, g.SHIFT["h"]))
    for z, a in ((0, 0), 2**44), ((2**46, 0), 2**40), ((3 * 2**46 // 5, -4 * 2**46 // 5), 2**44 - 9):
        same("general_angle", [(*z, a, i) for i in range(0, 999, 7)], t.recurrence([z], [a], 999)[:, :999:7, 0].T)
    given = np.c_[draw.integers([256, 2**16], size=(99, 2)), any_size(13, 99, 2), any_size(22, 99, 128)]
    same("general_rotated", given, [g.turned(y[4:], {"is": "Scale", "by": y[0]}, *y[1:4]) for y in given])
    v = np.resize(np.r_[near(np.arange(-70, 70) * 2**17 - 128), any_size(24, 999)], (11, 128))
    same("general_values", v, g.C["exp_top"] * (g.clamp(t.rnd(v, g.SHIFT["v"]) + 2**14, 15, g.C["v_top"]) - 2**14))
    for place, bits in dict(first=23, inner=24, outer=50).items():
        given, due = [], []
        for V in any_size(bits, 300, 9):
            p, code = dict(eps=big(2 * bits) + 2**32, min_rms=big(34), residual_gain=big(44)), draw.integers(2**14, size=8)
            _, x, carry, over = g.rms_norm((V[0] * (2 * code - 2**14 - 7) if place == "inner" else V)[None], p, place)
            given, due = [*given, [*p.values(), *(np.r_[V[0], code] if place == "inner" else V)]], [*due, [carry[0, 0], int(over[0]), *x[0]]]
        same("general_" + place, given, due)
    given, due = [], []
    for E in draw.choice([8, 9, 24], 400):
        rule = abs(any_size(20, 7, 8)) >> np.c_[[0, 9, 20, 0, 0, 0, 0]] | np.c_[[0, 0, draw.integers(2), 1, 0, 0, 0]]
        logit, on = draw.choice(any_size(33, E), E) + any_size(34), int(draw.integers(2))
        p = dict(logit_offset=big(33), sigmoid_rank_weight=on * big(2), selection_bias=on * draw.integers(99, size=E))
        _, *found = g.router(p | dict(logit_bias=2 * g.C["LIFT"], routing_coefs=rule, max_top_k=8), logit[None])
        given, due = [*given, np.r_[rule.ravel(), *p.values(), logit]], [*due, np.vstack(found).T.ravel()]
    same("general_shares", given, due)


def scores():
    """At both sides of each level."""
    from reference.constraints import best_score, bounds
    from statement import spec, specified

    [rule] = spec.of_kind(specified.given(ROOT / "examples/fastest.constraints", whole=False)[0].blocks, "Scored").values()
    clip, given = spec.get(rule, "clip"), []
    for m in 1, 2, 3, 50, 1023, 1024, 2100:
        G, K = bounds(rule, m)
        given += [[*(x // m + (i < x % m) for i in range(m))] for y in G for x in (y, y + 1)]
        given += [[clip + 1] * x + [0] * (m - x) for y in K for x in (y, y + 1) if x <= m] + [[0] * (m - 1) + [x] for x in (511, 512, clip, clip + 1)]
    same("score", given, [best_score(rule, x) for x in given])


def regex():
    from reference.constraints import occurs

    draw = np.random.default_rng(0)
    for x in r"^[a-c]|\A1|7\b|3\m$ (?:a|[e-f]{2}).{0,3}7 ^\d\B.*[a-f]$ a[b-d]a|^e [^a1]{3,}$ \ba+\s?\w (a|b7)*1\m [\x00-\x31]\W".split():
        texts = [draw.choice([*b"abce137 _\n", 200, 256], draw.integers(9)).tolist() for _ in range(2000)]
        same("regex", [[len(x), *x.encode(), *y] for y in texts], due := [int(occurs(x, y)) for y in texts])
        assert {*due} == {0, 1}, x


def drawn(family, draw):
    """A member's text, with sizes and choices drawn."""
    from statement import budgets, members, spec

    size = lambda least, most, step: step * int(draw.integers(-(-least // step), most // step + 1))
    known = {name: size(*x) for name, x in family.bounds.items()}
    for many, few in ("heads", "kv_heads"), ("heads", "groups"):  # Heads come in whole groups.
        for x in (dict(x[2]) for x in spec.parts(family.fields) if spec.kind(x) == "node" and few in dict(x[2])):
            if spec.kind(x[many]) == "var" and x[many] != x[few]:
                n = (known[x[few][1]] if spec.kind(x[few]) == "var" else x[few]) * draw.choice([1, 2, 3, 4, 8, 12, 16])
                known[x[many][1]] = min(int(n), family.bounds[x[many][1]][1])

    def value(x):
        match x:
            case "or", inner:
                return value(inner[draw.integers(len(inner))])
            case "upto", *bounds:
                return size(*bounds)
            case "var", name:
                return known[name] if name in known else known.setdefault(name, value(family.once[name]))
            case "times", name, layer:
                tries = (x for x in map(value, repeat(layer)) if budgets.parted(budgets.sizes(x[1])["dense"] & -128))
                return "list", tuple(islice(tries, known[name]))
            case "list", items:
                return "list", tuple(map(value, items))
            case "node", name, fields:
                return "node", name, tuple((key, value(y)) for key, y in fields)
        return x

    own = value(family.fields)
    return spec.Model({}, own) if all(x for x, _ in members.rules(own)) else drawn(family, draw)


def costs():
    """Members are drawn, and each limit of the listed classes in turn is set to the least that holds, and to one less."""
    from bisect import bisect

    from statement import budgets, spec, specified

    limits, draw, count, LARGE = "max tail checkpoints row_scalars merge pair last".split(), np.random.default_rng(0), 0, 10**6
    for path in sorted(ROOT.glob("examples/hidden*.model")):
        s = specified.load(path)
        for family, line in ((x, y) for x in s.families for y in x.requires + s.requires for _ in range(6)):
            member, cases = drawn(family, draw), []
            places = [(key, i) for key, x in line[2] if key in limits and x != "none" for i in (range(len(x[1])) if spec.kind(x) == "list" else [None])]
            number = lambda at, n, key, x: ("list", tuple(n if at == (key, i) else LARGE for i in range(len(x[1])))) if spec.kind(x) == "list" else n if at == (key, None) else LARGE
            moved = lambda at, n: (*line[:2], tuple((key, number(at, n, key, x) if key in dict(places) else x) for key, x in line[2]))
            holds = lambda line: not budgets.misfit(member.fields, spec.depth(s), (line,))
            for at in places:
                least = bisect(range(LARGE), False, key=lambda n: holds(moved(at, n)))
                cases += [moved(at, n) for n in (least - 1, least) if n > 0]
            with TemporaryDirectory() as folder:
                texts = [spec.Spec([member], False)] + [s._replace(families=[x._replace(requires=()) for x in s.families], requires=(x,)) for x in (line, *cases)]
                [Path(folder, str(i)).write_text(spec.canonical(x)) for i, x in enumerate(texts)]
                found = subprocess.check_output([sys.argv[1], "keeps", *(f"{folder}/{i}" for i in range(len(texts)))], text=True).split()
            wrong = [x for x, y in zip((line, *cases), found, strict=True) if y != str(holds(x)).lower()]
            assert not wrong, (wrong, [budgets.sizes(x[1]) for x in spec.get(member.fields, "layers")[1]])
            count += len(found)
    print("costs", count)


def hybrid():
    from reference import int_hybrid as h

    C, draw = h.C, np.random.default_rng(0)
    around = lambda x, *far: np.unique(np.r_[np.add.outer(x, [-1, 0, 1]).ravel(), *far])
    held = lambda name, given, *due: same("hybrid." + name, given.tolist(), np.stack(due, 1).tolist())
    for name, most in ("sigmoid", 2**42), ("log_step", 2**28):
        x = around(own := C["curves"][name]["starts"], np.add.outer(own, 2 ** np.arange(30)).ravel(), draw.integers(-most, most, 9999) >> draw.integers(20, size=9999))
        held(name, x, h.curve(x, C["CURVE_GRID"], **C[name.upper()], **C["curves"][name]))
    for name, key in h.SILUS.items():
        x = around(np.r_[np.arange((own := C["curves"][name]["starts"][-1]) + 9), own + 2 ** C[key]["held"]] << C[key]["cut"], np.arange(999) << C[key]["cut"] - 8, 2**38)
        held(name, x := np.r_[x, -x], h.silu(x, name))
    for name in "DECAY", "WEIGHT", "GAIN":  # The walk keeps weights under 2^18.
        own = C[name]
        x = around(np.arange(own["low"] - 11 << own["bits"], own["high"] + 2 * (name != "WEIGHT") << own["bits"]) << 22 - own["bits"])
        held(name, x, h.doubling(x, **own), *[h.doubling(x, **own | y) for y in [C["lower"].get(name)] if y])
    held("exp", x := around(np.arange(1, 2300) << 10, 0, 1, 2, 2**32), h.exp(x))
    for own in map(C.get, ("QUERY", "KEY", "VALUE", "GATHERED")):
        x = around(np.add.outer(np.arange(-9, 9) << own["cut"] + own["bits"] - 1, np.arange(-3, 4) << own["cut"] - 1).ravel())
        held("clamp", np.c_[0 * x + own["cut"], 0 * x + own["bits"] + 1, x], h.clamp(x, **own))
    for own in C["ROUTED"], C["SHARED"]:
        x = around(np.arange(-99, 300 << own["fine"] + 1) << own["top"] - 9 - own["fine"])
        held("relu2", np.c_[0 * x + own["top"] - 8, 0 * x + own["fine"], x], h.relu2(x, **own))
    limits, *more = C["curves"]["shorter"]
    held("shorter", x := around(limits[:-1], 0, limits[-1] - 1), *(np.take(y, np.searchsorted(limits, x, "right")) for y in more))
    for name, code in C["codes"].items():
        less = (name == "stream") * (C["STREAM"]["bits"] - C["INPUT"])
        held(name, x := np.arange(2 ** (len(code["coefs"][0]) + less)), *h.features(x[:, None] >> less, **code).T)
    x, G = around(np.arange(1, 24) << C["FALL_STEP"], 0), [*C["segment_weights"], 0]
    late = np.take(G, e := np.maximum(x - 1, 0) >> C["FALL_STEP"], mode="clip") * h.exp(x - (e << C["FALL_STEP"]))
    held("blockwise", np.c_[-x, 0 * x], late, 0 * x + late[0]), held("blockwise", np.c_[0 * x, -x], 0 * x + late[0], late)
    for kind, name in enumerate(("AFTER_NARROW", "AFTER_WIDE", "AFTER_NARROW", "AFTER_EXPERTS")):
        x, eps = draw.integers(-(2**46), 2**46, (999, 32)) >> draw.integers(0, 9, (999, 32)) ** 2 // 8 + draw.integers(40, size=(999, 1)), 2**22 >> draw.integers(24, size=999)
        code, step = h.cut(x, h.big(8 * eps) << C[name]["point"], C["STREAM"], **C[name])
        held("norm", np.c_[0 * eps + kind, eps, 0 * eps + 1, x], step[:, 0], step[:, 0] >> C[name]["cap"], *(code - C["STREAM"]["middle"]).T)
    for finer, n in (0, 8192), (4, 16384):
        rate, floor, of = draw.integers(-8421504, 8355712, 24) >> draw.integers(4, size=24), np.arange(24) % 10, np.take(more[1], draw.integers(0, [1, 4, 48], (2, n, 8, 3)).reshape(2, n, -1))
        sums = draw.integers(-(2**22), 2**22, 24) + (draw.integers(-(2**26), 2**26, (n, 24)) >> draw.integers(27, size=24))
        log = h.curve(sums, C["CURVE_GRID"], **C["LOG_STEP"], **C["curves"]["log_step"])
        falls = h.doubling(log + (rate << C["RATE"]), **C["DECAY"] | (C["lower"]["DECAY"] if finer else {}))
        given = np.stack([log + of[0] + (C["SURFACE"] << 22), falls, of[1] + (C["GAIN_OCTAVES"] - C["SURFACE"] << 22)])
        held("walk", np.c_[0 * floor + finer // 4, floor, given.T.reshape(24, -1)], *h.walk(sums, rate, floor, *of, finer).T.reshape(24, -1).T)


def cells(low, high, *near):
    """Around the ends of cells in floats of both signs, on one row."""
    ends = [sign * m * Fraction(2) ** (e - 12) for e in range(low, high) for m in (4096, 4104, 4112, 4120, 4144, 6144, 8176, 8184, 8190) for sign in (1, -1)] + [*near]
    return np.array([[x + step for x in ends for step in (0, -Fraction(1, 2**547), Fraction(1, 2**547))]], object)


def on(name, f, S):
    from reference.bf16 import given

    same("bf16_" + name, S[0], [*map(Fraction, f(given(S, S.shape))[0].tolist())])


def bf16():
    from reference import bf16 as own

    S, codes = cells(-150, 270, *(Fraction(c, 256) for c in range(-25400, 4200)), *(Fraction(c, 2**16) for c in range(-33100, 33100))), np.arange(2**16, dtype=np.uint16)
    on("silu", own.silu, S), on("round", lambda x: x.step(own.bf16), S)
    finite = own.floats(codes := codes[codes % 2**15 < 255 * 128])
    same("bf16_word", codes.tolist(), [*map(Fraction, finite)])
    middles = np.array([[(Fraction(a) + Fraction(b)) / 2 - step for a, b in pairwise(np.sort(finite)) for step in (0, Fraction(1, 2**547))]], object)
    on("round", lambda x: x.step(own.bf16), middles), on("sigmoid", lambda x: np.vectorize(own.sigmoid)(x.step(own.bf16)), middles)
    y = np.array([[Fraction(c, 256) + step for c in range(146 * 256) for step in (0, Fraction(1, 256) - Fraction(1, 2**547))]], object)
    on("exp2", lambda x: own.EXP2[x.step(lambda x: np.floor(256 * x.clip(0, 144))).astype(int)], y)
    squares = [(Fraction(m * m) * Fraction(4) ** e + step, n) for m in range(2**13, 2**14 + 1, 89) for e in range(-147, 30, 7) for step in (0, -Fraction(1, 2**400)) for n in (1, 77)]  # Norms give no root under 2^-135.
    x = np.array([[a for a, _ in squares]], object)
    same("bf16_root", [(a * n, n) for a, n in squares], [*map(Fraction, own.given(x, x.shape).step(own.root)[0])])
    tables = lambda pos, late, n, pairs: [[Fraction(z) for y in own.turns(pos, late, n) for z in y[:, :pairs].ravel()]]
    same("bf16_rope", [(8192, 0, 5, 5)], tables(dict(theta="5e5", scaling="none", period="none"), "none", 8192, 64))
    same("bf16_rope", [(300, 64, 777, 0)], tables(dict(theta="777e0", scaling="none", period=64), "none", 300, 64))
    scaling = dict(factor="8e0", low_freq_factor="1e0", high_freq_factor="4e0", original_context=8192)
    same("bf16_rope", [(2048, 0, 5, 5, 8, 0, 1, 0, 4, 0, 8192)], tables(dict(theta="5e5", scaling=scaling, period="none"), "none", 2048, 64))
    same("bf16_late", [9], tables("none", "none", 9, 1))
    for n, floor, offset, apart in (131072, 8192, 1, 1), (8192, 8192, 1, 0), (999, 20, 2, 0), (999, 20, 0, 1):
        late = dict(scale="1e-1", floor=floor, offset=offset, rounding=["joint", "apart"][apart])
        same("bf16_late", [(n, 1, -1, floor, offset, apart)], tables("none", late, n, 1))


def bf16_long():
    from reference.bf16_long import WEIGHTS, scores

    same("bf16_exp2_bin", range(170 * 256), [Fraction(WEIGHTS[min(y, 168 * 256)]) for y in range(170 * 256)])
    q, k = (np.c_[[sign * m * 2.0**e for m in range(128, 256, 9) for e in range(*x) for sign in (1, -1)]] for x in ((-30, 5, 3), (-9, 9, 4)))
    for a, b in (q, k), (q * 2.0**90, k):
        same("bf16_near", [Fraction(x) * Fraction(y) * 4096 for x in a[:, 0] for y in b[:, 0]], scores(a, b).ravel().tolist())


def bf16_mixed():
    from reference import bf16_mixed as own

    S = cells(-50, 140, *(Fraction(c, 16) for c in range(-700, 700)))
    on("relu2", lambda x: x.step(own.relu2), S), on("gate", lambda x: x.step(own.gated), S), on("step", own.log_step, S)
    on("step", own.log_step, np.array([[Fraction(c, 2**9) for c in range(-41 * 2**9, 40 * 2**9)]], object))
    c = np.arange(-88 * 8192 - 1, 18 * 8192 + 1)
    same("bf16_score", [Fraction(int(x), 8192) for x in c], [Fraction(x, 2**175) for x in own.score(c)])
    same("bf16_score", [-89, -(2**200), 19, 2**200], [0, 0, 1, 1])
    z = np.arange(2**20)
    same("bf16_powers", z.tolist(), np.stack([own.power(x, z)[1] for x in ("decay", "query", "up", "down")], 1).tolist())
    z = np.array([(o << 20) + x for o in range(-170, 170) for x in (0, 1, 77777, 2**19, 2**20 - 1)])
    same("bf16_decay", z.tolist(), own.decayed(z).tolist())
    draw = np.random.default_rng(0)
    x = draw.integers(-(2**20), 2**20, (999, 128)) * 2.0 ** draw.integers(-160, 100, (999, 1)) * 2.0 ** draw.integers(-9, 1, (999, 128))
    x[::3, 0], x[1::9], x[2::9, 5] = -(2.0 ** np.ceil(np.log2(abs(x[::3]).max(1)))), 0, 2.0 ** np.ceil(np.log2(abs(x[2::9]).max(1)))
    same("bf16_block", [[*map(Fraction, y)] for y in x], [[Fraction(b) * Fraction(u) for b in a] for a, u in zip(*own.whole(x))])


PARTS = [hybrid, general, transformer, noise, scores, regex, costs, bf16]
PARTS += [x for x in (bf16_long, bf16_mixed) if Path(sys.path[0], "reference", x.__name__ + ".py").exists()]
if __name__ == "__main__":
    [x() for x in PARTS if x.__name__ in sys.argv[2:] or not sys.argv[2:]]
    print("ok")
