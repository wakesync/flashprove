# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""numerics = bf16, for one request (spec/semantics/bf16.md). Each construct is a dict of its fields (member.py), with its weights under W."""

import json
import os
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache, lru_cache, partial, reduce
from importlib import import_module
from itertools import product
from multiprocessing import get_context, parent_process
from operator import add
from pathlib import Path
from threading import current_thread, main_thread

import numpy as np

from reference.member import Fill
from reference.run import Run
from statement.spec import get, kind, mixes, options, places, span

TABLES = json.loads(Path(__file__).resolve().parent.parent.joinpath("spec/semantics/bf16.json").read_text())
HEAD, LARGEST, SLACK, CORES = 128, 255 * 2.0**120, 2.0**-51, len(os.sched_getaffinity(0))
PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899")


# Exact sums. All numbers and products of two are exact in float64; only sums and quotients aren't.


def total(x):
    """The sum of up to 2^17 floats of 46 bits."""
    (m, e), bins = np.frexp(x), np.zeros(2200, np.int64)
    np.add.at(bins, e + 1100, np.ldexp(m, 46).astype(np.int64))
    return Fraction(sum(int(bins[i]) << int(i) for i in np.flatnonzero(bins)), 2**1146)


def under(x):
    """The largest float that isn't above the fraction."""
    y = float(x)
    return y if y <= x else np.nextafter(y, -np.inf)


class Sums:
    """A matrix of exact numbers. Each lies within err of mid, and at(i, j) computes it."""

    def __init__(self, mid, err, at, rounded=True):
        self.mid, self.err, self.at = mid, err + SLACK * abs(mid) if rounded else err, at

    def __add__(self, other):
        return Sums(self.mid + other.mid, self.err + other.err, lambda *i: self.at(*i) + other.at(*i))

    def __mul__(self, x):
        x = np.broadcast_to(x, self.mid.shape)
        return Sums(self.mid * x, self.err * abs(x) * (1 + SLACK), lambda *i: self.at(*i) * Fraction(x[i]))

    def rows(self, rows):
        return Sums(self.mid[rows], self.err[rows], lambda i, j: self.at(rows[i], j), False)

    def into(self, x):
        """x over each number, which is positive."""
        low = self.mid - self.err
        err = np.divide(x * 2.0 * self.err, low * low, np.full(low.shape, np.inf), where=low > 0)
        return Sums(float(x) / self.mid, err, lambda *i: x / self.at(*i))

    def settle(self, f, exact):
        with np.errstate(invalid="ignore"):
            low, high = f(self.mid - self.err), f(self.mid + self.err)
        for i in zip(*np.nonzero(low != high)):
            low[i] = exact(self.at(*i))
        return low

    def step(self, f):
        """f never falls, is constant from each of its steps up to the next, and these lie at floats."""
        return self.settle(f, lambda x: f(np.float64(under(x))))

    def floor(self):
        if (abs(self.mid) + self.err < 2**52).all():
            return self.settle(np.floor, lambda x: x // 1).astype(np.int64)
        return np.frompyfunc(lambda *i: self.at(*i) // 1, 2, 1)(*np.indices(self.mid.shape))

    def first_largest(self):
        near = map(np.flatnonzero, self.mid + self.err >= (self.mid - self.err).max(1, keepdims=True))
        return np.array([max(x, key=lambda j: (self.at(i, j), -j)) if x[1:].size else x[0] for i, x in enumerate(near)])


def given(x, shape):
    """Floats, integers or a fraction."""
    x = np.broadcast_to(x, shape)
    if x.dtype == float:
        return Sums(x, np.broadcast_to(0.0, shape), lambda *i: Fraction(x[i]), False)
    return Sums(x.astype(float), 0, lambda *i: Fraction(x[i] if x.dtype == object else int(x[i])))


def dot(a, b):
    """Each row of a with each row of b, which has bf16 numbers or their codes."""

    def tile(place):
        want(np.isfinite(wide := np.linalg.norm(w := floats(b[place[1]]), axis=1)).all(), "a weight isn't finite")
        mid[place], err[place] = a[place[0]] @ w.T, np.outer(long[place[0]], wide)

    long = spread(lambda x: np.linalg.norm(a[x.start : x.stop] * 2.0**200, axis=1) / 2.0**200, blocks(len(a), 256))
    long, (mid, err) = SLACK * (a.shape[1] + 1) * np.hstack(long), np.empty((2, len(a), len(b)))
    spread(tile, [*product(*([slice(x.start, x.stop) for x in blocks(len(y), n)] for y, n in ((a, 1024), (b, 256))))])
    return Sums(mid, err, lambda i, j: total(a[i] * floats(b[j])), False)


def floats(x):
    return (x.astype(np.uint32) << 16).view(np.float32).astype(float) if x.dtype == np.uint16 else x


def added(x):
    """The sum of each row of numbers from 0 to 2."""
    low = (x - (high := np.floor(x * 2**30) / 2**30)).sum(1, keepdims=True)
    return Sums(high.sum(1, keepdims=True) + low, SLACK * x.shape[1] * low, lambda i, _: total(x[i]))


def spread(f, items):
    if len(items) < 2 or current_thread() != main_thread() or parent_process():
        return [*map(f, items)]
    with ThreadPoolExecutor(CORES) as pool:
        return [*pool.map(f, items)]


@cache
def workers():
    return ProcessPoolExecutor(CORES, get_context("fork"))


def blocks(n, step, first=0):
    return [range(i, min(i + step, n)) for i in range(first, n, step)]


# Roundings and curves


def cut(x, e):
    """Down to a multiple of 2^e."""
    return np.ldexp(np.floor(np.ldexp(x, -e)), e)


def bf16(x):
    """The nearest number. Ties go up, and the largest saturates."""
    e = np.maximum(np.frexp(x)[1] - 9, -134)
    return cut(cut(x, e) + np.ldexp(1.0, e), e + 1).clip(-LARGEST, LARGEST)


def rounded(*parts):
    """Of their sum."""
    return np.vstack(spread(lambda rows: reduce(add, (x.rows(rows) for x in parts)).step(bf16), blocks(len(parts[0].mid), 128)))


def root(x):
    """The square root, cut to 14 bits."""
    x = np.sqrt(cut(x, np.frexp(x)[1] - 30))
    return cut(x, np.frexp(x)[1] - 14)


def width(x):
    """The exponent w = 0 mod 4 at which x div 2^w has 9 to 12 bits beside its sign, but at least -144."""
    return np.where(x, np.maximum(np.frexp(np.where(x < 0, np.nextafter(x, 0), x))[1] - 9, -144) // 4 * 4, -144)


def cell(x):
    """Its number c in steps of 2^-8, and the exponent of its cell's width."""
    c = np.floor(256 * x).astype(np.int64)
    return c, np.where((c == -1) | (c == 0), width(x), np.where((-129 <= c) & (c <= 128), -16, -8))


def silu(S):
    starts, first, factor, shift = np.array(TABLES["silu"]).T
    c, w = cell(x := S.step(lambda x: cut(x := x.clip(-100, 4097 / 256), cell(x)[1])))
    middle, i = x + np.ldexp(0.5, w), np.searchsorted(starts, c, "right") - 1
    curve = middle * np.ldexp((first[i] + c - starts[i]) * factor[i] * (i >= 0), shift[i])
    small = np.where((-(2.0**-136) <= x) & (x < 2.0**-136), x + 2.0**-144 * (x < 0), middle) / 2
    y = (S + given(-(2.0**-8), c.shape)).step(lambda y: cut(y := y.clip(16, 2.0**132), width(y)))
    large = np.minimum(y + np.ldexp(0.5, width(y)), 2.0**132)
    return np.where(c > 4096, large, np.where((c == -1) | (c == 0), small, curve))


@cache
def sigmoid(t):
    with localcontext(prec=60):
        return float(bf16(under(Fraction(1 / (1 + Decimal(-min(max(t, -128), 128)).exp())))))


def sixteen(x):
    """The nearest multiple of 2^-52 with 16 bits, to an integer that counts 2^-200."""
    e = max(abs(x).bit_length() - 16, 148)
    return float((x + (1 << e - 1) >> e) * Fraction(2) ** (e - 200))


def fine(x):
    return int(x * 2**200)


def frozen(x):
    return tuple((key, frozen(y)) for key, y in x.items()) if type(x) is dict else x


@cache
def circle(rope, n):
    """Cosine and sine of position x frequency, on (position, pair), in units of 2^-200."""
    with localcontext(prec=70):
        f = [Decimal(dict(rope)["theta"]) ** (Decimal(-2 * i) / HEAD) for i in range(HEAD // 2)]
        if (scaling := dict(rope)["scaling"]) != "none":
            factor, low, high, context = (Decimal(dict(scaling)[x]) for x in ("factor", "low_freq_factor", "high_freq_factor", "original_context"))
            f = [x * (1 + min(max((high - x * context / 2 / PI) / (high - low), 0), 1) * (1 / factor - 1)) for x in f]
        f = np.array([*map(fine, f)], object)
    term, step, z = 0 * f + 2**200, [0, 0], [(0 * f + 2**200, 0 * f)]
    for k in range(64):
        step[k % 2], term = step[k % 2] + (1 - (k & 2)) * term, (term * f >> 200) // (k + 1)
    for c, s in (z[-1] for _ in range(n - 1)):
        z.append((c * step[0] - s * step[1] >> 200, s * step[0] + c * step[1] >> 200))
    return np.array(z).swapaxes(1, 2)


def heats(temperature, n):
    """The standard scale, log_position's factors, and which of these each position takes."""
    slope, floor, offset = (temperature[x] for x in ("scale", "floor", "offset")) if temperature != "none" else (0, n, 0)
    k = (np.arange(n) + offset) // floor
    with localcontext(prec=70):
        own = [fine(1 + Decimal(slope) * Decimal(1 + j).ln()) for j in range(k[-1] + 1)]
        return fine(8 / Decimal(2).ln() / Decimal(HEAD).sqrt()), own, k


@cache
def rotations(rope, n):
    R, z = np.vectorize(sixteen, [float]), circle(rope, n)
    return R(z)[..., None], R(z * heats("none", 1)[0] >> 200)[..., None]


def turns(pos, temperature, n):
    """The tables of k and q on (position, pair, cosine or sine). Each entry is the sum of a last axis."""
    if pos != "none":
        period = min(n, n if pos["period"] == "none" else pos["period"])
        return [x[np.arange(n) % period] for x in rotations(frozen(pos), period)]
    (scale, own, k), still = heats(temperature, n), np.tile([[1.0], [0]], (n, HEAD // 2, 1, 1))
    apart = temperature != "none" and temperature["rounding"] == "apart"
    own = [sixteen(scale) * sixteen(x) if apart else sixteen(scale * x >> 200) for x in own]
    return still, still * np.array(own)[k, None, None, None]


def weights(curve, octaves):
    """By the number of 2^-8 octaves under the top."""
    y = np.arange(256 * octaves + 1)
    return np.ldexp(np.array(curve)[y % 256] * (y < y[-1]), -12 - y // 256)


EXP2 = weights(TABLES["exp2"], 144)


def softmax(q, k, v, seen):
    scores = dot(q, k) * (seen / 8)
    top = np.where(seen, up := -(scores * (-1 / 8)).floor(), up.min()).max(1, keepdims=True)
    y = (given(8 * top * seen, seen.shape) + scores * -1.0).step(lambda x: np.floor(256 * x.clip(0, 144)))
    P = EXP2[y.astype(int)] * seen
    return (dot(P, v.T) * np.ldexp(added(P).into(2**38).floor().astype(float), -38)).step(bf16)


def attend(softmax, chunk, rows, q, k, v):
    """These rows of one head. A row sees the keys of its chunk up to itself."""
    out, (q, k, v) = [], (x.astype(float) for x in (q, k, v))
    for own in blocks(rows.stop, 128, rows.start):
        keys = np.arange(own.start // chunk * chunk, own.stop)
        seen = (keys <= np.c_[own]) & (keys // chunk == np.c_[own] // chunk)
        out.append(softmax(q[np.array(own) - rows.start], k[keys], v[keys], seen))
    return np.vstack(out)


# Constructs. Each gives the stream behind it.


class Tap:
    """A norm's output. Times a line of integers it counts 2^-414."""

    def __init__(self, rows):
        self.rows, self.shape = rows, rows.shape

    @property
    def exact(self):
        return np.frompyfunc(Fraction, 1, 1)(self.rows)

    def __matmul__(self, line):
        return np.array([int(total(x * line) * 2**414) if line.any() else 0 for x in self.rows], object)


def want(holds, what):
    if not holds:
        raise ValueError(what)


def flat(w):
    """With a row for each sum."""
    return (w := np.asarray(w)).reshape(-1, w.shape[-1])


def inverse_root(p, x):
    dim = x.shape[1] if p["dim"] == "width" else Fraction(p["dim"], 2**64)
    squares = Sums(s := (x * x).sum(1, keepdims=True), SLACK * x.shape[1] * s, lambda i, _: total(x[i] ** 2))
    return (squares + given(Fraction(p["eps"], 2**64), s.shape)).into(dim).step(root)


def norm(p, x):
    return x * inverse_root(p, x) * floats(np.asarray(p["W"]["gain"]))


def turn(n, w, table):
    a, b, heads = dot(n, (w := flat(w))[::2]), dot(n, w[1::2]), len(w) // HEAD

    def some(rows):
        cos, sin = (np.tile(table[rows][:, :, j], (1, heads, 1)).transpose(2, 0, 1) for j in range(2))
        sums = (reduce(add, (a.rows(rows) * x + b.rows(rows) * y for x, y in zip(*z))) for z in ((cos, -sin), (sin, cos)))
        return np.stack([x.step(bf16) for x in sums], -1)

    return np.vstack(spread(some, blocks(len(n), 128))).reshape(len(n), heads, HEAD)


def attention(p, x, n, model):
    W, T = p["W"], len(x)
    heard = np.arange(p["heads"]) // (p["heads"] // p["kv_heads"]) if type(p["kv_map"]) is str else p["kv_map"]
    on_k, on_q = [floats(W["turn_" + y][range(T)]) for y in "kq"] if p["pos"] == "private" else turns(p["pos"], p["temperature"], T)
    q, k = turn(n, W["q"], on_q), turn(n, W["k"], on_k)
    q, k, v = (y.astype(np.float32) for y in (q, k, rounded(dot(n, flat(W["v"]))).reshape(k.shape)))
    rule = softmax if model["softmax"] == "exact_scores" else import_module("reference.bf16_long").softmax
    chunk = T if p["mask"] == "causal" else p["mask"]["length"]
    part = lambda h, s, rows: workers().submit(attend, rule, chunk, rows, q[rows, h], k[: rows.stop, s], v[: rows.stop, s])
    parts = [[part(h, s, rows) for h, s in enumerate(heard)] for rows in blocks(T, 1024)]
    o = np.block([[y.result() for y in row] for row in parts])
    return rounded(given(x, x.shape), dot(o, np.asarray(W["o"]).reshape(x.shape[1], -1)))


def neurons(n, gate, up, down):
    gate, up = dot(n, gate), dot(n, up)
    h = spread(lambda rows: (up.rows(rows) * silu(gate.rows(rows))).step(bf16), blocks(len(n), 64))
    return dot(np.vstack(h), down)


def gated(p, n, *expert):
    return neurons(n, *(p["W"][y][expert[0]] if expert else np.asarray(p["W"][y]) for y in ("gate", "up", "down")))


def mlp(p, x, n, model):
    return rounded(given(x, x.shape), gated(p, n))


def moe(p, x, n, model):
    def routed(e):
        rows = np.flatnonzero(expert == e)
        out[rows] = rounded(given(x[rows], x[rows].shape), shared.rows(rows), gated(p["expert"], n[rows] * share[rows], e))

    if p["router"] == "sigmoid_lut":
        return import_module("reference.bf16_mixed").moe(p, x, n)
    expert, out = (logits := dot(n, np.asarray(p["W"]["router"]))).first_largest(), 0 * x
    share = np.c_[[*map(sigmoid, logits.step(bf16)[range(len(x)), expert])]] if p["normalize"] == "none" else np.ones((len(x), 1))
    shared = gated(p["shared"], n)
    spread(routed, np.unique(expert))
    return out


def mamba2(p, x, n, model):
    return import_module("reference.bf16_mixed").mamba2(p, x, n)


def logits(model, n):
    """Of the tokens in use, rounded up to 2^-10."""
    return np.hstack(spread(lambda rows: -(dot(n, model["W"]["head"][rows]) * -1024.0).floor(), blocks(model["used_tokens"], 2**12)))


def run(model, tokens):
    want(len(tokens) <= model["context"], "the text is longer than the context")
    x, taps = floats(model["W"]["embedding"][[*tokens]]), []
    for layer in model["layers"]:
        for p in layer:
            n = norm(p["pre_norm"], x)
            taps += [Tap(n)] * (p is layer[0])
            x = globals()[p["is"].lower()](p, x, n, model)
    taps += [Tap(last := norm(model["norm"], x))] * (model["depth"] + 1 - len(taps))
    some = lru_cache(1)(lambda i: logits(model, last[128 * i :][:128]))
    unused = np.full(n := model["vocab"] - model["used_tokens"], -(2**282) if n else 0, object if n else int)  # Their lines are 0.
    return Run(taps, lambda rows: np.array([np.append(some(t // 128)[t % 128], unused) for t in rows]), np.zeros(len(x), bool), None, 382)


# What an opening holds


def zero(codes):
    return not (codes & 0x7FFF).any()


def same(pieces, x):
    """Whether each two pieces add up to the number."""
    a, b = np.moveaxis(pieces, -1, 0)
    return ((a + b == x) & (x - a == b) & (x - b == a)).all()


class Lazy:
    """Codes that are read when asked for, by their first axis."""

    def __init__(self, n, read, *given):
        self.n, self.read = n, partial(read, *given)

    def __getitem__(self, rows):
        return self.read(rows) if np.ndim(rows) else self.read([rows])[0]

    def __array__(self, *_, **more):
        return self.read(range(self.n))

    whole = __array__


class Files:
    """Weights lie on the bounds of the sizes. Zeros beside large ones are checked as these are read."""

    def __init__(self, opening, room, d):
        self.opening, self.room, self.d = opening, room, d

    def codes(self, name, length, rows):
        def some(x):
            out[x.start : x.stop] = self.opening.planes(name, 1, 2 * length, rows[x.start : x.stop])[0].view("<u2")

        out = np.empty((len(rows), length), np.uint16)
        spread(some, blocks(len(rows), 256))
        return out

    def read(self, name, length, rows=range(1)):
        return floats(self.codes(name, length, rows))

    def hot(self, name, length, rows):
        want(np.isin(x := self.read(name, length, range(rows)), (0, 1)).all(), f"{name}: bits")
        return x

    def matrix(self, name, rows):
        return self.codes(name, self.room, rows)[:, : self.d]

    def grouped(self, name, size, order, rows):
        return self.matrix(name, (size * np.c_[order[rows]] + np.arange(size)).ravel()).reshape(len(rows), size, -1)

    def live(self, x):
        """Of weights with a row for each channel."""
        want(zero(x[self.d :]), "d_model: weights add to channels past it")
        return x[: self.d]

    def looked(self, rows):
        return self.live(self.codes("embedding/lines", self.room, rows).T).T

    def into_stream(self, name, shape, rows):
        return self.live(self.codes(name, np.prod(shape), range(self.room)))[rows].reshape(-1, *shape)

    def output(self, name, heads, order, awake, rows):
        return (self.into_stream(name, (heads, HEAD), rows) * np.c_[awake].astype(np.uint16))[:, order]

    def across(self, name, lines, length, used, rows):
        """Of experts, whose files have the summed axis first."""
        return np.array([self.codes(name, length, range(e * lines, e * lines + used)).T for e in rows])

    def routed_down(self, name, N, rows):
        return np.array([*map(self.live, self.across(name, N, self.room, N, rows))])

    def joined(self, shared, routed, axis, rows):
        return np.concatenate([shared, routed[0]], axis)[rows]

    def pieces(self, name, rows):
        return self.codes(name, 2 * HEAD, rows).reshape(len(rows), -1, 2, 2)

    def numbers(self, name, most):
        """A norm's divisor, and what it adds to the squares, in units of 2^-64."""
        x = self.read(name, 4, range(2))
        dim, eps = (total(y) * 2**64 for y in x)
        want((x >= 0).all() and (x <= most).all() and (cut(x, -64) == x).all(), f"{name}: multiples of 2^-64")
        want(2**64 <= dim <= most << 64 and 0 <= eps - 1 <= most - 1 << 64, f"{name}: range")
        return int(dim), int(eps)

    def norm(self, gain, numbers, by_width):
        dim, eps = self.numbers(numbers, self.room)
        want(not by_width or dim == self.d << 64, f"{numbers}: dim")
        return {"is": "RMSNorm", "eps": eps, "dim": "width" if by_width else dim, "W": {"gain": self.matrix(gain, [0])[0]}}

    def attention(self, i, heads, order, keys, awake):
        """The member's heads are these of the file's."""
        at = f"layer{i}/rest/"
        W = {x: Lazy(len(y), self.grouped, at + x, HEAD, y) for x, y in dict(q=order, k=np.arange(keys), v=np.arange(keys)).items()}
        return W | dict(o=Lazy(self.d, self.output, at + "o", heads, order, awake))

    def halves(self, i, N, experts):
        """The shared expert, and the others."""
        at = f"layer{i}/mlp/"
        shared = {x: Lazy(N, self.matrix, at + x) for x in ("gate", "up")} | dict(down=Lazy(self.d, self.into_stream, at + "down", [N]))
        routed = {x: Lazy(experts, self.across, at + "routed_" + x, self.room, N, self.d) for x in ("gate", "up")}
        return shared, routed | dict(down=Lazy(experts, self.routed_down, at + "routed_down", N))

    def mlp(self, i, N):
        """Its neurons are the shared expert's and expert 0's."""
        a, b = self.halves(i, N, 1)
        return {x: Lazy(self.d if x == "down" else 2 * N, self.joined, a[x], b[x], int(x == "down")) for x in a}

    def ends(self, vocab):
        return dict(embedding=Lazy(vocab, self.looked), head=Lazy(vocab, self.matrix, "head/lines"))

    def mute(self, i, heads):
        return not heads.any() or zero(self.into_stream(f"layer{i}/rest/o", (len(heads), HEAD), range(self.d))[:, heads])

    def used(self, vocab):
        used = vocab - int((unused := self.read("head/unused", vocab)[0]).sum())
        want(used and (unused == (np.arange(vocab) >= used)).all(), "used_tokens: the first ones")
        want(all(zero(self.codes("head/lines", self.room, rows)) for rows in blocks(vocab, 2**13, used)), "head: unused tokens")
        return used


class Filled(Fill):
    """Each block has the model's norm ahead of it."""

    def value(self, p, x, known, path):
        if x is not None and kind(p) == "node" and p[1] in ("RoPE", "log_position"):
            return [y for y in self.value(p, None, known, path) if y[0] == x] or self.no(path)
        if type(x) is not dict or kind(p) != "node":
            return super().value(p, x, known, path)
        fields = {key: y for key, y in x.items() if key not in ("W", "pre_norm")}
        found = [(y | {key: x[key] for key in x.keys() & {"W"}}, k) for y, k in super().value(p, fields, known, path)]
        if "pre_norm" not in x:
            return found
        return [(y | {"pre_norm": z}, own) for y, k in found for z, own in self.value(get(self.family.fields, "norm"), x["pre_norm"], k, [*path, "norm"])]


def turned(files, i, listed, n, chunked):
    """The words whose tables the layer has. Beside chunked masks these lack the temperature."""
    own = [Lazy(n, files.pieces, f"layer{i}/turn_{x}") for x in "kq"]
    if listed[0]["pos"] == "private":
        want(all(abs(floats(x.whole())).max() <= 7 for x in own), f"layers[{i}].pos: range")
        return listed[0], dict(zip(("turn_k", "turn_q"), own))
    for p in listed:
        if all(same(floats(x.whole()), y[..., 0]) for x, y in zip(own, turns(p["pos"], "none" if chunked else p["temperature"], n))):
            return p, {}
    raise ValueError(f"layers[{i}]: pos and temperature")


def member(s, opening):
    """It has the greatest depth, and all sizes at their bounds but d_model, heads, kv_heads, top_k and used_tokens."""
    [family], mixed = s.families, mixes(s.families[0].fields) and import_module("reference.bf16_mixed")
    fill, fields, sort = Filled(s, family), family.fields, lambda x: x[1] + "_latent" * (x[1] == "MoE" and get(x, "latent") != "none")
    offered = [{sort(x): [y for form in place for slot in form for y in slot if sort(y) == sort(x)] for form in place for slot in form for x in slot} for place in places(family)]
    most = lambda name, *keys, of=offered: max((span(family, reduce(get, keys, x))[1] for place in of for x in place.get(name, [])), default=0)
    some = lambda name, key: [y for place in offered for x in place.get(name, []) for y in options(get(x, key))]
    closed = lambda x: fill.value(x, None, {}, [])[0][0]
    room, by_width, vocab = span(family, get(fields, "d_model"))[1], get(get(fields, "norm"), "dim") == "width", get(fields, "vocab")
    files = Files(opening, room, room)
    files.d = files.numbers("last/numbers", room)[0] >> 64 if by_width else room
    H, S, E = most("Attention", "heads"), most("Attention", "kv_heads"), most("MoE", "experts")
    N, chunk = most("MoE", "expert", "hidden") or most("MLP", "hidden") // 2, max(x != "causal" and get(x, "length") for x in some("Attention", "mask"))
    first = mixed.tenants(files, offered) if mixed else np.ones((len(offered), 2), bool)
    gated = lambda n, W: {"is": "MLP", "hidden": n, "W": W}

    def mixer(i, place):
        """As a function of the number of key heads, or of None if the map is private."""
        own = "Mamba2" in place and mixed.held_mamba2(files, i, closed(place["Mamba2"][0]), by_width)  # An idle one keeps its ranges too.
        if (name := "Attention" if first[i, 0] else "Mamba2") == "Mamba2":
            return lambda K: {"is": name} | own
        keys, sources, h = ("pos", "temperature", "mask"), files.hot(f"layer{i}/sources", S, H), np.arange(H)
        want((sources.sum(1) == 1).all(), f"layers[{i}]: one key head for each head")
        listed = [dict(zip(keys, map(closed, y))) for x in place[name] for y in product(*(options(get(x, key)) for key in keys))]
        words, W = turned(files, i, listed, chunk or get(fields, "context"), chunk)
        want(not chunk or files.mute(i, ~import_module("reference.bf16_long").heard(files, i, words, chunk, sources)), f"layer{i}/heard")
        awake, sources = files.hot(f"layer{i}/awake", 1, H)[:, 0] if mixed else 1 + 0 * h, sources.argmax(1)

        def read(K):
            want(not K or files.mute(i, (sources != h % K) | (h >= H // K * K)), "kv_map: the heads aren't grouped")
            order = h[: H // K * K].reshape(-1, K).T.ravel() if K else h
            own = dict(heads=len(order), kv_heads=K or S, kv_map="grouped" if K else sources.tolist(), W=W | files.attention(i, H, order, K or S, awake))
            return {"is": name} | words | own

        return read

    def second(i, place):
        if "MoE_latent" in place:
            sizes = [most("MoE_latent", *x.split()) for x in ("experts", "latent", "expert hidden", "shared hidden")]
            own, expert, shared = mixed.held_moe(files, i, *sizes)
        if not first[i, 1]:
            return [{"is": "MoE", "experts": sizes[0], "latent": sizes[1], "expert": gated(sizes[2], expert), "shared": gated(sizes[3], shared)} | own]
        if "MLP" not in place and "MoE" not in place:
            return []
        if "MoE" not in place and not mixed:
            return [gated(n := most("MLP", "hidden", of=[place]), files.halves(i, n, 0)[0])]
        if (whole := files.hot(f"layer{i}/dense", 8, 1)[0, 0]) and "unit" not in some("MoE", "normalize"):
            want(zero(opening[f"layer{i}/rest/router"].view("<u2")), f"layers[{i}]: router")
            return [gated(2 * N, files.mlp(i, N))]
        shared, expert = (gated(N, x) for x in files.halves(i, N, E))
        W = dict(router=Lazy(E, files.matrix, f"layer{i}/rest/router"))
        return [{"is": "MoE", "experts": E, "latent": "none", "normalize": "unit" if whole else "none", "expert": expert, "shared": shared, "W": W}]

    ahead = lambda i, j: {"pre_norm": files.norm(f"layer{i}/rest/gain{j}", f"layer{i}/numbers{j}", by_width)}
    layers = [(mixer(*x), ahead(x[0], 1), [y | ahead(x[0], 2) for y in second(*x)]) for x in enumerate(offered)]
    used = files.used(vocab)
    ends = dict(d_model=files.d, used_tokens=1 * (np.arange(vocab) >= used), norm=files.norm("last/gain", "last/numbers", by_width), W=files.ends(vocab))
    for K in range(1, min(H, S) + 1) if "grouped" in some("Attention", "kv_map") else [None]:
        try:
            return fill.model(ends | dict(layers=[[read(K) | norm, *more] for read, norm, more in layers])) | dict(used_tokens=used)
        except ValueError as no:
            why = no
    raise why
