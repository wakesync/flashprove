# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact function's calls that multiply by weights, against model.py.

python3 tests/exact_linear.py write DIR CARDS        or, for two layers at full size:  time DIR CARDS
build/prove DIR/program DIR/proof --weights DIR --dump last [--padding skip]
python3 tests/exact_linear.py check DIR CARDS
"""

import json
import sys
from multiprocessing import Pool
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import own

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from functions.exact import format as f
from functions.exact import model

mode, folder, cards, rng = sys.argv[1], Path(sys.argv[2]), int(sys.argv[3]), np.random.default_rng(0)
# The model's sizes and the frame's.
tokens, held, D, N, V = (
    (12288, 16, (5120, 6144), (8192, 9216), (1024, 2048))
    if mode == "time"
    else (32, 3, (264, 384), (72, 128), (128, 128))
)
config = f.config() | {
    "cards": cards,
    "positions": tokens,
    "width": D[1],
    "neurons": N[1],
    "experts": held * cards,
    "padding": {},
}
cases, calls = {}, model


def spread(shape, low=-134, high=127.99):
    return rng.choice([-1, 1], shape) * 2 ** rng.uniform(low, high, shape)


KINDS = {
    "usual": lambda shape: rng.normal(0, shape[1] ** -0.5, shape) if shape[0] > 1 else spread(shape, -1, 1),
    "rare": lambda shape: np.where(rng.random(shape) < 0.004, spread(shape, -70, 4), KINDS["usual"](shape)),
    "steep": lambda shape: spread(shape, -22, 6),
    "wild": spread,
    "sparse": lambda shape: spread(shape) * (rng.random(shape) < (0.05 if shape[0] > 1 else 1)),
    "tiny": lambda shape: spread(shape, high=-120) if shape[0] > 1 else spread(shape, 100),
    "least": lambda shape: spread(shape, high=-130),
    "huge": lambda shape: abs(spread(shape, 127.5, 127.999)),
    "ties": lambda shape: rng.integers(-2, 3, shape) / 4,
    "aligned": lambda shape: (
        abs(np.outer(*(spread(n, -2, -1) for n in shape))) if shape[0] > 1 else np.full(shape, 0.072)
    ),  # the largest sums
    "zero": np.zeros,
}


class Case:
    def buffer(self, kind, n, each=True):
        self.data[name := f"{self.kind}{len(self.data)}" + "/codes" * (kind == "raw")] = np.zeros(
            (cards if each else 1, n), {"int": "u2", "raw": "u1"}.get(kind, "u4")
        )
        self.lines.append(
            {"op": "buf", "name": name, "kind": kind, "n": n, "each": each}
            | ({"digits": 15, "bf16": [133]} if kind == "int" else {})
        )
        return name

    def call(self, name, reads, writes, **args):
        self.lines.append(
            {
                "op": "call",
                "who": "p",
                "tag": f"{name}{len(self.lines)}",
                "name": name,
                "args": args,
                "bufs": reads | writes,
                "writes": list(writes),
            }
        )
        for b in (
            b for role, b in writes.items() if b in self.sites and "_sums" not in role and mode != "time"
        ):  # This sees into boxes.
            (site, n), words = self.sites[b], f.square_words(self.sites[b][0])
            self.call(
                "exact_squares",
                {"0distances": b},
                {"table": self.buffer("planes", words * n // f.BLOCK)},
                words=words,
                sites=[{"site": site, "entries": n, "row": n // tokens}],
            )
        return writes

    def fetch(self, name, x):
        x.tofile(folder / name)
        for step in "fetch", "await":
            self.call(step, {}, {"out": name}, file=name)
        return name

    def matrix(self, rows, columns, count=0):
        """So many on each card, or one for all."""
        name, blocks = self.buffer("int", max(count, 1) * rows[1] * columns[1], count > 0), [
            i * (mode != "time") for i in range(count * cards or 1)
        ]
        x = (np.array([KINDS[self.kind]((rows[0], columns[0])) for _ in {*blocks}], "f4").view("u4") >> 16).astype("u2")
        self.data[name].reshape(-1, rows[1], columns[1])[: len(x), : rows[0], : columns[0]] = x
        config["padding"][name] = {
            "file": name,
            "own": [rows[0], 2 * columns[0]],
            "room": [rows[1], 2 * columns[1]],
            "blocks": blocks,
        }
        return self.fetch(name, x)

    def site(self, prefix, site, sizes):
        n = tokens * sizes[1]
        self.sites[name := self.buffer("raw", f.distance_bytes(site, n))] = site, n
        if site in ("bare_sums", "margin"):
            return {prefix: name}
        return {prefix + "distances": name, prefix + "cells": self.buffer("raw", f.cell_bytes(n))} | (
            {} if "gate" in site else {prefix + "out": self.buffer("int", n)}
        )

    def neurons(self, part, sizes):
        return (
            self.site(part + "gate_", part + "gate", sizes)
            | self.site(part + "up_sums", "bare_sums", sizes)
            | self.site(part, part + "neuron", sizes)
        )

    def __init__(self, kind):
        self.kind, self.lines, self.data, self.sites = kind, [], {}, {}
        M, call, wide, words = (
            self.matrix,
            self.call,
            [2 * n for n in N],
            {name: tokens * sum(x.values()) for name, x in f.WORDS.items()},
        )
        x, factor, dense = M([tokens] * 2, D, 1), self.buffer("list", tokens), self.buffer("int", 8, False)
        m, e = np.frexp(((model.floats(self.data[x], D[1]) ** 2).mean(1) + 1e-4) ** -0.5)
        model.fill(self.data[factor], np.ldexp(m, f.NORM_BITS) + 65536 * (e - f.NORM_BITS - f.NORM_GRID))
        self.data[dense][:] = 0x3F80 * (kind == "sparse")
        n = {"in": x, "gain": M((1, 1), D), "factor": self.fetch(factor, self.data[factor])}
        for _ in range(1 + (mode == "time")):
            call(
                "exact_qkv",
                n | {"q": M(D, D), "k": M(V, D), "v": M(V, D)},
                self.site("q_sums", "bare_sums", D) | self.site("k_sums", "bare_sums", V) | self.site("v_", "value", V),
            )
            call("exact_add", {"stream": x, "in": x, "weights": M(D, D)}, self.site("", "stream", D))
        h = call("exact_neurons", n | {"gate": M(wide, D), "up": M(wide, D)}, self.neurons("", wide))
        call("exact_add", {"stream": x, "in": h["out"], "weights": M(D, wide)}, self.site("", "stream", D))
        lists = {name: self.buffer("list", tokens) for name in ("choice", "share")}
        call(
            "exact_route",
            n | {"router": M([held * cards] * 2, D), "dense": self.fetch(dense, self.data[dense])},
            lists
            | self.site("gap_distances", "margin", [-(-held * cards // 128) * 128] * 2)
            | {"words": self.buffer("planes", words["route"])},
        )
        h = call(
            "exact_neurons",
            n | lists | {"gate": M(N, D), "up": M(N, D), "routed_gate": M(D, N, held), "routed_up": M(D, N, held)},
            self.neurons("", N) | self.neurons("routed_", N),
        )
        call(
            "exact_add",
            {
                "stream": x,
                "in": h["out"],
                "weights": M(D, N),
                "routed_in": h["routed_out"],
                "routed_weights": M(N, D, held),
                "choice": lists["choice"],
            },
            self.site("", "long_stream", D),
        )

    def same(self, name):
        want, made = self.data[name], np.fromfile(
            folder / f"proof.last.{name.replace('/', '_')}", self.data[name].dtype
        ).reshape(cards, -1)
        made, tail = np.hsplit(made, want.shape[1:])
        if want.dtype != "u1":
            return (want == made).all()
        codes = model.get({"": want})
        n, words = codes.k.shape[1], f.entry(site := self.sites.get(name, [codes.site])[0]).words
        if name not in self.sites:
            return (made[:, :n] == codes.key).all() and (made[:, n:].view("u2") == codes.n % 2**16).all()
        x, k = (
            sum(y.astype(object) << 8 * a.itemsize * i for i, y in enumerate(np.hsplit(a, a.shape[1] // n)))
            for a in (made[:, : 4 * words * n].view("u4"), made[:, 4 * words * n :])
        )
        rest = 1 << f.POINT + 10 - 32 * words
        if site == "bare_sums":
            full = (
                (x - (x >> 63 << 64))
                * rest
                * tail.view("u8")[:, : 2 * tokens : 2].repeat(n // tokens, 1).astype(object)
            )
            return ((x >> 59 == 31) | (full << 4 * codes.k == (codes.D << f.POINT) + codes.phi << 4 * k)).all()
        return (k == codes.k).all() and np.where(
            codes.phi % rest, x >> 32 * words - 5 == 31, x * rest == (codes.D % 1024 << f.POINT) + codes.phi
        ).all()


def check(kind):
    case, wrong = cases[kind], []
    for line in (line for line in case.lines if line["op"] == "call" and "_" in line["name"]):
        calls.call(line["name"], line["args"], {role: case.data[name] for role, name in line["bufs"].items()}, config)
        wrong += [f"{line['tag']} {role}" for role in line["writes"] if not case.same(line["bufs"][role])]
    return f"{kind} " + (f"DIFFERS in {wrong[:4]}" if wrong else "equal")


def run(Case):
    folder.mkdir(parents=True, exist_ok=True)
    cases.update({kind: Case(kind) for kind in (["usual"] if mode == "time" else KINDS)})
    lines = sum(
        (case.lines for case in cases.values()),
        [{"format": 4, "name": "linear", "cards": cards, "toy": True, "config": config}],
    )
    (folder / "program").write_text("".join(json.dumps(line) + "\n" for line in lines))
    if mode == "check":
        print(found := "; ".join(Pool(len(cases)).map(check, cases)))
        sys.exit("DIFFERS" in found)


if __name__ == "__main__":
    run(Case)
