# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The state-space calls against functions/hybrid/scan_model.py.

    python3 tests/scan_calls.py write DIR        or, at full size:  time DIR
    build/prove DIR/program DIR/proof --weights DIR --test-keys --heap 176 --dump last [--padding skip]
    python3 tests/scan_calls.py check DIR

Kinds may follow DIR. With LONG set, a slot has so many positions, and 1,120 at least.
"""

import json
import os
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np

sys.path[0] = str(Path(__file__).resolve().parent.parent)
from functions.exact import model
from functions.exact.model import floats, get
from functions.hybrid import format as f
from functions.hybrid import model as hybrid
from functions.hybrid.scan_format import fields
from functions.hybrid.scan_frame import rates

mode, folder, rng = sys.argv[1], Path(sys.argv[2]), np.random.default_rng(0)
longest = max(int(os.environ.get("LONG", 0)) - 96, 1024)
slots, positions, own, G, D = (
    (13, 1024, 16, (8, 9), (4096, 4608))
    if mode == "time"
    else (1, longest + 96, 2, (1, 2), (72, 128)) if "LONG" in os.environ else (2, 160, 4, (2, 3), (72, 128))
)
tokens, X, BC = slots * positions, [64 * own * g for g in G], [256 * G[1]] * 2
config = f.config() | {
    "cards": 1,
    "slots": slots,
    "positions": positions,
    "longest": min(positions, longest),
    "width": D[1],
    "groups": G[1],
    "scan_heads": own * G[1],
    "padding": {},
    "alike": [],
}


def spread(shape, low=-134, high=127.99):
    return rng.choice([-1, 1], shape) * 2 ** rng.uniform(low, high, shape)


KINDS = {
    "usual": lambda shape: rng.normal(0, shape[1] ** -0.5, shape) if shape[0] > 1 else spread(shape, -3, 1),
    "rare": lambda shape: np.where(rng.random(shape) < 0.004, spread(shape, -70, 4), KINDS["usual"](shape)),
    "dead": lambda shape: KINDS["usual"](shape) * 2.0 ** (-50 * (rng.random((shape[0], 1)) < 0.1)),
    "steep": lambda shape: spread(shape, -22, 6),
    "wild": spread,
    "sparse": lambda shape: spread(shape) * (rng.random(shape) < 0.05),
    "least": lambda shape: spread(shape, high=-130),
    "small": lambda shape: spread(shape, -40, -30),
    "huge": lambda shape: abs(spread(shape, 127.5, 127.999)),
    "ties": lambda shape: rng.integers(-2, 3, shape) / 4,
    "aligned": lambda shape: np.full(shape, 255 / 256),
    "zero": np.zeros,
}


class Case:
    def buffer(self, kind, n, name=""):
        self.data[name := name or f"{self.kind}{len(self.data)}"] = np.zeros(
            (1, n), {"int": "u2", "raw": "u1", "field": object, "digits": "i8"}.get(kind, "u4")
        )
        self.lines.append(
            {"op": "buf", "name": name, "kind": kind, "n": n, "each": True}
            | (
                {"digits": 15, "bf16": [133]}
                if kind == "int"
                else {"kind": "int", "digits": 2} if kind == "digits" else {}
            )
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
            | ({"prime": "prime"} if "prime" in reads else {})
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

    def fetch(self, name, x=None):
        (self.data[name] if x is None else x).tofile(folder / name)
        for step in "fetch", "await":
            self.call(step, {}, {"out": name}, file=name)
        return name

    def matrix(self, rows, columns, by=1):
        name = self.buffer("int", rows[1] * columns[1])
        x = (np.array(KINDS[self.kind]((rows[0], columns[0])) * by, "f4").view("u4") >> 16).astype("u2")
        if BC in (rows, columns):
            x.reshape(2, G[1], -1)[:, G[0] :] = 0
        self.data[name].reshape(rows[1], columns[1])[: rows[0], : columns[0]] = x
        config["padding"][name] = {
            "file": name,
            "own": [rows[0], 2 * columns[0]],
            "room": [rows[1], 2 * columns[1]],
            "blocks": [0],
        }
        return self.fetch(name, x)

    def site(self, prefix, site, sizes):
        n, stem, live = tokens * sizes[1], f"{self.kind}{len(self.data)}", -(-sizes[0] // 128)
        config["alike"] += [
            {
                "buffers": [stem],
                "row": sizes[1],
                "live": 128 * live,
                "labels": [*range(live)] + [-1] * (sizes[1] // 128 - live),
            }
        ] * (128 * live < sizes[1])
        self.sites[name := self.buffer("raw", f.distance_bytes(site, n), stem + "/distances")] = site, n
        if not f.entry(site).cell.fields:
            return {prefix: name}
        return {prefix + "distances": name, prefix + "cells": self.buffer("raw", f.cell_bytes(n), stem + "/cells")}

    def factor(self, x, width, count):
        m, e = np.frexp(((floats(x, width) ** 2).mean(1) + 1e-4) ** -0.5)
        model.fill(
            self.data[name := self.buffer("list", count)],
            np.ldexp(m, f.NORM_BITS) + 65536 * (e - f.NORM_BITS - f.NORM_GRID),
        )
        return self.fetch(name)

    def table(self, name, items, abreast):
        return self.buffer("planes", items // abreast * (abreast * sum(fields(positions)[name].values()) + 3 & -4))

    def coins(self, n):
        self.data[name := self.buffer("field", n)] = rng.integers(2**61, size=(1, n, 2))
        self.fetch(name)
        self.data[name] = self.data[name].astype(object) @ [1, 2**64] if mode == "check" else None
        return name

    def __init__(self, kind):
        self.kind, self.lines, self.data, self.sites = kind, [], {}, {}
        M, call, site, heads, usual = (
            self.matrix,
            self.call,
            self.site,
            [own * g for g in G],
            kind in ("usual", "rare", "dead"),
        )
        x, words, layout, numbers = (
            M([tokens] * 2, D),
            tokens * heads[1],
            self.buffer("list", tokens // 32),
            self.buffer("int", 8),
        )
        n = {"in": x, "gain": M((1, 1), D), "factor": self.factor(self.data[x], D[1], tokens)}
        self.data[layout][0, -3:] = (positions // 32 - 3) * (mode != "time")
        model.fill(self.data[numbers], np.array([64 * own, 0, 0, 0, 2**-7, 0, 0, 0]))
        layout, rate = {"layout": self.fetch(layout)}, self.buffer("int", 4 * heads[1])
        self.data[rate][:] = rates(np.r_[rng.uniform(*(-3, 2) if usual else (-30, 30), heads[0]), [256] * own]).ravel()
        for _ in range(1 + (mode == "time")):
            s = call(
                "scan_in",
                n | {"x": M(X, D), "bc": M(BC, D), "step": M(heads, D), "z": M(X, D)},
                site("x_sums", "bare_sums", X)
                | site("bc_sums", "bare_sums", BC)
                | site("step_sums", "bare_sums", heads)
                | site("z_", "gate", X),
            )
            lists = {
                name: self.buffer("list", words * k)
                for name, k in {"key": 1, "query": 1, "down": 1, "high": 3, "low": 3}.items()
            }
            call(
                "scan_steps",
                {"sums": s["step_sums"], "bias": M((1, 1), heads), "rate": self.fetch(rate)} | layout,
                site("margin_distances", "scan_margin", [-(-heads[1] // 64) * 128] * 2)
                | lists
                | {
                    "steps": self.table("steps", words // 32, 1),
                    "curves": self.table("curves", words // 32, 1),
                    "state": self.table("state", words // 32, 1),
                    "marks": self.table("marks", words // 32 * (marks := 3 * max(positions // 32, 32)), marks),
                },
            )
            lists, reads = dict([*lists.items()][:3]) | {"floor": self.buffer("list", tokens * 2 * G[1])}, {}
            for name, sizes in ("x", X), ("bc", BC):
                conv = (
                    {"sums": s[name + "_sums"], "taps": M(sizes, (4, 4), 0.5), "bias": M((1, 1), sizes, 0.25)}
                    | layout
                    | ({"key": lists["key"]} if name == "x" else {})
                )
                codes = site("gate_", "scan_gate", sizes) | site("", "scan_x" if name == "x" else "scan_whole", sizes)
                more = codes | (
                    {
                        "floor": lists["floor"],
                        "floors": self.table("floors", tokens // 16 * G[1], 1),
                        "counts": self.table("counts", tokens // 16 * G[1], 2),
                    }
                    if name == "bc"
                    else {}
                )
                reads[name] = call(
                    "scan_conv",
                    conv,
                    {"out": self.buffer("int" if name == "x" else "digits", tokens * sizes[1])} | more,
                    part=name,
                )["out"]
                kinds, roles = ["scan_gate", "scan_x" if name == "x" else "scan_whole"], {
                    ("0" if "gate" in role else "1") + role.removeprefix("gate_"): x for role, x in codes.items()
                }
                call(
                    "exact_lay",
                    roles,
                    {
                        "table": self.buffer(
                            "planes", tokens * sizes[1] // 32 * (sum(f.entry(k).width for k in kinds) + 3 & -4)
                        )
                    },
                    sites=kinds,
                    slots=1,
                )
            folds = {part: self.coins(sizes[1] // 32) for part in ("1line", "1size", "1highest", "1D")}
            call(
                "exact_fold",
                roles | {part + "_weights": x for part, x in folds.items()} | {"prime": "prime"},
                {part + "_fold": self.buffer("field", 32 * tokens) for part in folds},
                sites=kinds,
                J1=1,
                A=tokens,
                J2=sizes[1] // 32,
                slots=1,
            )
            g = call(
                "scan_scan",
                reads | lists | {"skip": M((1, 1), heads), "z_cells": s["z_cells"]},
                site("y_distances", "scan_sums", X)
                | site("", "scan_gated", X)
                | {"out": self.buffer("int", tokens * X[1])},
            )["out"]
            factor = call(
                "scan_norm",
                {"in": g, "numbers": self.fetch(numbers)},
                {"factor": self.buffer("list", tokens * G[1]), "words": self.buffer("planes", tokens * G[1] * 108)},
            )["factor"]
            call(
                "hybrid_add",
                {"stream": x, "scan_in": g, "scan_gain": M((1, 1), X), "scan_factor": factor, "scan_weights": M(D, X)},
                site("", "normed_stream", D) | {"out": self.buffer("int", tokens * D[1])},
                site="normed_stream",
                parts=["scan_"],
            )
            late = lists | {"prime": "prime"}
            call("scan_divided", late | {"in": self.coins(words)}, {"out": self.buffer("field", words)})
            call(
                "scan_states",
                late | {"x": self.coins(words), "bc": reads["bc"], "weights": self.coins(own)},
                {"out": self.buffer("field", tokens * 128 * G[1])},
            )
            call("scan_reach", late | {"weights": self.coins(positions)}, {"out": self.buffer("field", words)})

    def same(self, name):
        if self.data[name].dtype == object:
            return (self.data[name] == residues(name)).all()
        if self.data[name].dtype == "i8":
            return (
                self.data[name]
                == [1, 256] @ np.fromfile(folder / f"proof.last.{name}", "i1").reshape(2, -1).astype(int)
            ).all()
        want, made = (
            self.data[name],
            np.fromfile(folder / f"proof.last.{name.replace('/', '_')}", self.data[name].dtype)[None],
        )
        made, tail = np.hsplit(made, want.shape[1:])
        if want.dtype != "u1":
            return (want == made).all()
        codes = get({"": want})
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


def residues(name):
    return np.fromfile(folder / f"proof.last.{name}", "u8").reshape(1, -1, 2).astype(object) @ [1, 2**64]


def check(kind):
    case, wrong = cases[kind], []
    case.data["prime"] = residues("prime")
    for line in (line for line in case.lines if "_" in line["name"] and line["op"] == "call"):
        hybrid.call(line["name"], line["args"], {role: case.data[name] for role, name in line["bufs"].items()}, config)
        wrong += [f"{line['tag']} {role}" for role in line["writes"] if not case.same(line["bufs"][role])]
    return f"{kind} " + (f"DIFFERS in {wrong[:6]}" if wrong else "equal")


folder.mkdir(parents=True, exist_ok=True)
cases = {kind: Case(kind) for kind in (["usual"] if mode == "time" else sys.argv[3:] or KINDS)}
lines = sum(
    (case.lines for case in cases.values()),
    [
        {"format": 4, "name": "scan", "cards": 1, "toy": True, "config": config},
        {"op": "buf", "name": "prime", "kind": "field", "n": 4097, "each": False},
        {"op": "prime", "who": "pv", "out": "prime", "first": 0},
    ],
)
(folder / "program").write_text("".join(json.dumps(line) + "\n" for line in lines))
if mode == "check":
    print(found := "; ".join(Pool(len(cases)).map(check, cases)))
    sys.exit("DIFFERS" in found)
