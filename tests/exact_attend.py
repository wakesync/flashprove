# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The call exact_attend alone, against whole numbers on some of the queries.

PYTHONPATH=. python3 tests/exact_attend.py write|long DIR   or, at full size:  time DIR [LAYER ...], with files LAYER.q, .k and .v
build/prove DIR/program DIR/proof --weights DIR --heap 176 --dump last [--padding skip]
PYTHONPATH=. python3 tests/exact_attend.py check DIR
"""

import json
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from functions.ends.layout import tiles
from functions.exact import format as f
from functions.exact.gadgets import EXP, POINT, STORE

rng, folder = np.random.default_rng(1), Path(sys.argv[2])
VALUES = np.array([f.value_of(code) for code in range(65536)], object)


def normal(shape, share=0, least=0):
    x = rng.standard_normal(shape, np.float32) * 1.3
    return x * 2.0 ** (rng.integers(least, 1, shape) * (rng.random(shape) < share)) if share else x


KINDS = {
    "ordinary": lambda role, shape: normal(shape),
    "steep": lambda role, shape: normal(shape) * (16 ** rng.random((*shape[:2], 1)) if role == "q" else 1),
    "peaks": lambda role, shape: normal(shape) * (1 + 12 * (rng.random((*shape[:2], 1)) < 0.01) if role == "k" else 1),
    "specks": lambda role, shape: normal(shape, 3e-4, -60 if role == "v" else -36),
    "whole": lambda role, shape: np.rint(normal(shape) / 4) * 8,
    "zero": lambda role, shape: normal(shape) * 0,
    "scaled": lambda role, shape: normal(shape) * 2.0 ** {"q": 124, "k": -126, "v": -130}[role],
    "tiny": lambda role, shape: normal(shape) * 2.0 ** {"q": -130, "k": -130, "v": 124}[role],
    "largest": lambda role, shape: (
        np.resize([255, -255, 254], shape[1:]) * np.full(shape, 2.0**120) if role == "v" else normal(shape)
    ),
    "far": lambda role, shape: normal(shape) * (2 ** (50 * rng.random((*shape[:2], 1))) if role == "q" else 1),
    "extremes": lambda role, shape: rng.choice([255 * 2.0**120, 1, 2.0**-133, 0], shape) * rng.choice([-1, 1], shape),
    "wild": lambda role, shape: normal(shape, 1, -258) * 2.0**124,
}


def write(cases, slots, positions, longest, heads, sources, live, copies):
    config = f.config() | {"slots": slots, "positions": positions, "longest": longest, "heads": heads, "stacks": {}}
    lines, tokens = [{"format": 4, "name": "attend", "cards": 1, "toy": True, "config": config}], slots * positions
    for case in cases:

        def buffer(role, kind, n, data=None):
            bufs[role] = f"{name}/{role}"
            lines.append(
                {"op": "buf", "name": bufs[role], "kind": kind, "n": n, "each": True}
                | ({"digits": 15, "bf16": [133]} if kind == "int" else {})
            )
            if data is None:
                return writes.append(role)
            data.tofile(folder / f"{name}.{role}")
            for step in "fetch", "await":
                call(step, {"file": f"{name}.{role}"}, {"out": bufs[role]}, ["out"])

        def call(step, args, bufs, writes):
            lines.append(
                {"op": "call", "who": "p", "tag": name, "name": step, "args": args, "bufs": bufs, "writes": writes}
            )

        name, bufs, writes = Path(case).name, {}, []
        config["stacks"][name] = [live * (case != "zero"), copies]
        for role, room, own in ("q", heads, live), ("k", sources, live // copies), ("v", sources, live // copies):
            x, shape = np.zeros((tokens, room, 128), "<u2"), (tokens, own, 128)
            given = (
                KINDS[case](role, shape)
                if case in KINDS
                else (np.fromfile(f"{case}.{role}", "<u2").astype("<u4") << 16).view("<f4") * 8 ** (role == "q")
            )
            x[:, :own] = np.resize(given.astype("<f4").view("<u4") >> 16, shape)
            buffer(role, "int", x.size, x)
        buffer(
            "sources",
            "int",
            heads * sources,
            0x3F80 * np.eye(sources, dtype="<u2")[[i % (live // copies) if i < live else live // copies for i in range(heads)]],
        )
        if longest < positions:
            buffer(
                "layout",
                "list",
                tokens // 32,
                np.array([(np.arange(positions // 32) >= cut) * cut for cut in (4, 7)], "<u4"),
            )
        for prefix, site, n in ("score_", "score", slots * len(tiles(config)[0]) * 1024 * heads), (
            "",
            "mixed",
            tokens * heads * 128,
        ):
            buffer(prefix + "cells", "raw", f.cell_bytes(n))
            buffer(prefix + "distances", "raw", f.distance_bytes(site, n))
        buffer("out", "int", n)
        buffer("words", "planes", tokens * heads * 24)
        call("exact_attend", {}, bufs, writes)
    (folder / "program").write_text("".join(json.dumps(line) + "\n" for line in lines))


def check(name):
    def made(role, kind="u1"):
        return np.memmap(folder / f"proof.last.{name}_{role}", kind, "r")

    def same(site, i, S, key, n):
        """Of a boxed code, this sees only the cell and the level."""
        (cells, distances), e = codes[site], f.SITES[site]
        count, (level, D, phi) = len(cells) // 3, e.measure(S - e.boundary(key, n))
        x = (
            int.from_bytes(distances[: 4 * e.words * count].view("<u4")[i::count].tobytes(), "little", signed=True)
            << POINT + 10 - 32 * e.words
        )
        fits = phi % 2 ** (POINT + 10 - 32 * e.words) == 0
        return (cells[i], cells[count:].view("<i2")[i], distances[4 * e.words * count + i]) == (key, n, level) and (
            x == (D << POINT) + phi if fits else x >> POINT + 5 == -1
        )

    positions, heads, (spans, keyspans) = config["positions"], config["heads"], tiles(config)
    q, k, v = (
        np.fromfile(folder / f"{name}.{role}", "<u2").reshape(config["slots"], positions, -1, 128) for role in "qkv"
    )
    source = np.fromfile(folder / f"{name}.sources", "<u2").reshape(heads, -1).argmax(1)
    starts = (
        np.fromfile(folder / f"{name}.layout", "<u4") if config["longest"] < positions else np.zeros(len(q) * positions)
    )
    codes = {
        site: (made(prefix + "cells"), made(prefix + "distances"))
        for site, prefix in (("score", "score_"), ("mixed", ""))
    }
    for query in rng.permutation(q.size // 128)[:150].tolist():
        slot, position, head = np.unravel_index(query, q.shape[:3])
        own = np.flatnonzero(spans == position // 32)[:, None]
        keys, places = (
            (32 * x + range(32)).ravel()
            for x in (keyspans[own], ((slot * len(spans) + own) * 32 + position % 32) * heads + head)
        )
        masked = (keys > position) | (keys < 32 * starts[query // heads // 32])
        s = VALUES[k[slot, keys, source[head]]] @ VALUES[q[slot, position, head]] << POINT + f.SITES["score"].grid
        reference = -(-max(s[~masked]) >> POINT + 3)
        sums = (reference << POINT + 3) * (~masked).astype(object) - s
        cells = list(map(EXP.code, sums, masked))
        P = np.array(
            [EXP.numbers(key, n)["size"] * EXP.E1[key] * EXP.E2[key] >> POINT + f.WEIGHT_GRID for key, n in cells],
            object,
        )
        factor, under = divmod(2**193, sum(P))
        words = factor, under, sum(P) - under - 1, reference + 2**260, sum(key < 8 for key, _ in cells) - 1
        o = P @ VALUES[v[slot, keys, source[head]]] * factor << POINT + f.SITES["mixed"].grid
        right = {
            "scores": all(same("score", i, S, *cell) for i, S, cell in zip(places, sums, cells)),
            "words": made("words")[96 * query :][:96].tobytes()
            == b"".join(x.to_bytes(4 * n, "little") for x, n in zip(words, f.WORDS["query"].values())),
            "mixed": all(same("mixed", 128 * query + i, S, *STORE.code(S)) for i, S in enumerate(o)),
            "out": made("out", "<u2")[128 * query :][:128].tolist() == [f.code_of(f.nearest(S)) for S in o],
        }
        if not all(right.values()):
            return print(name, "WRONG at", slot, position, head, right, flush=True)
    print(name, "equal", flush=True)
    return True


folder.mkdir(parents=True, exist_ok=True)
if sys.argv[1] == "write":
    write([*KINDS, *sys.argv[3:]], 2, 352, 256, 8, 3, 6, 3)
elif sys.argv[1] == "long":
    write(["ordinary", "steep", "specks", "peaks", "zero"], 1, 2400, 2400, 8, 2, 4, 4)
elif sys.argv[1] == "time":
    write(sys.argv[3:] or ["ordinary"], 12, 1024, 1024, 48, 16, 40, 5)
else:
    config = json.loads((folder / "program").open().readline())["config"]
    sys.exit(not all(Pool(12).map(check, config["stacks"])))
