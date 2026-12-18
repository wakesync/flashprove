# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Weights in tiles, on the CPU: unlike models prove products of their weights, and one program checks them all.

    python3 tests/tiled.py [CARDS [pieces]]

With "pieces", a range is shown on the two pieces of a tensor, which is slow.
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from functions.ints.settings import save
from plan import once as plain
from plan.classed import LOW, Classed
from plan.function import Function, axes
from plan.rooms import alive, roomy
from plan.tensors import size

cards = int(sys.argv[1]) if sys.argv[1:] else 2
ROOMS = dict(expert=(4, 2), neuron=(6, 4), width=(7, 4), other=(1, 1))  # with the usual size
K = int(os.environ.get("SCALE", 1))  # 16 gives places of full width.
TILES, SQUARES, plain.SMALL, plain.AT_ONCE = ((3, 31), (2, 9)), 336 * K * 70**2, 64, 2**15 * K * K


def shapes(F, live):
    expert, n0, d0, other = axes(**{key: roomy(key, room, live[key], usual) for key, (room, usual) in ROOMS.items()})
    n1, d1, three, owner = *axes(n1=8 * K, d1=16 * K, three=3), F.another_card("owner")
    N, D = (n0, n1), (d0, d1)
    return {
        "up": ((owner, expert, N), (three, D), 1),
        "down": ((owner, expert, D), N, 2),
        "plain": (N, D, 1),
        "spare": ((other, N), D, 1),
        "gain": ((), D, 3),
        "few": (other, n0, 1),
        "bias": (other, D, 2),
        "wide": (N, D, 3),
        "loose": (N, D, 3),
    }


def function(live, **options):
    F = Function(
        "tiled",
        cards,
        rooms=True,
        **{"tiled": True} | options,
        weight_running=2**11 * K * K * cards,
        running_width=32 * K,
        words=2**14 * K << (K > 1),
    )
    on = shapes(F, live)
    return F, [F.weights(f"tree{i}", on, tiles=TILES) for i in range(2)]


def close(F, w):
    F.join([], F.take_rules({w}), [w], [])
    F.closed.add(w)
    F.engine.flush()


def batch(live, **options):
    F, trees = function(live, **options)
    for w in trees:
        F.fetch(w)
        F.wait(w)
        (owner, expert, *N, three, d0, d1), other = w["up"].axes, w["few"].axes[-2]
        scale = F.told(f"{w}/scale", N[0], range(N[0].size), 8)
        inner = (F.coins(three) * w["up"] * w["gain"]).sum(three, d0, d1) * scale + (
            (w["plain"] + w["wide"] - w["loose"]) * F.coins(d1)
        ).sum(d0, d1)
        a = (
            (inner * w["down"] * F.coins(expert)).sum(expert, N)
            + (w["spare"] * w["few"]).sum(other, N)
            + w["bias"].sum(other)
        )
        F.tell((a * F.coins(d0)).sum(d0, d1, *w["gain"].rows).at({owner: F.card}), F.masks(F.card))
        close(F, w)
    on = {key: [[key, room, None, 0]] for key, (room, _) in ROOMS.items()}  # Only the one-time proof reads these words.
    pages = (
        [e + 4 * n for e in range(live["expert"]) for n in range(live["neuron"])]
        + [32 + d for d in range(live["width"] * live["other"])]
        + [40] * 32
    )
    for name, limits in dict(fixed=(5, 5), either=(-3, -2), long=(-3, 2**20), longer=(-3, 2**20)).items():
        F.program.told.add(name, limits * 2, limits)
    F.program.told.add("pages", [x >> b & 1 == side for x in pages[:32] for b in range(6) for side in (0, 1)], (0, 1))
    F.program.told.at["pages"] += (
        [
            6,
            [0, [[4, 0, on["expert"]], [6, 2, on["neuron"]]], []],
            [32, [[7, 0, on["width"]]], on["other"]],
            [40, [], []],
        ],
    )
    if F.tie_words() not in F.closed:
        close(F, F.words)
    return F


def once(live, out, **options):
    F, trees = function(live, once=True, words_of=out / "program", **options)
    facts = Classed(F)
    for w in trees:
        F.fetch(w)
        F.wait(w)
        for key, most in dict(up=99, down=200, plain=99, spare=127, bias=200, gain=10**6, loose=10**5).items():
            facts.within(w[key], -most, most)
        facts.within(w["few"], 1, 99)
        scale = facts.secret(F.told(f"{w}/scale", w["few"].columns, range(6), 8))
        facts.room(55 - (scale * scale).sum(w["few"].columns), 55)
        facts.within(w["wide"], LOW[0] - 2**17, LOW[-1] + 2**17 - (len(sys.argv) < 3))
        facts.room(SQUARES - (w["up"] * w["up"]).sum(w["up"].columns), SQUARES)
        facts.room(SQUARES - (w["spare"] * w["spare"]).sum(w["spare"].columns), SQUARES)
    facts.holds(facts.mask(w["gain"].axes[0].size, every := axes(every=7)).at({every: 0}) - 1)
    facts.prove()
    F.finish(out / "once")
    assert "audit passed" in (report := F.report()), report[-300:]
    assert not F.program.showing, F.program.showing


def prove(out, *programs):
    (out / "keep/master").mkdir(parents=True, exist_ok=True)
    for program, keep in ("setup", "keep/master"), ("setup", "keep"), *((name, "keep") for name in programs):
        subprocess.run(
            [
                os.environ.get("PROVER", ROOT / "cpu/prove"),
                out / program,
                out / f"{program}.proof",
                "--test-keys",
                "--keep",
                out / keep,
                "--weights",
                out,
                "--words",
                out / "words/all",
            ],
            check=True,
        )


def changed(out, name, change):
    """Whether the batch and the one-time proof pass, once some words or weights are changed."""
    kept, at = (path := out / name if (out / name).exists() else out / "words/all").read_bytes(), json.loads(
        (out / "once.names").read_text()
    )
    change(x := np.frombuffer(kept, np.int8).copy(), *at.get(name, ())[:2])
    x.tofile(path)
    prove(out, "once", "program")
    verdicts = accepted(out, out, "program"), accepted(out, out, "once")
    path.write_bytes(kept)
    return verdicts


def prepared(live):
    out = ROOT / f"out/tiled{cards}-{'-'.join(map(str, live.values()))}"
    F, random = batch(live), np.random.default_rng(0)
    for w in (w for tree in F.commitments[:-1] for w in tree.values()):
        save(
            out / w.name,
            random.integers(1 if "few" in w.name else -99, 99, alive(size(w.axes)))
            * 999 ** (w.array.buffer.digits // 3),
            w.array.buffer.digits,
        )
    F.finish(setup=out / "setup")
    F.program.write(out / "program")
    assert not F.program.showing, F.program.showing
    (out / "words").mkdir(exist_ok=True)
    once(live, out)
    for name in "words/all", "program.words":
        shutil.copy(out / "once.words", out / name)
    prove(out, "once", "program")
    return out


def accepted(out, other, program, words=None):
    return not subprocess.call(
        [
            ROOT / "verifier/target/release/verifier",
            "--toy",
            other / f"{program}.class",
            out / f"{program}.proof",
            "--keep",
            out / "keep",
            "--words",
            (words or out) / "words/all",
        ]
    )


def put(i, value):
    return lambda x, first=0, n=0: x.__setitem__(first + i, value)


def twice(x, first, n):
    """The first blank tile gets the label of the one before it."""
    count = TILES[1][1] * 64 * K >> TILES[1][0]
    blank = x[first : first + n].reshape(-1, count).sum(0).argmin()
    rows = x[first : first + n + 10 * count].reshape(-1, count)
    rows[:, blank] = rows[:, blank - 1]


if __name__ == "__main__":
    folders = [prepared(dict(zip(ROOMS, live))) for live in [(3, 3, 5, 0), (2, 4, 4, 1), (1, 6, 7, 1), (4, 1, 1, 0)]]
    assert len({(out / name).read_bytes() for out in folders for name in ("program.class", "once.class")}) == 2
    for out, other in zip(folders, folders[1:] + folders):
        assert (
            accepted(out, other, "program")
            and accepted(out, other, "once")
            and not accepted(out, out, "program", other)
        )
    outside = [
        ("tree0/up", put(5, 100)),
        ("tree1/wide", put(-1, 3)),
        ("tree1/loose", put(-1, 2)),
        ("tree0/scale", put(5, 9)),
    ]
    for name, change in outside + [("tree0/tiles2/tensor", twice)] * (cards == 2):
        assert changed(folders[0], name, change) == (True, False), name
    for name, change in (
        ("mask/width", put(6, 1)),
        ("mask/other", put(0, 1)),
        ("mask/expert", put(0, 2)),
        ("tree0/tiles3/number", put(0, 0)),
    ):
        assert not changed(folders[0], name, change)[1], ("false accept", name)
    print("ok")
