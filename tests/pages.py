# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The toy of tests/toy.py in pages (spec/HIDING.md, section 6). Its weights fill their rooms.

    python3 tests/pages.py '{"n1": [4, 3], "n2": [4, 2], "qh": [4, 3]}' [engine settings as JSON]

Each named size has [room, live]. The model's program proves, and the verifier runs the class's.
The setting "off" lists kinds that layer 1 lacks.
"""

import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
import toy
from plan import function, thin
from plan.audit import of_class
from plan.rooms import roomy
from plan.tensors import size, sizes

PAGES, FEW = ((256, 40, 8), (8, 8, 16), (384, 6, 0)), (
    (256, 8, 8),
    (8, 8, 16),
    (384, 4, 0),
)  # The kernel's rehearsal takes few.


def call(name, args, bufs, config):
    rooms, model = config["rooms"], toy.model(json.dumps({key: x for key, x in config.items() if key != "rooms"}))
    files = {w.array.buffer: w for commitment in model.F.commitments for w in commitment.values()}
    _, _, reads, _ = next(c for c in model.F.calls if c[0] == name)
    for role, w in ((role, files[a.buffer]) for role, a in reads.items() if a.buffer in files):
        axes = w.axes[bool(w.card) :]
        x = bufs[role].reshape(-1, *(rooms.get(a, a.size) for a in axes))
        bufs[role] = x[(slice(None), *(slice(a.size) for a in axes))].reshape(*bufs[role].shape[:-1], -1)
    model.passes[name](**{role: np.zeros((config["cards"], a.buffer.n), np.int64) for role, a in reads.items()} | bufs)


class Toy(toy.Toy):
    """With config["off"], layer 1 lacks its routed neurons or its attention. n2 is then a part of the neurons' chunk."""

    def switched(self, kind, step, *args):
        config, before = self.F.program.header["config"], (self.slot, self.token, self.T)
        on = kind not in config["off"] or self.name != "layer1"
        if self.F.plan:
            self.slot = self.slot.sized(
                roomy(f"{self.name}/{kind}", self.slot.size, like=roomy(f"{self.name}/{kind}/on", 1, int(on)))
            )
            self.token, self.T = (self.slot, *self.token[1:]), (self.T[0], self.slot, *self.T[2:])
        result = step(*args)
        self.slot, self.token, self.T = before
        return result

    def neurons(self, name, *args):
        return self.switched(name, super().neurons, name, *args)

    def attention(self, *args):
        return self.switched("attention", super().attention, *args)

    def table(self, name, place, slots, lanes, **fields):
        if name in ("shared", "routed"):
            place, slots = (place, slots), ()
        return super().table(name, place, slots, lanes, **fields)


toy.Toy = Toy


if __name__ == "__main__":
    asked, more = json.loads(sys.argv[1]), json.loads((sys.argv[2:] or ["{}"])[0])
    off, dry = more.pop("off", []), more.pop("dry", False)
    config = dict(
        off=off,
        cards=2,
        layers=more.pop("layers", 2),
        kernel=True,
        sizes=toy.SMALL | {key: live for key, (_, live) in asked.items()},
    )
    out = (
        ROOT
        / "out"
        / (
            "pages-"
            + "-".join(f"{key}{live}" for key, (_, live) in asked.items())
            + "".join(f"-{key}{x}" for key, x in more.items())
            + "".join(off)
        )
    )
    random, rooms = np.random.default_rng(0), {key: room for key, (room, _) in asked.items()}
    for w in (w for commitment in toy.model(json.dumps(config)).F.commitments for w in commitment.values()):
        digits = np.zeros((w.array.buffer.digits, *(rooms.get(a, a.size) for a in w.axes)), np.int8)
        digits[(0, *(slice(a.size) for a in w.axes))] = random.integers(-7, 8, [a.size for a in w.axes])
        (out / w.name).parent.mkdir(parents=True, exist_ok=True)
        digits.tofile(out / w.name)
    config |= dict(sizes=toy.SMALL | {key: roomy(key, *x) for key, x in asked.items()}, rooms=rooms)
    weights = function.Weights.__init__

    def in_rooms(*args, **options):
        plain, function.new_array = function.new_array, lambda program, kind, name, axes, digits=None: program.new(
            kind, name, axes[0].is_card, digits, i=int(size(axes[axes[0].is_card :]))
        ).reshape(**sizes(axes[axes[0].is_card :]))
        weights(*args, **options)
        function.new_array = plain

    function.Weights.__init__ = in_rooms
    table = function.Function.table
    function.Function.table = lambda F, name, place, *args, **options: table(
        F, name, place, *args, **options | ({"chunk": place[-1]} if name.endswith("/scores") else {})
    )
    F = Toy(
        config, **toy.KERNEL | dict(moves=False, rooms=True, pages=FEW if more.get("moves") else PAGES, group=64) | more
    ).F
    F.finish(out / "program", out / "setup")
    if more.get("words"):
        (out / "words").mkdir(exist_ok=True)
        shutil.copy(out / "program.words", out / "words/all")
    if dry:
        sys.exit()
    thin.compile_all(out / "program", [out], [out / "setup"])
    print(*(f"{n} x {what}" for what, n in F.program.showing.items()), sep="\n")
    print(of_class([(out / "program", F)]))
    print("class", hashlib.blake2b((out / "program.class").read_bytes(), digest_size=8).hexdigest(), flush=True)
    shutil.rmtree(out / "out", ignore_errors=True)
    if subprocess.run(
        [
            sys.executable,
            ROOT / "tests/prove.py",
            out,
            out / "out",
            ROOT / "cpu/prove",
            "--model",
            __file__,
            "--words",
            out / "program.words",
        ],
        check=False,
    ).returncode:
        sys.exit("the model's program fails")
    for once in (out / "out").glob("*.proof"):
        shutil.copy(once, out / "out/keep" / f"{once.stem}.index")
    subprocess.run(
        [
            ROOT / "verifier/target/release/verifier",
            "--toy",
            out / "program.class",
            out / "out/batch.proof",
            "--keep",
            out / "out/keep",
            "--words",
            out / "program.words",
        ]
    )
