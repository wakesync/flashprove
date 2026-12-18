# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's ranges in bf16 take and refuse what the commit programs do, on both sides of each bound, on toys.

    python3 tests/lean_ranges_bf16.py KLE free|private|states
"""

import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
import exact as toy
import reference_bf16 as made
from functions.exact.frame import pieces
from plan.first_visit import VERIFIER, run
from reference import lean, member
from reference.opening import Opening
from statement import floats, spec

u, code = 2.0**-64, lambda x: np.frombuffer(np.uint16(x).tobytes(), np.uint8)
norm = lambda name, *rows: [(name, 0, pieces(np.array([[*x, 0, 0, 0][:4] for x in own])), good) for *own, good in rows]
entry = lambda name, *rows: [(name, 0, pieces(np.array(x)), good) for x, good in rows]
codes = lambda *names: [(name, 6, code(x), good) for name in names for x, good in ((0x7F7F, 1), (0xFF80, 0), (0x7FC1, 0))]
CASES = dict(  # a file, a place in it, the bytes there, and whether that is in range
    free=norm("layer0/numbers1", ([1], [u], 1), ([255 / 256], [u], 0), ([128], [1], 1), ([128, u], [1], 0), ([9], [0], 0), ([9], [127, u], 1), ([9], [127, 2 * u], 0))
    + norm("last/numbers", ([64, 2**-9, 2**-19, 2**-29], [64, 32, 16, 15], 1), ([127, 127], [1], 0))
    + codes("layer0/rest/q", "layer1/mlp/routed_down", "embedding/lines", "last/gain")
    + [("head/lines", 2 * 128 * 511, code(0x3F80), 0), ("head/unused", 0, pieces(np.ones(512)), 0)],
    private=entry("layer0/turn_q", ([7, 7], 1), ([-7, -7], 1), ([7, 7.0625], 0), ([7, 2**-5], 1), ([1, 2.0**-100], 1), ([-7.0625, -7], 0)),
    states=entry("layer0/scan_rate", ([128, 0, 0, 0], 1), ([-128, 0, 0, 0], 1), ([128, 2**-20, 0, 0], 0), ([2**-21, 0, 0, 0], 0), ([127, 255 * 2**-8, 255 * 2**-16, 15 * 2**-20], 1))
    + norm("layer0/scan_numbers", ([128], [2**-13], 1), ([128], [255 * 2**-21], 0), ([128], [127, u], 1), ([128], [127, 2 * u], 0))
    + entry("layer0/lift", *(([x] * 32, good) for x, good in ((255 * 2.0**48, 1), (2.0**56, 0), (u, 1), (0, 1), (-1, 0))))
    + entry("layer0/bonus", ([-255 * 2.0**120] * 4, 1), ([255 * 2.0**120, 1, 2.0**-99, -(2.0**-133)], 1))
    + entry("layer0/live", ([0] * 32, 0))
    + codes("layer0/rest/scan_x_taps", "layer0/scan_skip", "layer0/bonus", "layer0/mlp/picked_up"),
)


def main(program, name, out):
    def committed():
        options = "--test-keys", "--keep", out / "keep", "--weights", out
        run(ROOT / "tests/commit.py", out / "setup", out / "proof", *options)
        run(ROOT / "cpu/prove", out / "once", out / "proof", *options)
        return "YES" in run(VERIFIER, out / "once", out / "proof", "--toy", "--keep", out / "keep", ends=(0, 1)).splitlines()[-1]

    def ranged():
        try:
            with patch("reference.bf16.want"), patch("reference.bf16_mixed.want"):
                lean.called(program, "ranges", lean.laid(out / "lean", member.member(s, Opening(out)), s)[0].with_name("member.json"), out / "lean/spec")
        except ValueError:
            return False
        return True

    (head, layers, function, settings), toy.rng = made.CASES[name], (draw := np.random.default_rng(0))
    s = spec.whole(made.HEAD.format(**head, variant=f"context = {head['context']} softmax = exact_scores") + layers)
    _, sizes, fixes = floats.of(s.families[0], True)
    c, Batch, Once = toy.SMALL | sizes | dict(everywhere=True, ends=dict(lines=512, at_once=1)) | settings, toy.Exact, toy.Once
    if function == "hybrid":
        from functions.hybrid.rules import TOY, with_kinds
        from hybrid import Hybrid as Batch, Once

        c = with_kinds(TOY | c | dict(idle=True, tenants=True))
    files, used, vacant = made.made_up(draw, c, fixes, function, toy.KINDS["usual"])
    for key, x in files.items():
        (out / key).parent.mkdir(parents=True, exist_ok=True)
        x.tofile(out / key)
    (out / "private.json").write_text(json.dumps(dict(config=dict(padding={}, vacant=vacant), ends=dict(used=used, stops=[2]))))
    Batch(c, fixes=fixes).run().finish(out / "program", setup=out / "setup")
    Once(c, fixes=fixes).run().finish(out / "once")
    wrong = 0
    for i, (key, at, x, good) in enumerate([("last/gain", 0, code(0), 1), *CASES[name]]):
        (file := np.memmap(out / key, np.uint8, "r+"))[at : at + x.nbytes] = np.frombuffer(x.tobytes(), np.uint8)
        file.flush()
        print(name, i, key, good, says := (committed(), ranged()), flush=True)
        wrong += says != (good, good)
        file[:] = np.frombuffer(files[key].tobytes(), np.uint8)
        file.flush()
    return wrong


if __name__ == "__main__":
    (ROOT / "out").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / "out") as folder:
        sys.exit(main(*sys.argv[1:], Path(folder)))
