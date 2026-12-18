# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One-time proofs with the setting fixes, on made-up weights. They must fail for other angles.

python3 tests/fixes.py [thin]
"""

import shutil
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
import exact
from functions.exact.frame import pieces
from plan import first_visit
from plan.first_visit import VERIFIER, run
from statement.turns import UNIT, floats

LLAMA3 = {"kind": "llama3", "factor": 8, "low_frequency": 1, "high_frequency": 4, "original_context": 64}
FIXES = {
    "rotary": [{"base": 10000}, {"base": 500000, "scaling": LLAMA3}, {"base": 500000}],
    "query_factor": [{"slope": 0.1, "step": 48, "offset": 1}],
}


def main(thin=False):
    program, proof = (out := ROOT / "out/fixes") / "once", out / "proof"

    def plan(write):
        first_visit.fitted(program, out / "tapes", lambda env: write(thin=env["THIN"])) if thin else write()
        if thin:
            shutil.rmtree(out / "own", ignore_errors=True)
            first_visit.sealed(program, out / "tapes", out / "own", ROOT / "cpu/prove")

    def says():
        options = "--test-keys", "--keep", out / "keep", "--weights", out
        run(ROOT / "tests/commit.py", out / "setup", proof, *options)
        run(ROOT / "cpu/prove", program, proof, *options, *["--index", out / "own"] * bool(thin))
        print(
            last := run(
                VERIFIER,
                f"{program}{'.thin' * bool(thin)}",
                proof,
                "--toy",
                *(("--tapes", out / "tapes") if thin else ("--keep", out / "keep")),
                ends=(0, 1),
            ).splitlines()[-1]
        )
        return "YES" in last

    config = exact.SMALL | {"layers": 4, "ends": {"lines": 256, "at_once": 1}}
    exact.write_weights(config | {"fixes": FIXES}, out, exact.KINDS["usual"])
    exact.Exact(config, fixes=FIXES).run().finish(out / "program", setup=out / "setup")
    plan(lambda **more: exact.Once(config, fixes=FIXES, **more).run().finish(program))
    assert says()
    read = (
        lambda name: (np.fromfile(out / name, "<u2").astype(np.uint32) << 16)
        .view(np.float32)
        .reshape(64, -1, 2)
        .sum(-1)
    )
    warm = [*floats(FIXES, 64, 64, 8).values()][2][1][:, None] / 2**UNIT * (read("layer3/turn_q") > 0)
    (low := read("layer0/turn_k"))[40, 7] += 2.0 ** (np.frexp(low[40, 7])[1] - 16)  # the lowest bit of one number
    for name, x, good in (
        ("layer3/turn_q", pieces(warm, 2), True),
        ("layer3/turn_q", pieces(warm * 1.001, 2), False),
        ("layer0/turn_k", pieces(low, 2), False),
        ("layer0/turn_k", pieces(read("layer0/turn_k"), 2)[..., ::-1].copy(), True),
        ("layer1/turn_k", pieces(read("layer3/turn_k"), 2), False),
        ("layer0/turn_k", pieces(read("layer0/turn_k")[np.r_[1, 0, 2:64]], 2), False),
    ):
        kept = (out / name).read_bytes()
        x.tofile(out / name)
        assert says() == good, name
        (out / name).write_bytes(kept)


if __name__ == "__main__":
    main(*sys.argv[1:])
    print("ok")
