# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lines that the verifier puts off or runs side by side give what they give in turn: python3 tests/put_off.py DIR"""

import random
import subprocess
import sys
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import own

from ops import ROOT, Program, at

DEALINGS = (6, 60), (5, 100), (5, 120)


def program(order, n=8192, cards=8):
    """x is a transpose, and z a sum on x. The letters: z grows, x is looked at, z is laid out, z is weighed."""
    p = Program("put off", cards, closed=True)
    new = lambda *size, kind="field": {"b": p.buffer(kind, *size, public=True)}
    matrix, coins, results = new(kind="matrix")["b"], new(300), []
    zeta = new(m := sum(16 * -(-(k + 1) * (n * cards >> k) // block) for k, block in DEALINGS))
    p.op("work", bits=0)
    p.op("coins", out=coins["b"], first=0)
    p.op(
        "matrix",
        out=matrix,
        fixed=0,
        slots=n * cards,
        dealings=[dict(k=k, block=b) for k, b in DEALINGS],
        range=16,
        width=14,
    )
    p.op("eq", out=zeta, n=m, r=coins)
    for _ in range(4):
        x, z = new(n, True), new(n, True)
        p.op("zero", out=x["b"])
        p.op("zero", out=z["b"])
        p.op("transpose", matrix=matrix, zeta=zeta, places=[n * cards], block=8, out=x, constant=new(1))
        for i, step in enumerate(order):
            out = new(512, step != "w")
            if step == "z":
                p.op("sum", dims=[n], out=at(z, 0, 1), in_=[at(x, 0, 1), at(coins, i, 0)], add=True)
            elif step == "x":
                p.op("sum", dims=[512, n // 1024], out=at(out, 0, 1, 0), in_=[at(x, 0, 1, 512)])
            elif step == "l":
                p.op(
                    "sum",
                    dims=[512, n // 512, 4],
                    out=at(out, 0, 1, 0, 0),
                    in_=[at(z, 0, 1, 512, 0), at(coins, 0, 0, 0, 1)],
                )
            else:
                p.op("at", out=out, r=coins, rounds=20, summands=[{"dims": [dict(n=n, at=0)], "in": [at(z, 0, 1)]}])
            results += [(out, 1 if step == "w" else 512)] * (step != "z")
    for out, count in results:
        p.op("check", who="v", in_=out, n=count)
    return p


def values(*options):
    done = subprocess.run(
        [ROOT / "verifier/target/release/verifier", top / "program", top / "proof", "--values", *options],
        capture_output=True,
        text=True,
    )
    assert done.returncode == 4, done.stdout[-300:]
    return sorted(done.stdout.splitlines())


(top := Path(sys.argv[1])).mkdir(parents=True, exist_ok=True)
(top / "proof").write_bytes(bytes(66) + random.Random(0).randbytes(1 << 16))
for order in "zxw", "zwx", "zxl", "xlzw", "lzxw":
    program(order).save(top / "program")
    plain = values("--factored", str(2**50), "--ahead", "0")
    assert all(values(*options) == plain for options in [["--ahead", "0"]] + [[]] * 6), order
print("ok")
