# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Exact rules on a toy: products of bf16 numbers of any size, with a carried tensor, a part and both kinds of weights.

python3 tests/late.py [--cards N] [--balance] [--check] [--largest] [--kernel] [--quick]
"""

import argparse
import subprocess
import sys
from fractions import Fraction
from functools import cache
from pathlib import Path

import numpy as np

sys.path.insert(0, str(ROOT := Path(__file__).resolve().parent.parent))
from plan.check import check
from plan.function import Function, axes

POWERS = [Fraction(2) ** e for e in (-133, -70, -8, 0, 65, 120)]
token, chunk, slot, lane, output = axes(token=16, chunk=2, slot=2, lane=32, output=8)


class Toy:
    def __init__(self, cards, largest, kernel=False, **settings):
        settings = dict(moves="plans", few_roots=True, sides=2) | settings if kernel else settings
        F = self.F = Function(
            "late",
            cards,
            True,
            dict(cards=cards, largest=largest),
            exact=True,
            limbs=4,
            weight_running=2**15 - 1024,
            **settings,
        )
        D, fields = (chunk, slot, lane), dict(mantissa=8, power=len(POWERS))
        w = F.weights("w", {"first": (output, D, "bf16"), "second": (output, D, "bf16")})
        ints = F.weights("w+ints", {"small": (output, D, 1)})
        self.x, y = (
            F.table(name, (token, chunk), slot, lane, fields, chunk, hashed=name == "x" or kernel) for name in "xy"
        )
        sums = [
            F.table(key, (token, output), (), lane, dict(words=20), output, hashed=True) for key in ("first", "second")
        ]

        power = F.stored("power", sum(y.power[i] * c for i, c in enumerate(POWERS)), y.axes, "late")
        power.make = lambda: F.program.call("power", {}, {"y": y.planes}, {"out": power.array})
        value = F.stored("value", (y.mantissa - 128) * power, y.axes, "bf16")
        value.carried = True
        (F.exact if kernel else y.exact_rules.append)(
            same := (y.number(range(y.width)) - self.x.number(range(y.width))) * Fraction(-3, 2**3000)
        )
        y.on_copy = None if kernel else lambda copy: copy.exact_rules.append(copy.restrict(same, y.place))
        for t in sums:
            number = (
                sum(t.words[i] * 2 ** (32 * i) for i in range(20)) * F.public(lane, [2**i for i in range(32)])
            ).sum(lane)
            F.exact(number / 2**266 - 2**300 - (value * w[t.name]).sum(D) - (value * ints["small"]).sum(D))

        F.fetch(w, ints)
        F.wait(w, ints)
        F.call("pass", {}, w | ints, dict(x=self.x, y=y, value=value, first_sums=sums[0], second_sums=sums[1]))
        F.tick(sums[0], hash=[self.x, *sums, *[y] * kernel])
        F.tick(sums[1], open=[w, ints])
        F.tick()
        F.tick(y)


@cache
def table(**config):
    return Toy(**config, plan=False).x


def call(name, args, bufs, config):
    t, random = table(**config), np.random.default_rng(1)
    if name == "power":
        q = bufs["prime"][0, 4096]
        residues = {1 << i: c.numerator * pow(c.denominator, -1, q) % q for i, c in enumerate(POWERS)}
        bufs["out"].flat = [residues[hot] for hot in t.unpack(bufs["y"])["power"].flat]
        return
    shape = config["cards"] * token.size, 128
    mantissa, e = (
        np.full(shape, n - 1) if config["largest"] else random.integers(0, n, shape) for n in (256, len(POWERS))
    )
    bufs["x"][:] = bufs["y"][:] = t.pack(dict(mantissa=mantissa, power=1 << e))
    bufs["value"].flat = value = (mantissa - 128).astype(object) * np.array(POWERS)[e]
    for key in "first", "second":
        sums = value @ (bufs[key] + bufs["small"].astype(object)).reshape(-1, 128).T
        bufs[key + "_sums"].flat = [
            int((x + 2**300) * 2**266) >> 32 * i & 2**32 - 1 for x in sums.flat for i in range(20)
        ]


def write_weights(out, largest):
    n, random = 128 * output.size, np.random.default_rng(0)
    (out / "w").mkdir(parents=True, exist_ok=True)
    for key, most in ("first", 0x7F7F), ("second", 0xFF7F):
        words = np.full(n, most) if largest else random.integers(0, 0x7F80, n) + 0x8000 * random.integers(0, 2, n)
        words.astype(np.uint16).tofile(out / "w" / key)
    random.integers(-128, 128, n, np.int8).tofile(out / "w/small")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cards", type=int, default=2)
    for flag in "balance", "check", "largest", "kernel", "quick":
        parser.add_argument(f"--{flag}", action="store_true")
    options = vars(parser.parse_args())
    options |= dict(weight_rate_bits=1, weight_cosets=2, position_bits=4) if options.pop("quick") else {}
    write_weights(out := ROOT / f"out/late{options['cards']}{'-largest' * options['largest']}", options["largest"])
    if options.pop("check"):
        sys.exit(not check(Toy(**options, plan=False).F, call, out))
    F = Toy(**options).F
    F.finish(out / "program", setup=out / "setup")
    print(F.report(), flush=True)
    subprocess.run(
        [sys.executable, ROOT / "tests/prove.py", out, out / "out", ROOT / "cpu/prove", "--model", __file__], check=True
    )


if __name__ == "__main__":
    main()
