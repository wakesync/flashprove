# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A batch's sums on the index's planes give a K zeta, as the thick verifier computes it from the listed matrix: python3 tests/reading.py DIR CARDS."""

import subprocess
import sys
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace

from plan.binary import Binary
from plan.function import running
from plan.indexed import Index, matrix_of
from plan.program import Program
from plan.tie import commit_stacks

SIZES = (1024, ((6, 56), (5, 96), (5, 48)), 16, 4, 15, 2, 11), (4096, ((6, 224), (5, 384), (5, 192)), 16, 4, 17, 2, 11)


class Open(Index):
    """All signs are 1, so that the verifier knows the matrix."""

    def matrix(self, p, x, side, signed=True):
        return super().matrix(p, x, side, False)

    def drawn_signs(self):
        p, n = self.p, self.grain // 128 + 1
        ones = p.values(p.ints("ones", 1, col=128 * n), p.zero(p.planes("none", n, 4)), 4, [0], 1)
        return ones.slice("col", 0, self.grain)

    def lay(self, p, tensors, keep=False):
        super().lay(p, tensors, keep)
        if self.changed is not None:
            p.copy(tensors[self.changed].at(row=1, col=3), p.zero(p.ints("zero", 1, i=1)).at(i=0))

    def tie(self):
        e, p = self.e, self.p
        for x in map(matrix_of, SIZES):
            zeta = self.zeta(tick := SimpleNamespace(matrix=replace(x, hashed=16), sides=1), x.m)
            t, hi = SimpleNamespace(x=x, products=[tick.zeta], ones=p.const(0)), x.slots // p.cards // self.grain
            t.card, high, t.low = e.coins(card=p.cards), e.coins(side=x.sides, hi=hi), e.coins(lo=self.grain)
            t.highs = [high.at(side=side) for side in range(x.sides)]
            for side, own in enumerate(t.highs):
                weights = p.field("K zeta", True, hi=hi, lo=self.grain)
                p.transpose(weights, self.matrix(p, x, side), zeta, [x.slots])
                e.constant(p.sum("hi", weights, t.low), t.card.by_card("card"), own, scale=-1)
            self.terms.append(t)


def said(folder, cards, changed):
    folder.mkdir(parents=True)
    e = Binary(p := Program("reading", cards))
    e.index = Open(e)
    e.index.changed = changed
    e.index.commit_signs()
    e.work()
    e.index.tie()
    e.open_all()
    setup = Program("reading setup", cards)
    setup.header |= e.index.header | {"running": running(e.settings), "safeguard": p.header["safeguard"]}
    commit_stacks(setup, e.index.makers)
    setup.write(folder / "setup"), p.write(folder / "program")
    keys = "--test-keys", "--keep", folder
    subprocess.run(["tests/commit.py", folder / "setup", folder / "unused", *keys], check=True)
    subprocess.run(["cpu/prove", folder / "program", folder / "proof", *keys], check=True)
    words = "verifier/target/release/verifier", "--toy", folder / "program", folder / "proof", *keys[1:]
    return subprocess.run(words, capture_output=True, text=True).stdout.splitlines()[-1]


out, cards = Path(sys.argv[1]), int(sys.argv[2])
assert (honest := said(out / "honest", cards, None)).startswith("YES"), honest
for changed in 0, 12:
    assert (other := said(out / str(changed), cards, changed)).startswith("NO: "), f"false accept: {other}"
    assert "check fails" in other, other
print("ok")
