# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Folded trees (spec/LONG.md, section 1) on tables of noise. Options as in binary.py.

    python3 tests/long/folded.py [--cards 1 2 8] [--size 40] [--trees 35] [--log-rate 2] [--t 5] [--work 2] [--prover COMMAND] [--verifier COMMAND]

SIZE counts a table's elements on each card.
"""

import sys

import binary as test
from plan import binary
from plan.chain import folded as trees_plan
from plan.chain.folded import TAIL, Trees, exponents
from plan.chain.long import Program
from plan.program import lay_islands, lay_slices

trees_plan.LATER = True


def program(cards, o):
    def commit(pieces, folded=()):
        pieces = [(b, b.n * (4 if b.kind == "g127" else 1) // 128, 1, 128) for b in pieces]
        _, end, grain = lay_slices(512 // cards, pieces, 2)
        columns = lay_islands(512 // cards, end, grain, folded)[1]
        root = p.bitcommit(
            pieces,
            binary.code(int((cards * columns + 1024) / o.rate), columns, cards, o.bits),
            0,
            (folded, 2, False, end, grain),
        )
        roots.append(root)
        for other in opened(folded):
            root.weigh_fold(other)
        return root

    def opened(roots):
        p.work(2)
        for root in roots:
            p.bitopen(root, phi, 2)
        return roots

    def masks(n):
        used.append(n)
        return [a.slice("i", sum(used) - n, n) for a in (pool, maskw)]

    def fold(root):
        p.bitfold(2, [root], *masks(54), phi)
        return root

    p, used, roots = Program("folded", cards), [], []
    p.header["format"] = 4
    p.begin()
    pool, maskw, phi = p.random(kind="ext", i=688), p.zero(p.new("ext", "weights", i=688)), p.zero(p.new("ext", "phi"))
    families = [
        Trees(p, count, size, 2 ** ((TAIL + 2 * cards * size - 1).bit_length() + o.log_rate), o.t)
        for count, size in ((o.trees, o.size), (3, o.size // 5 + 1))
    ]
    for trees in families:
        p.call("noise", {"seed": p.label()}, writes={"out": trees.tables})
        for _ in range(trees.tables.axes["tree"]):
            with p.tag(f"commit {trees.size}"):
                trees.commit()
            p.work(o.work)
            p.keep(exponents(p, p.field("t", i=3, half=2)), who="pv")
    root = commit([piece for trees in families for piece in trees.pieces()])
    p.work(2)
    for trees in families:
        trees.open()
    p.work(2)
    for trees in families:
        trees.weigh(root, phi)
    while fold(root).length * cards > 4096:
        root = commit([], [root])
    opened([root])
    p.bitend(2, root, roots, *masks(135), phi)

    pairs = [
        (p.send(p.unpack(secret)), p.unpack(weights))
        for secret, weights in [(root.folded, root.weights), (pool.share("i", cards), maskw.share("i", cards))]
    ]
    S = binary.reduced(p, binary.products(p, pairs))
    digits = p.send(p.binary(p.field("digits", bit=128, i=96), S, 0))
    p.work(0)
    p.check(p.sum(S, digits, p.const([2**i for i in range(96)]), scale=-1, add=True))
    p.check(p.sum(p.unpack(phi), digits.at(i=0), scale=-1, add=True))
    return p


if __name__ == "__main__":
    sys.exit(test.main(program, "folded", size=40, trees=35, log_rate=2, t=5, work=2))
