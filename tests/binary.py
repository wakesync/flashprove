# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The instructions of spec/MACHINE.md, section 11 alone, on tables of noise.

    python3 tests/binary.py [--cards 1 2 8] [--size 1] [--rate 0.5] [--bits 110] [--run 4096] [--prover COMMAND] [--verifier COMMAND]

writes DIR/CARDS.SIZE/{program, cpu.trace, cpu.proof}, and compares a second prover's. A card has about SIZE x 0.2 MB
under the first root. The proof shows N, the masks and the last folded row, so that the verifier can test the binary equation.
"""

import argparse
import json
import random
import sys
from itertools import accumulate, pairwise
from pathlib import Path

from ops import ROOT, differences, prove, run

sys.path.insert(0, str(ROOT))
from plan import binary
from plan.program import Program, ceil_div, lay_islands, lay_slices


def program(cards, o):
    def table(shape, R):
        p.call(
            "noise",
            {"seed": p.label()},
            writes={"out": (planes := p.planes("table", shape[0] * shape[1] * shape[2], R))},
        )
        return planes, shape

    def commit(tables, folded=()):
        pieces, bits = [(planes.buffer, *shape[1:], planes.axes["row"]) for planes, shape in tables], (
            12 if o.size > 100 else 7 if o.size > 8 else 2
        )
        _, end, grain = lay_slices(512 // cards, pieces, bits, o.narrow)
        columns, nested = lay_islands(512 // cards, end, grain, folded)[1], (folded, bits, o.narrow, end, grain)
        root = p.bitcommit(
            pieces,
            binary.code(int((cards * columns + 1024) / o.rate), columns, cards, o.bits)._replace(least=o.points),
            o.block,
            nested,
        )
        roots.append(root)
        for other in opened(folded):
            root.weigh_fold(other)
        return root

    def opened(roots):
        for root in roots:
            p.work(2)
            p.bitopen(root, phi, 2)
        return roots

    def masks(n):
        used.append(n)
        return [a.slice("i", sum(used) - n, n) for a in (pool, maskw)]

    def fingerprint(*tables):
        """Each is (planes, shape, its sources as (root, planes, first, places))."""
        p.work(2)
        A = max(shape[1] for _, shape, _ in tables)
        b = [p.coinbits(a=o.run), p.coinbits(run=ceil_div(A, o.run))]
        d = p.coinbits(pair=max(t[0].axes["row"] for t in tables) // 2)
        firsts = [0, *accumulate(shape[0] * shape[2] for _, shape, _ in tables)]
        c1, c2 = p.coinbits(card=cards), p.coinbits(i=firsts[-1])
        cs = [c2.slice("i", first, end - first) for first, end in pairwise(firsts)]
        N, _ = p.bitproduct([(*t[:2], c) for t, c in zip(tables, cs)], b, d, c1)
        N = p.send(p.sum("y x", N, each=False))
        p.work(2)
        scale, on_card = p.coins(kind="ext"), p.const([1] + [0] * 7).by_card("i")
        pairs.append((binary.reduced(p, N), p.sum("bit", p.unpack(scale), on_card)))
        for (_, shape, sources), c in zip(tables, cs):
            for root, planes, *where in sources:
                root.weigh_table(planes, scale, b, c, d, shape, *where, c1=c1)

    def fold(*roots):
        p.bitfold(2, roots, *masks(54), phi)
        return roots

    p, used, pairs, roots = Program("binary", cards), [], [], []
    p.header["format"] = 4
    p.begin()
    random.seed(cards)
    pool, maskw, phi = p.random(kind="ext", i=688), p.zero(p.new("ext", "weights", i=688)), p.zero(p.new("ext", "phi"))
    x, y, z = (
        table((o.size // 32 + 2, min(21 * o.size, 1024), 4), 260),
        table((1, 8 * o.size + 17, 7), 252),
        table((8, 3, 1), 4),
    )
    p.keep(p.parities(y[0], [list(range(i, 252, 17 + 20 * (i % 13))) for i in range(74)]))
    first, second = commit([x, z, y, narrow := table((1, 4099, 3), 12), table((1, 5, 1), 384)]), commit(
        [w := table((3, 40, 1), 128)]
    )
    fingerprint(*((*t, [(first, t[0])]) for t in (x, y, z, narrow)))

    p.work(2)
    copy, sources = p.zero(p.new("planes", "copy", True, place=2 * o.size + 38, row=408)), []
    for root, (planes, _), count in (first, x, 2 * o.size + 9), (second, w, 11), (first, y, 18):
        sources.append(
            (
                root,
                planes,
                start := sum(s[3].size for s in sources),
                places := p.const(sorted(random.sample(range(planes.axes["place"]), count)), "list", place=count),
            )
        )
        p.copy(copy.slice("place", start, count).slice("row", 0, planes.axes["row"]), planes.take("place", places))
    fingerprint((copy, (2, o.size + 19, 1), sources), (*w, [(second, w[0])]))

    last = fold(second, commit([table((1, 9, 1), 36)], fold(first)))
    while len(last) > 1 or last[0].length * cards > 4096:
        last = fold(commit([], last))
    [root] = opened(last)
    p.bitend(2, root, roots, *masks(135), phi)

    pairs += [
        (p.send(p.unpack(secret)), p.unpack(weights))
        for secret, weights in [(root.folded, root.weights), (pool.share("i", cards), maskw.share("i", cards))]
    ]
    S = binary.reduced(p, binary.products(p, pairs))
    digits = p.send(p.binary(p.field("digits", bit=128, i=96), S, 0))
    p.work(0)
    p.check(p.sum(S, digits, p.const([2**i for i in range(96)]), scale=-1, add=True))
    p.check(p.sum(p.unpack(phi), digits.at(i=0), scale=-1, add=True))
    return p


def main(program=program, folder="binary", **more):
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("--cards", nargs="+", type=int, default=[1, 2, 8])
    for name, default in (
        dict(size=1, rate=0.5, bits=110, block=0, run=4096, points=3, prover="", verifier="") | more
    ).items():
        parser.add_argument("--" + name.replace("_", "-"), type=type(default), default=default)
    parser.add_argument("--dir", type=Path, default=ROOT / "build" / folder)
    parser.add_argument("--narrow", type=int, nargs="?", const=1, default=0)
    parser.add_argument("--no-cpu", action="store_true", help="keep the CPU prover's files of an earlier run")
    o, failed = parser.parse_args(), False
    for cards in o.cards:
        p, folder = program(cards, o), o.dir / f"{cards}.{o.size}"
        p.files, p.setup = {"requests": json.dumps(dict(seed="0" * 64, temperature=1, prompt=[1], reply=[3]))}, None
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "requests").write_text(p.files["requests"] + "\n")
        p.write(folder / "program")
        found = [] if o.no_cpu else prove(p, folder, str(ROOT / "cpu/prove"), "cpu", "trace", "--check")
        if o.prover and not found:
            found = prove(p, folder, o.prover, "other", "trace")
            found = found or differences(
                *(folder / f"{side}.{kind}" for kind in ("trace", "proof") for side in ("cpu", "other"))
            )
        if o.verifier and not found:
            found = run(folder, o.verifier, "--toy", "program", "cpu.proof", "--keep", "cpu.keep")
        print(f"{folder.name}:", "\n    ".join(found) or "ok", flush=True)
        failed |= bool(found)
    return failed


if __name__ == "__main__":
    sys.exit(main())
