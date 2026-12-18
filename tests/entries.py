# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact function's codes, planes, squares, copies, norms and turns against gadgets.py, on ordinary and wild sums.

    python3 tests/entries.py plan DIR [TOKENS]      with TOKENS: a layer's sizes and ordinary sums, for --profile
    build/prove DIR/program DIR/proof --weights DIR --trace DIR/trace
    python3 tests/entries.py check DIR

With --plain-rounds 1 the proof must stay the same.
"""

import json
import math
import sys
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import own

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from functions.exact import format
from functions.exact.format import SITES, code_of, nearest, value_of
from functions.exact.gadgets import EXP, POINT, power
from ops import Program
from third_party.splitmix64.mix import mix


def words(numbers, count):
    return b"".join((x % 2 ** (32 * count)).to_bytes(4 * count, "little") for x in numbers)


def checksum(data):
    w = np.frombuffer(bytes(data), "<u4")
    return f"{(w * (mix(np.arange(len(w), dtype=np.uint64)) | 1)).sum():016x}"


def laid(e, S, i=0):
    """An entry's planes and its phi."""
    code = EXP.code(S, S < 0 or i % 8 == 0) if e.cell is EXP else e.cell.code(S)
    k, D, phi = e.measure(S - e.boundary(*code))
    return e.planes(*code, k, D), phi


class Test(Program):
    def __init__(self, folder, tokens=0):
        super().__init__("entries", 1)
        self.folder, self.tokens, self.wanted = folder, tokens, {}
        self.lines[0]["config"] = format.config() | {"positions": 64, "slots": max(tokens // 64, 1)}

    def call(self, name, args, reads, writes, tag=""):
        self.op("call", name=name, args=args, bufs=reads | writes, writes=list(writes))
        self.lines[-1]["tag"] = f"{name}:{tag}"

    def given(self, data, b):
        (self.folder / b).write_bytes(bytes(data))
        self.call("fetch", {"file": b}, {}, {"out": b})
        self.call("await", {}, {}, {"out": b})
        return b

    def bf16(self, n):
        b = self.buffer("int", n, digits=15)
        self.lines[-1]["bf16"] = [133]
        return b

    def expect(self, b, what, data):
        if not self.tokens:
            self.wanted[b] = what, checksum(data())
        return b

    def some_sum(self, site, wild=0.9):
        """Wild ones have any size and length, and often lie on or near a boundary, or make phi do so."""

        def between(top, bits):
            return self.randrange(-1 << bits, 1 << bits) << POINT + top >> bits

        if site.endswith("gate") and self.random() < wild / 8:  # the smallest cells, and their neighbours
            return between(self.randrange(-146, -133), 20)
        e = SITES[site]
        top = 9 - e.first
        if self.tokens or not self.flip(wild):
            S = between(self.randint(-1, 2), 32 * e.words - (32 if site == "sums" else 4))
        else:
            size = self.choice(
                [
                    self.randint(e.grid, top),
                    self.randint(-140, -120),
                    self.randint(126, 134),
                    self.randint(-10, 9),
                    self.randint(0, 8),
                ]
            )
            S = (
                between(size, self.randint(0, self.choice([4, 12, 24, 150, 1200])))
                if self.flip(0.95)
                else self.randint(-4, 4) * 255 * power(118)
            )
            S += self.flip() * between(
                max(size - self.randint(8, self.choice([20, 130, 1200])), e.grid), self.randint(0, 20)
            )
        S = max(-power(top) + power(e.grid), min(S, power(top) - 1)) & -power(e.grid)
        return abs(S) if site == "margin" else S

    def codes(self, site, n):
        cells = {"cells": self.buffer("raw", format.cell_bytes(n))} if format.entry(site).cell.fields else {}
        return cells | (
            {"distances": self.buffer("raw", format.distance_bytes(site, n))} if format.entry(site).words else {}
        )

    def encoded(self, site, sums, n):
        """The codes of these sums, in units of 2^-POINT. Every eighth score is masked, and so are the negative ones."""

        def record(S):
            low = (S & -S).bit_length() - self.randint(1, 9) if S else self.randint(800, 1500)
            return words([low - POINT, ((S >> low).bit_length() + 35) // 32], 1) + words([S >> low], 42)

        records, codes = self.given(b"".join(map(record, sums)), self.buffer("list", 44 * len(sums))), self.codes(
            site, n
        )
        self.call("exact_encode", {"site": site}, {"in": records}, codes)
        return codes

    def tables(self, sites, codes, entries, n, slots, row, tag):
        def planes():
            rows = [
                np.array([p[name] for p, _ in all], np.int64)[:, None] >> np.arange(bits) & 1
                for site, all in zip(sites, entries)
                for name, bits in format.entry(site).fields.items()
            ]
            table = np.packbits(
                np.hstack(rows).reshape(-1, 32, width).transpose(0, 2, 1).ravel(), bitorder="little"
            ).view("<u4")
            return np.pad(table.reshape(-1, slots * width), [(0, 0), (0, -slots * width % 4)])

        def squares():
            totals = [0] * (len(firsts) * blocks + 3)
            for s in range(len(firsts)):
                for i, (_, phi) in enumerate(entries[s]):
                    totals[s * blocks + i // (32 * row) * (row // 128) + i % row // 128] += phi * (power(0) - phi)
            return words([x << 32 * (count - 1) >> 2 * POINT for x in totals], count)

        width, roles = sum(format.entry(site).width for site in sites), {
            f"{s}{role}": b for s, x in enumerate(codes) for role, b in x.items()
        }
        table = self.buffer("planes", n // (32 * slots) * (slots * width + 3 & -4))
        self.call(
            "exact_lay",
            {"sites": sites, "slots": slots},
            roles,
            {"table": self.expect(table, f"planes of {tag}", planes)},
            tag,
        )
        firsts, blocks = [{"site": site, "entries": n, "row": row} for site in sites if site in SITES], -(
            -n // (32 * row)
        ) * row // 128
        count = format.square_words(firsts[-1]["site"])
        table = self.buffer("planes", (len(firsts) * blocks + 3) * count)
        grids = {f"{s}grids": self.buffer("raw", format.grid_bytes(sites[s], blocks)) for s in range(len(firsts))}
        self.call(
            "exact_squares",
            {"words": count, "sites": firsts},
            roles,
            {"table": self.expect(table, f"squares of {tag}", squares)} | grids,
            tag,
        )
        self.squared(
            [
                dict(site=site, part="psi", row=row, distances=x["distances"], grids=b)
                for site, x, b in zip(sites, codes, grids.values())
            ],
            n,
            row,
            tag,
        )

    def squared(self, forms, n, row, tag):
        """The blocks' sum-check. A copy has one weight here."""
        dims = [n // 32, 32] if row == 128 else [n // row // 32, 32, row // 128, 128]
        bits, coins, summands = [(x - 1).bit_length() for x in dims], self.buffer("field", 999 + n // 4096), []
        self.op("work", bits=0), self.op("prime", out=(prime := self.buffer("field", 4097)), first=0)
        self.op("work", bits=0), self.op("coins", out=coins, first=0, prime=prime)
        for form in forms:
            self.call("exact_part", {}, {}, {"out": (psi := self.buffer("field", n))})
            self.lines[-1] |= {"coded": {"out": form}, "prime": prime}
            summands.append(
                {
                    "dims": [dict(n=x, at=sum(bits[d + 1 :])) for d, x in enumerate(dims)],
                    "in": [
                        dict(b=psi, s=[math.prod(dims[d + 1 :]) for d in range(len(dims))], secret=True, pow=2),
                        dict(b=coins, s=[0, 0] if row == 128 else [row // 128, 0, 1, 0]),
                    ],
                }
            )
        self.op(
            "sumcheck",
            rounds=sum(bits),
            work=0,
            summands=summands,
            masks={"b": coins},
            prime=prime,
            **{key: {"b": self.buffer("field", 999)} for key in ("maskw", "phi", "r", "coef")},
        )
        self.lines[-1]["tag"] = f"exact_rounds:{tag}"

    def site(self, sites, slots, row):
        made, run = 64 * 384, 32 * slots
        n, row = (self.tokens * row, row) if self.tokens else (made, 384)
        sums = [[self.some_sum(site, 0.9 if i % 384 > 127 else 0) for i in range(made)] for site in sites]
        codes = [self.encoded(site, x, n) for site, x in zip(sites, sums)]
        entries = [
            [laid(SITES[site], S, i) for i, S in enumerate(x) if not self.tokens] for site, x in zip(sites, sums)
        ]
        self.tables(sites, codes, entries, n, slots, row, sites[0])

        places = sorted(self.sample(range(n // run), n // run // (33 if self.tokens else 3) | 1))
        drawn, seconds = self.given(words(places, 1), self.buffer("list", len(places))), [
            site + "/second" for site in sites
        ]
        copies, entries = [self.codes(site, len(places) * run) for site in sites + seconds], [
            [x for p in places for x in all[p * run :][:run]] for all in entries
        ]
        for s, site in enumerate(sites):
            self.call(
                "exact_draw",
                {"site": site, "entries": n, "run": run},
                {"places": drawn} | {"in_" + role: b for role, b in codes[s].items()},
                copies[s] | {"second_" + role: b for role, b in copies[len(sites) + s].items()},
                site,
            )
            entries.append([(laid(SITES[site].second, phi)[0] | {"short": p["short"]}, 0) for p, phi in entries[s]])
        self.tables(sites + seconds, copies, entries, len(places) * run, slots, 128, sites[0] + "_copy")

    def norm(self, eps):
        width, tokens = 5376 if self.tokens else 264, self.tokens or 512
        tops = [(self.randrange(1, 0x7F80), self.choice([1, 1000, 0x8000])) for _ in range(510)] + [(1, 1), (0x4001, 1)]
        x = np.array(
            [
                [self.randrange(max(top - spread, 0), top) + 0x8000 * self.flip() for _ in range(width)]
                for top, spread in tops
            ],
            "<u2",
        )
        numbers, rows = [code_of(width << 133), 0, 0, 0, *eps], []
        for row in [] if self.tokens else x.tolist():
            total = sum(value_of(code) ** 2 for code in row) + (sum(map(value_of, eps)) << 133)
            r = math.isqrt((width << 562) // total)
            m = r >> (e := r.bit_length() - 14)
            low, high = (m << e) ** 2, (m + 1 << e) ** 2
            rows.append(
                dict(
                    mantissa=m - 2**13,
                    spare=2**14 - 1 - m,
                    step=1 << e,
                    costep=1 << 223 - e,
                    factor=m << e,
                    low=low,
                    high=high,
                    total=total,
                    under=(width << 562) - low * total,
                    over=high * total - (width << 562) - 1,
                    listed=m + 65536 * e,
                )
            )
        fields = format.WORDS["norm"]
        self.call(
            "exact_norm",
            {},
            {
                "in": self.given(np.resize(x, tokens * width), self.bf16(tokens * width)),
                "numbers": self.given(np.array(numbers, "<u2"), self.bf16(8)),
            },
            {
                "factor": self.expect(
                    self.buffer("list", tokens), "factors", lambda: words([row["listed"] for row in rows], 1)
                ),
                "words": self.expect(
                    self.buffer("planes", tokens * sum(fields.values())),
                    "norms",
                    lambda: b"".join(words([row[name]], count) for row in rows for name, count in fields.items()),
                ),
            },
        )

    def turn(self):
        n = self.tokens * 6144 or 64 * 256
        turn = [
            self.randrange(-65535, 65536) * self.flip(0.9)
            << (117 if self.tokens or self.flip() else self.randrange(121))
            for _ in range(64 * 128)
        ]
        pieces = np.array([[code_of(x), code_of(x - value_of(code_of(x)))] for x in turn], "<u2")
        for i in range(0, len(turn) * (not self.tokens), 5):  # pieces that lie far apart
            pieces[i, 1] = self.randrange(0x3F80) + 0x8000 * self.flip()
            turn[i] = sum(value_of(int(piece)) for piece in pieces[i])
        sums = [self.some_sum("sums", 0.4) >> 22 & -power(format.NORMED_GRID) for _ in range(64 * 256)]
        turned = [
            S * turn[at := i // 256 % 32 * 128 + (i & 126)] + sums[i ^ 1] * turn[at + 1] * (i % 2 * 2 - 1) >> 133
            for i, S in enumerate(sums)
        ]
        turned = [i // 256 * 1234567 % 2**22 * S for i, S in enumerate(turned)]  # the factors of exact_encode
        spans = [0, 1] * max(self.tokens // 64, 1)
        reads = {
            "sums": self.encoded("bare_sums", sums, n)["distances"],
            "turn": self.given(pieces, self.bf16(pieces.size)),
            "layout": self.given(words(spans, 1), self.buffer("list", len(spans))),
        }
        self.call(
            "exact_turn",
            {},
            reads,
            {
                "out": self.expect(
                    self.bf16(n), "turned values", lambda: np.array([code_of(nearest(S)) for S in turned], "<u2")
                )
            },
            "values",
        )
        self.call("exact_turn", {}, reads, codes := self.codes("turned", n), "codes")
        self.tables(["turned"], [codes], [[laid(SITES["turned"], S) for S in turned]], n, 2, 256, "turned")


if __name__ == "__main__":
    folder = Path(sys.argv[2])
    if sys.argv[1] == "plan":
        folder.mkdir(parents=True, exist_ok=True)
        test = Test(folder, *map(int, sys.argv[3:]))
        for case in [
            (["value"], 2, 1024),
            (["score"], 2, 21120),
            (["mixed"], 3, 5120),
            (["stream"], 2, 5376),
            (["margin"], 4, 4096),
            (["gate", "neuron"], 1, 8192),
            (["routed_gate", "routed_neuron"], 1, 8192),
        ]:
            test.site(*case)
        test.norm([0x3D51, 0x38B7, 0x3417, 0]), test.norm([1, 0, 0, 0]), test.turn()
        test.save(folder / "program")
        (folder / "wanted").write_text(json.dumps(test.wanted))
    else:
        found, wanted = dict(line.split()[-2:] for line in (folder / "trace").open()), json.loads(
            (folder / "wanted").read_text()
        )
        wrong = [what for b, (what, total) in wanted.items() if found.get(b) != total]
        print(f"{len(wanted) - len(wrong)} of {len(wanted)} buffers are right")
        sys.exit(", ".join(wrong) or None)
