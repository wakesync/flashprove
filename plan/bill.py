# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a program's proof consists of. See spec/PROTOCOL.md, section 14.

python3 -m plan.bill PROGRAM
"""

import json
import sys
from collections import Counter, defaultdict

from plan import codes
from plan.size import cell_moment


def main(path):
    header, *lines = map(json.loads, open(path))
    cards, trees, kinds = header["cards"], {}, defaultdict(Counter)
    for line in lines:
        if line["op"] in ("commit", "bitcommit"):
            trees[line["tree"]] = line
        elif line["op"] == "bitopen":  # rows and code in units of 16 bytes, like the others
            n, t = line["n"], line["t"]
            kinds["binary roots"].update(
                roots=1,
                columns=512 * (t + 2 * trees[line["tree"]]["points"]),
                paths=32e6 * cell_moment(n, line["cell"], t, 1e-6),
                rows=32,
                length=line["len"],
                t=t,
                n=n.bit_length(),
                code=32 * n // cards,
            )
        elif line["op"] == "open":
            parts = trees.get(line["tree"], line)["parts"]
            names = [piece["b"] for piece in parts[0].get("pieces", ())]
            kind = (
                "weights"
                if "keep" in line
                else (
                    parts[0]["b"].split(".")[0]
                    if not names
                    else "root A" if any("check sums" in name for name in names) else "hashed tables"
                )
            )
            n, t, rows, length = line["n"], line["t"], line["rows"], max(part["len"] for part in parts)
            used, ways = line.get("used", n), cards if "woven" in line else 1
            paths = codes.proof_bytes(codes.Code(n, t, 0, length, used), 0, cards) * ("more" not in line)
            kinds[kind].update(
                roots=1,
                columns=16 * (t + trees.get(line["tree"], {"points": 0}).get("points", 2)) * rows * cards // ways,
                paths=paths,
                rows=rows,
                length=length,
                t=t,
                n=n.bit_length() - 1,
                code=used // ways * rows * ("keep" not in line),
            )
    print(
        "| kind | roots | columns, MB | paths, MB | mean rows a card | length, M | log n | t | code a card, G |\n"
        + "|-" * 9
        + "|"
    )
    for kind, x in sorted(kinds.items(), key=lambda item: -item[1]["columns"] - item[1]["paths"]):
        k = x["roots"]
        print(
            f"| {kind} | {k} | {x['columns'] / 1e6:.2f} | {x['paths'] / 1e6:.2f} | {x['rows'] / k:.1f} | {x['length'] / k / 1e6:.2f} | "
            f"{x['n'] / k:.1f} | {x['t'] / k:.0f} | {x['code'] / 1e9:.1f} |"
        )


if __name__ == "__main__":
    main(sys.argv[1])
