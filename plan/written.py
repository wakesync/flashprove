# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Prints rows for a linked plan of a set of the text.

    python3 -m plan.written EMIT SET PK   those of plan/written.txt
    python3 -m plan.written PK            those of client/src/road/labelled.txt, once the plan has its labels
Sets share rows, so both lists go through sort -u.
"""

import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import check_output

from plan import thin
from plan.common import header_of, index_files, indexes
from plan.moves import kernel

*more, out = sys.argv[1:]
rooms = kernel.batches(out := Path(out))
if not more:
    names = *(Path(x, "proof") for x in rooms), "ranges", *(f"0/{x}" for x in "guard root twin link guard-link root-link".split())
    for x in (out / f"{name}.jsonl.thin" for name in names):
        print(thin.digest(x.read_bytes()), "link" if (header := header_of(x)).get("link") else "program", header["written"])
    for x in (index_files(out, x)[1] for x in indexes(out) if "link" not in x.name):
        print(thin.digest(x.read_bytes()), "index", header_of(x)["index"].partition(";")[0])
    sys.exit()
emit, name = more
ask = lambda room: check_output([emit, "labels", name, room or "proof", *kernel.words(out, room)[1:]], text=True)
for room, said in zip(rooms, ThreadPoolExecutor().map(ask, rooms)):  # 12 GB each
    said = dict(re.findall(r"(?m)^([a-z.]+) (\w{64,})", said))
    once = dict(weights="ranges", safeguard="0/guard", root="0/root", twin="0/twin") if room == rooms[0] else {}
    for kind, program in (once | {"batch": Path(room, "proof")}).items():
        print(thin.unwritten(out / f"{program}.jsonl.thin"), said[kind], said.get(f"{kind}.index", "-"), name, room or "proof" if kind == "batch" else kind)
