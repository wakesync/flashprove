# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Deals requests into batches for a program.

    python3 batches.py PROGRAM REQUESTS FOLDER [PROMPT]

writes FOLDER/0, FOLDER/1 and so on, in a new folder. No request waits for a later one, but later ones may fill a batch's gaps.
If the program nests, requests with the same key "chat" share their history. One chat's requests must be one client's.
A request that can't be proved still meets the safeguard, in pieces. If even that can't be, it is refused and the exit code is 1.
PROMPT has the tokens of a classifier's prompt as a JSON list. The batches then show it.
For a judge (spec/ENDS.md, section 11) REQUESTS is a batch of the program that stands in place of PROMPT, and FOLDER also gets the pairs.
"""

import json
import os
import sys
from itertools import count, takewhile
from pathlib import Path

from functions.ends import layout
from functions.ends.shape import Shape, widest
from own import loads, private, usage


class Batches(Shape):
    def take(self, waiting, prompt=None):
        """A batch, and the requests that still wait."""
        if half := self.slots // 2 * bool(self.ahead):
            batch = [r | {"number": i} for i, r in enumerate((waiting + [self.filler] * half)[:half])]
            return (
                batch
                + [
                    self.filler | {"prompt": prompt + r["prompt"], "reply": r["reply"], "number": r["number"] + half}
                    for r in batch
                ],
                waiting[half:],
            )
        sizes = self.slots, self.spans, self.extra, self.longest
        batch, left = (
            layout.batch(waiting[: self.slots * self.spans] + [self.filler] * self.slots * (self.spans == 1), *sizes),
            [],
        )
        n = len(batch)
        for r in waiting[n : 2 * n]:
            if fuller := layout.place([*batch, r], *sizes):
                batch = fuller
            else:
                left.append(r)
        return [*layout.lines(batch)], left + waiting[2 * n :]


def judge(batches, requests, folder, served):
    """Spans that are left over share one filler."""
    given = {
        r.get("number", i): batches.judged(r, served.start)
        for i, r in enumerate(map(json.loads, open(requests)))
        if not served.ahead or 2 * i < served.slots
    }
    waiting, places = [
        r | {"was": i} for i, r in [*given.items(), *[(None, batches.filler)] * (served.spans > 1)] if r
    ], {}
    for k in takewhile(lambda _: waiting, count()):
        batch, waiting = batches.take(waiting)
        places |= {r.pop("was"): [k, r["number"]] for r in batch if "was" in r}
        (folder / str(k)).write_text("".join(json.dumps(r) + "\n" for r in batch))
    (folder / "pairs").write_text(
        json.dumps([places.get(i if i in given else None) for i in range(served.slots * served.spans)])
    )


def main(program, requests, folder, prompt=None):
    batches, waiting, unproved, number, refused = Batches(program), [], set(), 0, False
    records = (x / "record/record.json" for x in Path(program).absolute().parents[1:3])
    rooms = [x.parents[1] for x in records if x.exists() and loads(x.read_text()).get("rooms")]
    most = widest(rooms[0].glob("*/proof.jsonl") if rooms else ())
    if any(folder.glob("*")):
        sys.exit(f"{folder} must be new or empty")
    folder.exists() and folder.rmdir()
    private(folder)
    if batches.judge:
        return judge(batches, requests, folder, Shape(prompt))
    for i, request in enumerate(map(loads, open(requests)), 1):
        if (pieces := batches.pieces(request, most)) != [request]:
            print(
                f"line {i} can't be proved, and",
                f"meets the safeguard in {len(pieces)} pieces" if pieces else "is REFUSED",
            )
            unproved |= {(*r["prompt"], *r["reply"]) for r in pieces}
        waiting += [
            {
                key: r.get(key)
                for key in ["prompt", "reply", "seed", "temperature"]
                + ["stops"] * ("stops" in r)
                + ["chat"] * batches.nests
            }
            for r in pieces
        ]
        refused |= not pieces
    if batches.nests:
        waiting = layout.nest(waiting, batches.longest, batches.extra)
    while waiting:
        batch, waiting = batches.take(waiting, prompt and json.loads(prompt.read_text()))
        (folder / str(number)).write_text("".join(json.dumps(r) + "\n" for r in batch))
        tokens = sum(len(r["prompt"] + r["reply"]) for r in batch if (*r["prompt"], *r["reply"]) not in unproved)
        print(f"batch {number}: {len(batch)} requests, {tokens} tokens in {batches.slots * batches.rows} positions")
        number += 1
    return refused


if __name__ == "__main__":
    if not sys.argv[3:]:
        usage(__doc__)
    os.umask(0o77)
    sys.exit(main(*map(Path, sys.argv[1:])))
