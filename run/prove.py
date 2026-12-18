# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One proof for the requests of one verifier, without the service.

    python3 run/prove.py SITE REQUESTS OUT [--given] [--mark DIR] [--committed DIR] [--halt]

REQUESTS has a request in tokens on each line, with its reply (spec/ENDS.md, section 1). It comes from run/reply.py. With --given other replies are proved too. Give only those that you wrote: whoever picks a reply reads logits off its score.
All must fit one batch of one length key, and fillers take the other places. If the usual layout of shared slots is too tight, all places are long, which shows that many requests are.
OUT is a new folder. OUT/verifier is check.py's FOLDER for these requests, with their bits, and is for that party alone. It has no receipt for a reply without a score that the spec lists, which that party sees, and the exit code is then 2.
Proofs are counted, checked and held back as in run/service.py, whose options these are. There is no board and no pace, seeds are taken as given, and nothing in OUT or --committed DIR is erased. Sites with a judge need the service.
"""

import argparse
import fcntl
import json
import os
import shutil
import signal
import sys
from operator import itemgetter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
import erase
from faults import Halt
from own import begun, loads, outlast, sheltered, private as closed
from run.ask import add, lines
from run.board import hashed
from run.fill import layout
from run.hall import Hall, Seats
from run.setup import MARK, links_of
from run.shift import Site, origin
from run.text import Chat

KEYS = "prompt", "reply", "seed", "temperature"


def written(r):
    return hashed("written", *itemgetter(*KEYS)(r))


def release(folder, batch, keep, name):
    shutil.copytree(o.site / "public/keep", (out := part / "verifier") / "keep", copy_function=shutil.copyfile)
    [shutil.copyfile(x, out / "keep" / x.name) for x in links_of(keep)]
    [shutil.copyfile(x, out / x.name) for x in map(folder.joinpath, ("proof", "layout", "room", "total")) if x.exists()]
    receipts, same = lines(folder / "receipts"), itemgetter(*KEYS)
    found = [receipts.pop(at.index(same(r))) if same(r) in (at := [*map(same, receipts)]) else None for r in asked]
    add(part / "verifier/receipts", filter(None, found))
    [print(f"Line {i} gets no receipt, since the spec lists no score that holds.") for i, x in enumerate(found, 1) if not x]
    [os.utime(x, (0, 0)) for x in part.rglob("*")]  # Dates would tell how long it took.


if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__)
    for name in "site", "requests", "out", "--mark", "--committed":
        parser.add_argument(name, type=lambda path, look=Path if name == "requests" else sheltered: look(path).resolve())
    [parser.add_argument(name, action="store_true") for name in ("--halt", "--given")]
    parser.error = lambda why: parser.exit(3, f"{why}\n")
    o, _ = parser.parse_args(), os.umask(0o77)
    if not (begun(o.site, new=False) / "public/ids.json").exists() or o.out.exists():
        parser.error(f"{o.site} must be committed, and {o.out} new.")
    if o.committed and any(map(o.committed.is_relative_to, (o.site, o.out))):
        parser.error("--committed takes a folder apart from SITE and OUT.")
    private, chat, hall = o.site / "private", Chat(o.site / "text"), Hall(o.site, "1")
    asked, booked = [*map(loads, o.requests.read_text().splitlines())], set()
    own = path.read_text().split() if (path := private / "written").exists() else []
    o.committed and hall.rooms[-1].shape.narrow() and parser.error("--committed takes keys that list all scores.")
    hall.judged and parser.error("Sites with a judge need the service.")
    for i, r in enumerate(asked, 1):
        if fits := hall.rooms[-1].shape.pieces(r) == [r]:
            (why := chat.refuses(r["prompt"])) and parser.error(f"Line {i}: {why}.")
        r.get("seed") == "f" * 64 and parser.error(f"Line {i}: a seed of all ones marks a piece, which the service cuts.")
        fits = fits and type(limit := r.get("limit", len(r["reply"]))) is int and hall.book(r["prompt"], limit)
        fits and len(r["prompt"] + r["reply"]) <= fits.most or parser.error(f"Line {i} is malformed, or no key takes it.")
        o.given or written(r) in own or parser.error(f"run/reply.py didn't write the reply in line {i}.")
        booked.add(fits)
    len(booked) == 1 or parser.error("Give one request or more, all for one length key.")
    [room] = booked
    waiting = [{key: r[key] for key in r.keys() & {*KEYS, "stops"}} | {"turn": 0, "room": room.name} for r in asked]
    batches, left = hall.dealt(room, waiting, 1)
    if left and room.shape.spans > 1:
        room.places = layout(room.shape, room.filler, [room.most])
        batches, left = hall.dealt(room, waiting, 1)
    left and parser.error(f"{len(left)} requests have no place in one batch.")
    try:
        for folder in {private.resolve(), origin(private)}:
            fcntl.flock(os.open(folder / "keep", os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        parser.error("A service runs on this site, or on one that shares its PRF keys.")
    (work := private / f"turn.{os.urandom(4).hex()}").mkdir(mode=0o700)
    erase.later(private, 24, work)
    part = begun(o.out) / ".part"
    [signal.signal(x, signal.default_int_handler) for x in outlast()[1:]]
    mark, shift = o.mark or Path(json.loads((private / "site.json").read_text()).get("mark", MARK)), None
    named = dict(release=release, mark=mark, committed=o.committed and closed(o.committed), strict=o.halt, room=room)
    try:
        shift = Seats(o.site, work, None, hall.rooms, **named) if room.name else Site(o.site, work, room.words, **named)
        try:
            shift.prove([(room, batches)] if room.name else batches)
        finally:
            shift.stop()
        shift.marked or [x.rename(o.out / x.name) for x in sorted(part.glob("*")) if (part / "verifier/receipts").exists()]
    except Halt as why:
        sys.exit(str(why))
    finally:
        erase.erase(part)
        shift and shift.marked or erase.erase(work)
    (o.out / "verifier/receipts").exists() or sys.exit("The batch was given up, and nothing has left.")
    print("proved:", o.out)
    sys.exit(2 * (len(lines(o.out / "verifier/receipts")) < len(asked)))
