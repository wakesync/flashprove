# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact writer: each token is the proved function's own choice, so every reply gets G = 0 (writer/README.md).

    python3 run/exact.py serve SITE [--seats N] [--rows N] [--most N]

It serves run/service.py as run/write.py does, but starts asleep. A sleep ends build/write, and the next one reads the begun replies again.
--seats counts the replies of all cards, and is otherwise what fits, or 128 where a long text stays on one card. --rows are a card's in a step: 256, or 512 if a length key has over 2,048 tokens. --most names the largest key that is served by its tokens.
"""

import argparse
import json
import os
import subprocess
import sys
import time
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from run import rooms, step
from run.setup import header
from run.text import Chat

SEATS = 1024, 128  # with one card a request, and in long rooms


def say(**words):
    print(json.dumps(words) + "\n", end="", flush=True)


def hear(running, sent):
    for line in running.stdout:
        if line[0] != "{":
            print(line, end="", file=sys.stderr, flush=True)
            say(alive=True)
        elif "begun" in (x := json.loads(line)):
            waiting.append(sent[x["number"]] | {"begun": x["begun"]})
        else:
            reply, closed = chat.cut(x["reply"])
            say(seed=sent[x["number"]]["seed"], reply=reply, stops=chat.stops, **{"ended": "closed"} if closed else {})
    if running.wait():
        os._exit(1)


def serve(words):
    running, awake = None, False
    say(did="start", seats=o.seats or SEATS[room.long])
    for r in chain(map(json.loads, sys.stdin), ["sleep"]):
        began, awake = time.time(), r == "wake" or awake and r != "sleep"
        if type(r) is dict:
            waiting.append(r | {"limit": min(r["limit"], (o.most or chat.most) - len(r["prompt"]))})
        if running and not awake:
            running = running.stdin.close() or hearing.join()
        if awake and waiting and not running:
            waiting.sort(key=lambda r: not r.get("begun"))
            running, sent = (
                subprocess.Popen(words, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1),
                [],
            )
            (hearing := Thread(target=hear, args=(running, sent))).start()
        while running and waiting:
            sent.append(waiting.pop(0))
            print(json.dumps(sent[-1]), file=running.stdin)
        if type(r) is str:
            say(did=r, seconds=round(time.time() - began, 1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("command", choices=["serve"])
    parser.add_argument("site", type=Path)
    parser.add_argument("--seats", type=int)
    parser.add_argument("--rows", type=int)
    parser.add_argument("--most", type=int)
    o = parser.parse_args()
    private, chat, waiting = o.site / "private", Chat(o.site / "text"), []
    site = json.loads((private / "site.json").read_text())
    if site["plain"] or not (ROOT / "build/write").exists():
        sys.exit("The exact writer needs GPUs (for a toy, --cards) and its build (python3 start.py build writer).")
    room = [x for x in rooms.of_site(o.site) if x.most <= (o.most or x.most)][-1]  # All have its function.
    with TemporaryDirectory(dir=private) as folder:
        step.write(room.path, cut := Path(folder, "step"), o.rows or 256 << (room.most > 2048))
        (ends := Path(folder, "ends")).write_text(json.dumps(sorted(chat.controls)))
        by_heads = (told := header(cut))["config"].get("by_heads")
        if room.long and not (by_heads or site["toy"]):  # What fits of short texts leaves no room for a long one.
            o.seats = o.seats or SEATS[1]
        seats = ["--seats", str(o.seats if by_heads else -(-o.seats // told["cards"]))] if o.seats else []
        serve(
            [
                ROOT / "build/write",
                cut,
                "-",
                "--weights",
                private / "weights",
                "--ends",
                ends,
                "--padding",
                "skip",
                *seats,
                *(["--pool", "1"] if site["toy"] else ["--strict"]),
            ]
        )
