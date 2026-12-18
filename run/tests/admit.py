# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The service starts quickly over many finished asks, and one account's long requests hold up nobody else.

PYTHONPATH=. python3 run/tests/admit.py
"""

import json
import tempfile
import time
from argparse import Namespace as Made
from collections import Counter, defaultdict, deque
from pathlib import Path

from batches import Batches
from run import fill, service
from run.hall import Hall


class Writer:
    under = set()
    seats, busy, asked, turn = 8, 0, [], bool

    def send(self, order):
        self.asked.append(order)

    def hear(self, seconds):
        while self.busy:
            self.busy -= 1
            service.written(service.open_lines[self.asked[-1 - self.busy]["seed"]], {"reply": [1], "stops": []})


def ask(name, tokens, count):
    (top / "in" / name).write_text(
        "".join(
            json.dumps(
                {
                    "text": "a" * tokens,
                    "temperature": 0,
                    "limit": 1,
                    "hand": "",
                    "mine": f"{hash((name, i)) % 2**64:064x}",
                }
            )
            + "\n"
            for i in range(count)
        )
    )


vars(shape := Batches.__new__(Batches)).update(
    cards=1, slots=16, spans=8, longest=8, extra=28, ahead=0, start=1, vocabulary=9, most=228, hottest=256
)
shape.filler = filler = {"prompt": [1, 2], "reply": [2], "seed": fill.SEED, "temperature": 0}
room, hall = type(
    "Room", (), dict(name="", shape=shape, filler=filler, most=228, places=fill.layout(shape, filler, [30] * 99))
)(), Hall.__new__(Hall)
service.shift, service.last = Made(ready=bool), Made(long=False)
sizes, hall.alike = [type("Room", (), dict(name=x, most=n, shape=shape))() for x, n in (("a", 50), ("b", 100), ("c", 200))], 200
hall.served, line = sizes, {"prompt": [1] * 40, "seed": "0" * 64, "temperature": 0}
assert (span := hall.span(line["prompt"], sizes[1])) == ("a", "b") and hall.span([1] * 50, sizes[2]) == ("b", "c")
assert [hall.seat(line | {"reply": [2] * n, "span": span}) for n in (10, 11, 60, 61)] == ["a", "b", "b", None]
hall.alike = 50
assert hall.span(line["prompt"], sizes[1]) == ("b",)
hall.rooms, hall.served, hall.counts, hall.judged, hall.alone = [room], [room], {room: 1}, False, room
with tempfile.TemporaryDirectory() as top:
    for folder in "in", "out/replies", "private":
        Path(top := Path(top), folder).mkdir(parents=True)
    vars(service).update(
        o=Made(exact=False, spool=top, hours=1, pace=0, drain=True, write=60),
        out=top / "out",
        private=top / "private",
        hall=hall,
        writer=Writer(),
        failed=Counter(),
        ids={"": ""},
        turn=0,
        chat=Made(most=228, stops=[], of=lambda line: [1] * len(line["text"]), refuses=lambda _: None),
        shares=Made(reveal_all=lambda lines: ["00"] * len(lines)),
        seen=set(),
        asks={},
        open_lines={},
        unwritten=defaultdict(deque),
        waiting=[],
        stopped=[],
        news={"asks": set(), "taken": [], "dropped": []},
    )
    for i in range(8000):
        ask(f"old-{i:016}", 1, 1)
        (top / f"out/replies/old-{i:016}").write_text('{"refused": ""}\n')
    ask(f"a-{1:016}", 220, 500), ask(f"b-{1:016}", 20, 30), ask(f"b-{2:016}", 220, 1)
    began = time.time()
    service.write(0)
    assert time.time() - began < 30 and sum(len(x["prompt"]) == 20 for x in Writer.asked[:70]) == 30
    assert len(service.waiting) < 140
    assert {r["account"] for r in hall.deal(service.waiting, True)[1]} == {"a"}
    (top / "in/.floor").write_text("20")  # Behind a door for several sites
    ask(short := f"c-{1:016}", 20, 1), ask(long := f"c-{2:016}", 21, 1)
    assert [len([*service.take(0, x)]) for x in (short, long)] == [0, 1] and "up to 20" in str(service.asks[short])
    line = {"text": "a", "temperature": 0, "limit": 1, "hand": "", "mine": "0" * 64}
    assert not service.read(json.dumps(line))[2] and service.read(json.dumps(line | {"booked": {}}))[2]
    service.chat.of = lambda _: exec("raise GeneratorExit")
    assert service.read(json.dumps(line))[2]
