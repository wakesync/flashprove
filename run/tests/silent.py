# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A writer that has work and says nothing halts the service, and an idle one doesn't: python3 run/tests/silent.py"""

import subprocess
import sys
import tempfile
from pathlib import Path
from types import SimpleNamespace

sys.path[0] = str(Path(__file__).resolve().parents[2])
from faults import Halt
from run import service

STARTS = """import sys, time
print('{"did": "start", "seats": 1}', flush=True)
for line in sys.stdin:
    time.sleep(99 if "mute" in line else 0.6)
    print('{"alive": true}\\n{"seed": "s", "reply": []}', flush=True)
"""


def halt(why):
    (top / "HALTED").write_text(why)
    raise Halt(why)


def start(program, strict=False):
    (top / "HALTED").unlink(missing_ok=True)
    service.o.halt = strict
    service.subprocess = SimpleNamespace(
        **vars(subprocess) | {"Popen": lambda _, **how: subprocess.Popen([sys.executable, "-c", program], **how)}
    )
    at.start()


def halts(step):
    try:
        step()
    except Halt:
        return (top / "HALTED").exists()


with tempfile.TemporaryDirectory() as top:
    top, got = Path(top), []
    vars(service).update(
        o=SimpleNamespace(exact=False, site=top, seats=None, mark=top, committed=None, no_sleep=True),
        **dict.fromkeys(("work", "private"), top),
        site={"toy": True},
        last=SimpleNamespace(name="", most=0, chunked=False),
        shift=SimpleNamespace(halt=halt, mark_halt=print),
        open_lines={"s": {}},
        written=lambda *x: got.append(x),
        stopped=[],
        clock={},
        SILENCE=1,
        GRACE=0.5,
    )
    (at := service.Writer()).stop(), start(STARTS), at.hear(seconds=1.5)
    for _ in range(3):  # Each reply comes in time, though all together take longer.
        at.send({}), at.send({})
        at.busy = 2
        while at.busy:
            at.hear(seconds=0.2)
    assert len(got) == 6 and not (top / "HALTED").exists()
    at.send({"mute": 1}), at.send({"prompt": "more than a pipe holds" * 9999})
    at.busy = 1
    service.open_lines["s"] |= {"sent": True, "limit": 20}
    assert not halts(lambda: at.hear(seconds=2)), "a long reply takes its time"
    assert halts(lambda: [at.hear(seconds=0.2) for _ in range(20)]) and at.running.poll() is None
    assert not at.stop() and at.running.returncode == -15
    assert halts(lambda: start("import time; time.sleep(12)", strict=True)) and at.stop(), "no signal"
    try:
        start("raise SystemExit(1)")
    except SystemExit:
        assert not at.stop() and (top / f"PROVING.{top.name}").read_text(), "a failed start keeps its log"
    (top / "batch").touch(), (top / "linked").symlink_to(top)
    for service.o.committed, stays in (top / "linked", True), (top, False):
        service.released = [("batch",)]
        assert not (service.withdraw() or service.released) and (top / "batch").exists() == stays
print("ok")
