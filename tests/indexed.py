# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A batch passes the common audit only with the check of its own index, and a one-time proof of its second stack: python3 tests/indexed.py DIR."""

import json
import subprocess
import sys
from pathlib import Path

from functions.ends import once
from plan import indexer
from plan.audit import audit, together
from plan.named import tagged

out = Path(sys.argv[1])
for name, words in ("a", ["--sides", "2"]), ("b", []), ("c", ["--sides", "2", "--set", '{"block": 1024}']):
    subprocess.run([sys.executable, "tests/tick.py", out / name, "--cards", "2", *words], check=True)
    indexer.plan(out / name / "setup").write(out / name / "index")
    once.plan(out / name / "setup").write(out / name / "guard")
assert len({(out / x / "guard").read_bytes() for x in "abc"}) == 1


def said(*names):
    return together([out / x for x in names], (0, 0)).splitlines()[-1]


def changed(name, **new):
    first, body = (out / name).read_text().split("\n", 1)
    (out / "changed").write_text(json.dumps(json.loads(first) | new) + "\n" + body)


assert said("a/program", "a/index", "a/guard").startswith("together")
assert "checks the index" in said("a/program", "a/guard") and "checks the index" in said(
    "a/program", "b/index", "a/guard"
)
assert "proves the safeguard" in said("a/program", "a/index")
early = "from plan.engine import Engine as E; E.close_waiting = lambda e, old=E.close_waiting: (e.tosses and S(e.index), old(e))"
for name, change in (
    ("are free", "I.commit_signs = lambda x, old=I.commit_signs: x.signs or old(x) or S(x); I.square_signs = lambda x: 0"),
    ("are free", early + "; I.square_signs = lambda x: 0"),
    ("aren't committed", "I.commit_signs = lambda x, old=I.commit_signs: x.e.ticks_begun and old(x)"),
):  # The square joins ahead of the ticks or of the draws' end, or the sheet comes behind the first tick.
    text = f"import runpy; from plan.indexed import Index as I; S = I.square_signs; {change}; runpy.run_path('tests/tick.py', run_name='__main__')"
    subprocess.run([sys.executable, "-c", text, out / name[-4:], "--cards", "2"], check=True)
    assert f"the signs {name}" in audit(out / name[-4:] / "program")
changed("a/program", model="another")
assert "another model's" in said("changed", "a/index", "a/guard")

# Both name a check that lays a tensor elsewhere.
first, body = (out / "a/index").read_text().split("\n", 1)
body = body.replace('"first":0,', '"first":32,', 1)
frame = json.loads(first)["index"][:-64] + tagged(body.encode())
(out / "moved").write_text(json.dumps(json.loads(first) | {"index": frame}) + "\n" + body)
changed("a/program", index=frame)
assert "checks the index" in said("changed", "moved", "a/guard")

# A commitment of one row a card
frame = "taped as none; cards 8, code 131072, rows of 57344, blocks of 32, matrices [(1024, ((6, 56), (5, 96), (5, 48)), 16, 4, 15, 1, 11)]"
indexer.program(indexer.laid(frame, True), True).write(out / "small")
assert '"rows":1,' in (out / "small").read_text() and "passed" in audit(out / "small")
print("ok")
