# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The long provers' test options are shut under kept keys, a fit's words pass, their notes go through no link, lazy buffers have no other readers, and lines that the kernels would get wrong don't load. No card is needed.

    make build/dry && python3 tests/long/doors.py PROGRAM WEIGHTS [PROVER]    of a toy

It stops at the first door that is open, and else prints passed.
"""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.append(f"{sys.path[0]}/../..")
import own

program, weights, prover, *_ = *sys.argv[1:], Path(__file__).resolve().parents[2] / "build/dry"
prove = lambda *more: subprocess.run(
    [prover, program, "/dev/null", "--weights", weights, *more], capture_output=True, text=True, timeout=300
)
with TemporaryDirectory() as work:
    work = Path(work)
    for door in "--refused", "--soil", "--ahead", "--constants", "--from", "--say":
        done = prove(
            "--strict", "--keep", work / "keep", "--mark", "none", "--swap", "--dry", work / "dry", door, work / "x"
        )
        assert done.returncode == 2 and door in done.stderr, (door, done.returncode, done.stderr)
    for end in "", ".slow":
        fit = Path(__file__).resolve().parents[2] / "run/long/fit.py", program, weights, "--out", work / "fit"
        subprocess.run([sys.executable, *fit, *["--slow"] * bool(end)], check=True, capture_output=True)
        words = "--strict", "--keep", work / "keep", "--mark", "none", "--swap", "--dry", work / f"dry{end}"
        done = prove(*words, "--fit", f"{work}/fit{end}")
        assert done.returncode != 2, done.stderr
    low, high, tight = 0, 80, []
    for _ in range(24):  # Only a search writes its order, and that takes a room that barely holds the buffers.
        words = ["--memory", "--large", "0", "--room", str(room := (low + high) / 2)]
        prove(*words, "--order", work / "order", "--dry", work / "arena")
        if tight := [[*words, "--order"]] * (work / "order").exists():
            break
        low, high = (low, room) if json.loads((work / "arena").read_text())["arena"] <= room * 1e9 else (room, high)
    (other := work / "other").write_text("mine")
    (link := work / "link").symlink_to(other)
    for words in ["--dry"], ["--memory", "--dry"], ["--memory"], *tight:
        assert prove(*words, link).returncode and other.read_text() == "mine", words
    lines = Path(program).read_text().splitlines()
    for lazy in [json.loads(x)["out"]["b"] for x in lines if '"lazy":true' in x][:1]:
        (program := work / "program").write_text("\n".join([*lines, json.dumps(dict(op="zero", who="p", out=lazy))]))
        assert "only sum and sumcheck" in prove("--dry", work / "dry").stderr
    changes = (
        ('"op":"commit"', lambda j: [j | {"tail": j["tail"] | {"o": 2**30}}], "holds("),
        ('"op":"commit"', lambda j: [j | {"skip": j["tails"] + 1}], "least <="),
        ('"op":"gram"', lambda j: [j, j], "another's part"),
        *[('"op":"powers"', lambda j: [j | {"share": j["len"] - 1}], "% c.cards")] * ('"cards":1,' not in lines[0]),
        ('"op":"prime"', lambda j: [j | {"op": "coins"}, j | {"out": "none"}], "older prime"),
    )
    for word, change, refusal in changes:
        for i in [i for i, x in enumerate(lines) if word in x and '"keep"' not in x][:1]:
            changed = map(json.dumps, change(json.loads(lines[i])))
            (program := work / "program").write_text("\n".join([*lines[:i], *changed, *lines[i + 1 :]]))
            assert refusal in (said := prove("--dry", work / "refused").stderr), said
print("passed" + ", but this program needs no search, so --order wasn't tried" * (not tight))
