# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The rule in Rust and in Lean give the same words, on made-up groups that reach all of them.

python3 tests/rule.py [lean]    The second half needs lean and leanc 4.33. If KL names Lean's programs, klv is asked too.
"""

import gzip
import json
import os
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import own

ROOT = Path(__file__).resolve().parent.parent


def request(style):
    n = random.choice(style["lengths"])
    step = random.choices([0, 4, 8, 16, 32, 64, 2816], style["weights"])[0]
    r = {
        "prompt": [random.randrange(style["prompts"])] * random.choice([1] * 30 + [1025]),
        "reply": [random.randrange(2**17) for _ in range(n)],
        "seed": "%064x" % random.randrange(style["seeds"]),
        "temperature": random.choice(style["heat"]),
        "limit": n + 5 * (random.random() < style["cut"]),
        "ending": random.choices(["finished", "cut at length", "closed", None], style["ends"])[0],
        "cut": random.random() < style["cut"],
        "state": "yes",
        "score": [
            min(n * 2816, (n + 128) * step),
            random.choices([0, min(n, 1 + n // 1024), n], style["far"])[0],
            int(random.random() > style["open"]),
        ],
    }
    if n == 1 and random.random() < 0.97:
        r["score"] = [random.choice([0, 516]), 0, 1]
    if random.random() < style["lost"]:
        r |= {"score": None, "state": random.choice(style["states"]), "reply": random.choice([[], r["reply"]])}
    return r | ({"probe": "greedy"} if random.random() < style["probes"] else {})


def case():
    pick = random.choice
    style = dict(
        lengths=pick([[70], [300, 64], [200] * 30 + [1], [64, 90, 1], [1, 2, 30, 200], [100] * 9 + [1], [1100], [63]]),
        weights=pick(
            [
                [1, 9, 9, 3, 1, 0, 0],
                [1, 30, 30, 9, 9, 2, 0],
                [0, 9, 9, 9, 9, 1, 0.1],
                [0, 5, 5, 5, 5, 5, 1],
                [0, 0, 0, 0, 1, 9, 1],
                [1, 1, 1, 1, 1, 1, 9],
                [0, 20, 20, 9, 3, 1, 0.4],
            ]
        ),
        prompts=pick([20, 60, 10**6, 10**6]),
        seeds=pick([5000, 2**256, 2**256, 2**256]),
        heat=pick([[0], [256], [0, 256], [0] * 9 + [100]]),
        ends=pick([[1, 0, 0, 0], [30, 1, 0, 0], [50, 5, 1, 0.2]]),
        cut=pick([0, 0, 0.02]),
        far=pick([[9, 1, 0], [1, 3, 1], [1, 9, 1]]),
        open=pick([0, 0, 0.05, 0.3]),
        lost=pick([0, 0, 0, 0.03]),
        states=pick([["pending"], ["missing"], ["pending", "no"]]),
        probes=pick([0, 0, 0.05]),
    )
    return {
        "salt": "%032x" % random.getrandbits(128),
        "rows": [request(style) for _ in range(pick([0, 5, 29, 30, 33, 40, 60, 110, 130]))],
    }


if __name__ == "__main__":
    random.seed(1)
    with tempfile.TemporaryDirectory() as folder:
        (cases := Path(folder, "cases")).write_text("".join(json.dumps(case()) + "\n" for _ in range(400)))
        run = lambda *words: subprocess.run(
            words, check=True, stdout=subprocess.PIPE, text=True, cwd=folder
        ).stdout.splitlines()
        said = run(ROOT / "client/target/release/road", cases)
        print(seen := Counter(word for line in said for word in {*line.split("|")}))
        assert len(seen) == 19
        for x, line in zip(map(json.loads, cases.open()), said) if "KL" in os.environ else ():
            Path(folder, "rows").write_text("".join(json.dumps(r) + "\n" for r in ({"salt": x["salt"]}, *x["rows"])))
            told = subprocess.run(
                [f"{os.environ['KL']}/klv", "rule", f"{folder}/rows"], stdout=subprocess.PIPE, text=True
            ).stdout
            assert told == f"group of {len(x['rows'])}: {line.split('|')[0]}\n", told
        with gzip.open(ROOT / "tests/rule.gz", "rt") as known, cases.open(
            "a"
        ) as file:  # made-up cases, with the words that they must get
            file.writelines(known := known.readlines())
        said = run(ROOT / "client/target/release/road", cases)
        for x, (group, _, *replies) in zip(
            map(json.loads, known), (line.split("|") for line in said[400:]), strict=True
        ):
            assert x.get("group") in (
                None,
                "incomplete+ALARM" if group.endswith("an ALARM") else re.split("[:,]", group)[0],
            ), x["name"]
            assert x.get("replies") in (None, [re.sub("^(not passed),.*", r"\1", word) for word in replies]), x["name"]
        if sys.argv[1:]:
            os.environ["LEAN_PATH"], hashed = folder, ROOT / "third_party/blake2"
            run("lean", "-R", hashed, "-o", "Blake2b.olean", "-c", "hash.c", hashed / "Blake2b.lean")
            run("lean", "-R", ROOT / "client", "-c", "rule.c", ROOT / "client/Rule.lean")
            run("leanc", "-O2", "-o", "rule", "rule.c", "hash.c")
            assert run("./rule", cases) == said
    print("ok")
