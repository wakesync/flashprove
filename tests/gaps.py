# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The gap of each reply token and the bits, by a prover's own lines, for a comparison with ./fp eval --gaps.

    python3 tests/gaps.py cut PROGRAM OUT [plain]                   keeps the lines that lead to these; the plain prover wants all calls of super
    python3 tests/gaps.py ask PROGRAM OUT TEXT LENGTH ...           writes a batch: this tree's pages as replies, by the tokenizer in TEXT
    python3 tests/gaps.py draw PROGRAM OUT VOCAB [PROMPT]           the same with drawn tokens and lengths, and OUT/asked without fillers; PROMPT is a classifier's
    python3 tests/gaps.py run OUT REQUESTS PROVER [its options]     prints them for each request of this batch
    python3 tests/gaps.py same TOLD COMPUTED                        compares this with what eval printed
    python3 tests/gaps.py guard WEIGHTS OWN TAPS                    links to the weights, with a random probe and random automata
"""

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import numpy as np

sys.path[:0] = str(Path(__file__).resolve().parent.parent), str(Path(__file__).resolve().parent)
from functions.ends import model
from plan.extra import extra
from run import bits
from written import lines, put


def cut(program, out, plain=None):
    out.mkdir(parents=True, exist_ok=True)
    more = [x["bufs"][role] for x in map(json.loads, filter(re.compile('"recipe":').search, open(program))) if plain and "bufs" in x for role in x["writes"]]
    scores = [json.loads(x) for x in open(program) if re.search('"name":"(ends|far)_score"', x)]
    rows = [x["bufs"]["rows"] for x in scores]
    last = dict(op="call", who="p", name="await", args={}, bufs=dict(zip(["out", *rows], rows[:1] + rows)), writes=rows)
    put(out / "calls", [*bits.cut(program, rows + more), last]), put(out / "scores", scores)
    (words := Path(f"{program}.words")).exists() and shutil.copy(words, out / "calls.words")


def ask(program, out, text, *lengths):
    from batches import Batches
    from run.text import Chat

    shape, pages = Batches(program), sorted(Path(sys.path[0]).glob("*/*.md"))
    x = Chat(text).encode("".join(path.read_text() for path in pages))
    asked = [
        dict(prompt=[shape.start or 0, *x[999 * i :][: max(n - 300, 3)]], seed=f"{i:064x}", temperature=256 * (i % 2))
        for i, n in enumerate(map(int, lengths))
    ]
    put(out / "requests", shape.take([r | {"reply": x[: int(n) - len(r["prompt"])]} for r, n in zip(asked, lengths)])[0])


def draw(program, out, vocab, prompt=None):
    from batches import Batches

    shape, draw = Batches(program), np.random.default_rng(0)
    most = shape.most - shape.judge
    texts = [draw.integers(int(vocab), size=n).repeat(1 + i % 3)[:n].tolist() for i, n in enumerate([most - 1, most // 3, 3, most // 2 + 9] * 2)]
    seeds = [draw.bytes(32).hex() for _ in texts[1:]] + ["ff" * 32]
    asked = [
        dict(prompt=[shape.start or 0, *x[: len(x) // 2]], reply=x[len(x) // 2 :], seed=seed, temperature=[0, 256, 100][i % 3])
        for i, (x, seed) in enumerate(zip(texts, seeds))
    ]
    put(out / "requests", batch := shape.take(asked, prompt and np.fromfile(prompt, "<u4").tolist())[0])
    put(out / "asked", batch[: len(batch) // (1 + bool(prompt))])


def run(out, requests, prover, *options):
    header, *calls = lines(out / "calls")
    files = "--requests", requests, "--layout", out / "layout", "--dump", str(n := len(calls) + 1)
    subprocess.run([prover, out / "calls", out / "dump", *files, *options], check=True, stdout=sys.stderr)
    config, found = header["config"] | {"request_lines": lines(requests)}, {}
    for x in lines(out / "scores"):
        rows = np.fromfile(out / f"dump.{n}.{x['bufs']['rows'].replace('/', '_')}", np.uint8).reshape(header["cards"], -1)
        chosen, noise, best = model.by_row(x["args"], rows)
        if x["name"] == "far_score":
            own, number, t, into, _ = extra("functions.far.tokens_model").judged(x["args"], config)
            judged = [((card, 0, row), own[number[card, row]], t[card, row]) for card, row in zip(*np.nonzero(into >= 0))]
        else:
            judged = model.judged_rows(x["args"], config, len(rows))
        found |= {(id(r), t): int((best - chosen - noise)[at]) for at, r, t in judged}
    told = (out / "dump").read_bytes()[2:]
    for i, r in enumerate(config["request_lines"]):
        verdict = int.from_bytes(told[16 * r.get("number", i) :][:8], "little")
        print(json.dumps({"gaps": [found[id(r), t] for t in model.judged(r)], "verdict": verdict}))


def guard(weights, own, taps):
    (own / "safeguard").mkdir(parents=True)
    [(own / x.name).symlink_to(x.resolve()) for x in weights.iterdir() if x.name not in ("safeguard", "private.json", ".own")]
    words = weights / "safeguard/words"
    for path in weights.glob("private.json"):
        for name, x in (private := json.loads(path.read_text()))["config"]["padding"].items():
            x["file"] = os.path.relpath(whole := (weights / x["file"]).resolve(), own.resolve())
            if name == "safeguard/words":
                x["file"], words = name, whole
        (own / path.name).write_text(json.dumps(private))
    draw, (words, steps) = np.random.default_rng(0), (np.fromfile(x, np.int8) for x in (words, weights / "safeguard/steps"))
    words = words.reshape(2, int(taps) // 8 * 8 + 8, -1)
    words[:, : int(taps)], words[:, int(taps), :5] = draw.integers(-128, 128, words[:, : int(taps)].shape), 0
    words.tofile(own / "safeguard/words")
    marks = draw.choice(np.int8([0, 64, -128]), steps.size, p=[0.697, 0.003, 0.3])
    (draw.integers(64, size=steps.size, dtype=np.int8) + marks).tofile(own / "safeguard/steps")


def same(told, computed):
    due = len(lines(own)) if (own := told.with_name("asked")).exists() else None  # Fillers come last.
    pairs = [(a, b, sum(x << i for i, x in enumerate(b["bits"].values()))) for a, b in zip(lines(told)[:due], lines(computed), strict=True)]
    wrong = sum(a != dict(gaps=[min(x, 2**30) for x in b["gaps"]], verdict=own) for a, b, own in pairs)
    print(f"{wrong} of {len(pairs)} requests differ, with {sum(len(a['gaps']) for a, *_ in pairs)} tokens")
    sys.exit(wrong > 0 or not pairs)


if __name__ == "__main__":
    globals()[sys.argv[1]](*map(Path, sys.argv[2:4]), *sys.argv[4:])
