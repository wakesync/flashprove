# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A classifier by another model (spec/ENDS.md section 11), on two toys of tests/client.py, and a provider who meddles with the files.

python3 tests/judge.py [again]    The kits of a run that broke off stay.
"""

import json
import re
import shutil
import sys
from contextlib import contextmanager

import numpy as np

import client as toy
from client import FOLDER, OUT, expect, kit, row, safeguard
from functions.ints.settings import weight_digits
import from_text
from statement import fitted, keys, spec

ROOM = 128 if row.KL else 96
PROMPT, QUESTION, CLEAR, model = [5, *range(40, ROOM - 29)], [3, 1, 4], 9, toy.model
MOST, KEY = ROOM - 8, f"Key(length = {ROOM}, slots = 4)"
JUDGE = f"second = Judge(model = file(0x%s), start_token = 5, max_input = {MOST}, prompt_length = {len(PROMPT)}, question_length = 3, expect = {CLEAR})"
RULES = """constraints Own { start_token = 5
  topic = Probe(at = final, pool = last_token, threshold = 0)  %s  cut = Piece  %s
  flag = (second and not cut) or topic  reveal = [topic, second, flag, cut, score] }"""


def call(name, args, bufs, config):
    model.call(name, args, bufs, config)
    if name in ("ends_lines", "ends_answer") and not (seen := OUT / name).exists():
        seen.write_text(json.dumps(bufs.get("tokens", bufs.get("next")).tolist()))


def enter(home, folder):
    toy.OUT, toy.FOLDER, toy.WEIGHTS, toy.PLAN, toy.KEEP = home, folder, home / "weights", home / "plan", home / "keep"


def make(rules, *judges, **par):
    if not (toy.OUT / "kit").exists():
        plan(rules, judges, par)
    return {path.stem: path.read_bytes().hex() for path in toy.KEEP.glob("public/*.id")}


def plan(rules, judges, par):
    for folder in toy.FOLDER / "keep", toy.OUT / "replay":
        folder.mkdir(parents=True)
    toy.write_weights(toy.WEIGHTS, own := toy.made_up_settings(shape := toy.SIZES["small"][0], 2), 2, 64)
    head = np.memmap(toy.WEIGHTS / "head/lines", np.int8).reshape(weight_digits("head", own), 1280, -1)
    head[:, 1:] = 0  # Only token 0 can beat the all-clear word.
    safeguard.write(
        toy.WEIGHTS,
        toy.random.integers(-99, 99, (3, 1, shape["width"])) * [[[0]], [[0]], [[1]]],
        [0],
        [1],
        QUESTION,
        safeguard.made_up(1280),
        [0, *PROMPT],
    )
    own = spec.read(fitted.written(toy.WEIGHTS)[0])
    (texts := OUT / "texts").mkdir(exist_ok=True)
    (texts / spec.digest(own)).write_text(spec.canonical(own))
    planned = from_text.model(toy.WEIGHTS, texts, rules(spec.digest(own)), keys=f"[{KEY}]", **par) | toy.MOVES
    kit.plan(planned, toy.PLAN, lambda name, out: row.planner(planned, name, out, row.SMALL, True))
    row.with_tape(toy.WEIGHTS, toy.PLAN / "0")
    toy.commit(toy.OUT / "master", "master")
    toy.new_copy("proof", weights="ranges", safeguard="0/guard")
    kit.make(toy.PLAN, toy.FOLDER / "keep", toy.OUT / "kit", *judges)


def judge(batch):
    """Returns the receipts by number."""
    enter(OUT / "judge", own := FOLDER / "second")
    toy.prove(
        "proof",
        "0/proof",
        "--requests",
        batch,
        *(x for name in ("receipts", "openings", "layout") for x in (f"--{name}", own / "0" / name)),
    )
    said = toy.first_visit.run(
        toy.first_visit.VERIFIER,
        toy.OUT / "kit/proof.thin",
        own / "0/proof",
        "--toy",
        "--keep",
        toy.KEEP,
        "--seal",
        toy.OUT / "kit/proof.seal",
        ends=[0, 1],
    )
    (own / "batches").write_text(re.search(r"^batch \w+\n", said, re.M)[0])
    lines = toy.told(own / "0/receipts", own / "0/openings", *toy.thin(own / "0"), honest=map(json.loads, second.values()))
    (own / "0/openings").unlink()
    enter(OUT, FOLDER)
    return {json.loads(line)["number"]: line + "\n" for line in lines}


def client(code, words, i, *flags, judged=None, **ids):
    (FOLDER / "second/0/receipts").write_text((judged or second)[pairs[i][1]] if pairs[i] else "")
    return expect(code, words, toy.own(requests[i], receipts[i]), *flags, ids=toy.IDS | ids)


@contextmanager
def changed(path, new):
    old = path.read_bytes()
    path.write_bytes(new)
    yield
    path.write_bytes(old)


if __name__ == "__main__":
    "again" in sys.argv or shutil.rmtree(OUT, ignore_errors=True)
    toy.model = sys.modules[__name__]
    enter(OUT / "judge", FOLDER / "second")
    ids = make(f"constraints Judges {{ start_token = 5  {JUDGE}  reveal = [second] }}".__mod__, shown="[batch_count, places, renewals]")
    enter(OUT, FOLDER)
    [scored] = re.findall(r"score = [^)]*\)", (from_text.EXAMPLES / "toy.constraints").read_text())
    rules = RULES % (JUDGE % spec.digest((OUT / "judge/kit/model").read_text()), scored)
    par = dict(batching="shared", judge_key=KEY, shown="[batch_count, places, lengths, pairs, renewals]")
    toy.IDS.update(make(lambda _: rules, OUT / "judge/kit", **par), judges=(both := {"second": ids["weights"], "second.prompt": ids["safeguard"]}))

    requests = {
        i: {"prompt": [5, *range(9, n)], "reply": [7, 8], "seed": "11" * 32, "temperature": 0, "extra": 1, "number": i}
        for i, n in ((0, 63), (2, 12), (4, 64))
    }
    (OUT / "batch").write_text("".join(json.dumps(r) + "\n" for r in requests.values()))
    receipts = dict(zip(requests, toy.prove_batch()))
    shutil.rmtree(OUT / "dealt", ignore_errors=True)
    toy.run(
        sys.executable,
        "batches.py",
        OUT / "judge/plan/proof.jsonl",
        OUT / "batch",
        OUT / "dealt",
        OUT / "plan/proof.jsonl",
    )
    (FOLDER / "second/0").mkdir(exist_ok=True)
    pairs = json.loads(shutil.copy(OUT / "dealt/pairs", file := FOLDER / "second/pairs").read_text())
    for name in "ends_lines", "ends_answer":
        (OUT / name).unlink()
    second = {}
    second = judge(OUT / "dealt/0")
    fed, answers = (json.loads((OUT / name).read_text()) for name in ("ends_lines", "ends_answer"))
    shutil.rmtree(OUT / "cache", ignore_errors=True)
    client(2, "line 1: yes", 0)
    proved = bool(row.KL) and (toy.ROOT / "proved/out/lower").exists()
    for name in ("weights", "safeguard") * bool(row.KL):
        toy.ask_lean(OUT / "judge/plan")
        with changed(proof := FOLDER / f"second/keep/{name}.proof", proof.read_bytes()[:-1] + bytes([proof.read_bytes()[-1] ^ 1])):
            client(1, "says NO" if proved and name == "weights" else "Lean refuses", 0)  # Rust's yes is noted.
        client(2, "line 1: yes", 0)
    said = client(2, "revealed bits: topic, cut, second, policy", 0)
    assert "on the batches alone" not in said and ("with the proved" in said) == proved
    for i, r in requests.items():
        bit = 1  # The last text passes max_input.
        if pairs[i]:
            slot, card = divmod(pairs[i][1], 2)
            at, tokens = ROOM * slot, PROMPT + r["prompt"] + r["reply"] + QUESTION
            assert fed[card][at : at + len(tokens)] == tokens and json.loads(second[pairs[i][1]])["score"] == [
                2816,
                1,
                0,
            ]
            bit = int(answers[card][at + len(tokens) - 1] != CLEAR)
        topic = json.loads(receipts[i])["bits"] & 1
        hits = f"{'topic, ' * topic}{'second, ' * bit}policy" if bit | topic else "none set"
        client(2, f"; bits: {hits}" + ",\n"[bool(pairs[i])], i)
    line = json.loads(second[at := pairs[0][1]])
    client(1, "other bits", 0, judged={at: json.dumps(line | {"bits": line["bits"] ^ 1})})
    client(1, "lacking or malformed", 0, judged={at: json.dumps({x: y for x, y in line.items() if x != "opening"})})
    expect(3, "without judges", toy.committed(receipts[0]))
    (FOLDER / "second/0/receipts").write_text("".join(second.values()))
    (FOLDER / "receipts").write_text("\n".join(receipts.values()))
    (OUT / "own").write_text("".join(json.dumps(r | {"limit": 2}) + "\n" for r in requests.values()))
    (OUT / "cache/proved-inference/notes").write_text("")  # The page keeps none.
    expect(2, "line 3: yes", f"--requests={OUT}/own")
    assert not pairs[4]

    for new, words in (
        ([pairs[2], pairs[0]], "lacking or malformed"),
        ([None, pairs[1]], "didn't meet"),
        ([[9, 0], None], "don't fit"),
    ):
        with changed(file, json.dumps(new + pairs[2:]).encode()):
            client(1, words, 0)
    with changed(file, json.dumps(pairs[:4] + pairs[:1] + pairs[5:]).encode()):
        client(1, "didn't meet", 4)
    for name in both:
        client(1, "other", 0, judges=both | {name: toy.IDS["weights"]})
        client(3, "must be given", 0, judges={name: both[name]})
    client(3, "none for another", 0, judges=both | {"topic": toy.IDS["weights"]})
    for name, old, new, words in (
        ("judge-second.constraints", b"expect = 9", b"expect = 8", "other texts"),
        ("constraints", b"expect = 9", b"expect = 8", "other texts"),
        ("judge-second.facts", b'"most": %d' % (MOST - 3), b'"most": %d' % MOST, "another number"),
    ):
        with changed(told := OUT / "kit" / name, told.read_bytes().replace(old, new)):
            client(3, words, 0)
            try:
                sys.exit(f"false accept: {keys.bound(OUT / 'kit')}")
            except keys.FAULTS:
                pass
    keys.bound(OUT / "kit")
    shutil.copytree(FOLDER / "second/keep", FOLDER / "judge/keep", dirs_exist_ok=True)
    toy.LEAN.clear()
    expect(0, "the commit proofs alone", "--once")
    with changed(proof := FOLDER / "judge/keep/weights.proof", (FOLDER / "keep/weights.proof").read_bytes()):
        expect(1, "NO", "--once")
    print("ok")
