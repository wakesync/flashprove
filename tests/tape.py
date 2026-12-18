# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Hands over small programs without ticks, and checks their index (spec/PROTOCOL.md, section 12).

python3 tests/tape.py [CARDS]
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from plan import blind, indexer, thin
from plan.audit import audit
from plan.commitments import Sheet
from plan.equation import Summand
from plan.function import Function, axes
from plan.named import name_after
from plan.taped import compiled

cards = int(sys.argv[1]) if sys.argv[1:] and __name__ == "__main__" else 2
out, VERIFIER = ROOT / f"out/tape{cards}", ROOT / "verifier/target/release/verifier"
SETTINGS = dict(tape=f"{11 - cards.bit_length()} 3 4 6 2", weight_running=512, index_running=2**14, position_bits=6)
MODELS = [dict(rows=4, length=96, factors=2), dict(rows=3, length=160, factors=4)]
LATE = """{"op":"buf","name":"late","kind":"field","n":1,"each":false}
{"op":"send","who":"pv","tag":"","in":{"b":"late"},"n":1}
"""


class Products(Function):
    """A product of committed arrays, and the row sums of some weights."""

    def __init__(self, model, **options):
        super().__init__("test", cards, **SETTINGS | options)
        e, p = self.engine, self.program
        w = self.weights("model", {"w": ((self.card, axes(line=model["rows"])), axes(entry=model["length"]), 1)})
        self.fetch(w)
        self.wait(w)
        sheet, matrix = Sheet(p, "arrays"), w["w"].array.reshape(row=model["rows"], col=model["length"])
        factors = [p.copy(sheet.add(i=24), p.random(each=True, i=24)) for _ in range(model["factors"])]
        product, sums = p.sum(sheet.add(i=24), *factors), p.sum(sheet.add(row=model["rows"]), matrix)
        e.add_pool(sheet, 512)
        e.commit_sheet(sheet)
        on, on_row = [e.coins(each=True), e.coins(i=24)], e.coins(each=True, row=model["rows"])
        e.term(product, *on, scale=-1)
        e.term(sums, on_row, scale=-1)
        e.claim_rows(w.handle, 0, on_row, p.const([1] * model["length"], col=model["length"]))
        e.sumcheck([s := Summand(on, factors)])
        for x, coef in zip(s.secret, s.coefs):
            e.term(x, coef, s.eq_card, s.eq("i"))

    def finish(self):
        self.engine.open_weights(self.commitments[0].handle)
        self.engine.open_due_weights()
        self.engine.open_all()


def run(*command):
    return subprocess.run(command, capture_output=True, text=True)


def committed(folder, program):
    """Commits all stacks. Returns the verdicts on the batch, in both forms, and on the index."""

    def said(program, *more):
        made = run(ROOT / "cpu/prove", str(program).removesuffix(".thin"), proof, *options)
        assert not made.returncode, made.stderr
        print(line := run(VERIFIER, program, proof, "--toy", "--keep", folder / "keep", *more).stdout.splitlines()[-1])
        return line.startswith("YES")

    shutil.rmtree(folder / "keep", ignore_errors=True)
    proof, options = folder / "proof", ("--test-keys", "--keep", folder / "keep", "--weights", folder)
    subprocess.run([ROOT / "tests/commit.py", folder / "setup", proof, *options], check=True, stdout=subprocess.DEVNULL)
    indexer.plan(folder / "setup").write(folder / "index")
    assert "passed" in audit(folder / "index")
    return [
        said(program),
        said(f"{program}.thin"),
        "YES" in run(VERIFIER, folder / "index", os.devnull, "--toy", *options[1:3], "--tapes", out / "tapes").stdout,
    ]


def planned(folder, model, **settings):
    shutil.rmtree(folder, ignore_errors=True)
    (folder / "model").mkdir(parents=True)
    (F := Products(model, **settings)).finish()
    F.write(program := folder / "program")
    F.setup().write(folder / "setup")
    (folder / "model/w").write_bytes(os.urandom(cards * model["rows"] * model["length"]))
    compiled(program, tape := folder / f"tape{settings.get('common', {}).get('room', '')}", 0)
    thin.seal(program, [tape], [folder / "setup"])
    shutil.copytree(f"{tape}s", out / "tapes", dirs_exist_ok=True)
    (folder / "tapes").exists() or (folder / "tapes").symlink_to(f"{tape.name}s")
    return program, tape


if __name__ == "__main__":
    shutil.rmtree(out, ignore_errors=True)
    (first, tape), (second, other) = planned(out / "a", MODELS[0]), planned(out / "b", MODELS[1], common={"room": 1})
    assert all(committed(out / "a", first) + committed(out / "b", second))
    options = "--toy", "--keep", out / "a/keep"
    subprocess.run(
        [ROOT / "cpu/prove", first, proof := out / "proof", "--test-keys", *options[1:], "--weights", out / "a"]
    )
    assert run(VERIFIER, f"{first}.thin", proof, *options).stdout.splitlines()[-1].startswith("YES")
    wrong = run(VERIFIER, f"{first}.thin", proof, *options, "--seal", out / "b/keep/index.seal").stdout
    assert "YES" not in wrong, "false accept"
    for at in range(0, len(whole := proof.read_bytes()), len(whole) // 40):  # Side by side or in turn, lines find the same.
        (changed := out / "changed.proof").write_bytes(whole[:at] + bytes([whole[at] ^ 1]) + whole[at + 1 :])
        said = [run(VERIFIER, f"{first}.thin", changed, *options, *x).stdout for x in ((), ("--ahead", "0"), ("--values",), ("--values", "--ahead", "0"))]
        assert said[0][:3] == said[1][:3] == "NO:", "false accept"
        assert sorted(said[2].splitlines()) == sorted(said[3].splitlines())
    (late := out / "late.proof").write_bytes(proof.read_bytes() + bytes(16))
    (longer := out / "a/longer.thin").write_text(Path(f"{first}.thin").read_text() + LATE)
    name_after(longer, f"{first}.thin")  # The batch's name wouldn't cover a last message.
    assert "isn't hashed" in run(VERIFIER, longer, late, *options).stdout, "false accept"
    # Another tape in the index may pass a batch, and must fail the check of its seal.
    addresses = tape / "addresses"
    addresses.write_bytes(bytes([(whole := addresses.read_bytes())[0] ^ 1]) + whole[1:])
    assert not committed(out / "a", first)[2], "false accept"
    addresses.write_bytes(whole)

    print(blind.compare(first))
    whole = (short := Path(f"{first}.thin")).read_text().splitlines()
    at, line = next((i, json.loads(text)) for i, text in enumerate(whole) if '"points":{' in text)
    next(
        x["terms"] for s in line["summands"] for x in s["in"] if any("points" in term for term in x.get("terms", ()))
    ).pop()
    short.write_text("\n".join([*whole[:at], json.dumps(line), *whole[at + 1 :]]))
    assert "differs" in run(sys.executable, ROOT / "plan/blind.py", first).stderr
    short.unlink()
