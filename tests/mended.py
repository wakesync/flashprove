# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""faults.py and erase.py behind a stand-in for the prover, which fails as a list says: python3 tests/mended.py"""

import json
import os
import random
import shutil
import struct
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import erase
from faults import H, STOPPED, Halt, Shift, records, vouch, waits
from run import keeps


def prover(top, program, proof="", _="", keep="", *words):
    """A fault is "refused", "masks" (valid, but not the honest bytes), "drop" or an exit code. With a file "broken" the first card loses masks."""
    top, keep, number = Path(top), Path(keep), 0
    if program == "--test-cards":
        sys.exit((top / "seen").exists())
    if program in ("setup", "link"):
        (keep / "public").mkdir(exist_ok=True)
        (keep / "key").exists() or (keep / "key").write_bytes(os.urandom(32) + bytes(72))
        return not Path(proof).write_text(H(9, b"link").hex() if "--shift" in words else "link")
    assert words.count("--patience") == 1
    assert "--fit" not in words or words[words.index("--fit") + 1].endswith(".slow") == ("--no-wait" in words)
    for line in sys.stdin:
        if line == "sleep\n":
            print("asleep", flush=True)
            continue
        first, *rest = (top / "faults").read_text().split() or "-"
        (top / "faults").write_text(" ".join(rest))
        text = (path := Path(proof.replace("%", str(number)))).with_name("requests").read_text()
        with open(top / "tried", "a") as file:
            print(text, line[:64], file=file)
        first = "8" if text[:4] == "long" and "--no-wait" not in words else "4" if text == "hard" else first
        if first == "break":
            (top / "broken").touch()
        if first == "kill":
            os.kill(os.getpid(), 9)
        if first.isdigit():
            sys.exit(int(first))
        if first == "drop":
            print(f"batch {number}\ndropped {path}", flush=True)
            number += 1
            continue
        if (top / "broken").exists():
            first = "masks " + " ".join(words[words.index("--batches") :])
        made, key = f"{first} {line[:64]} {keep.name} {text}", (keep / "key").read_bytes()
        if "trial" not in line:
            assert key[96] < 20 and line[:64] not in (top / "seeds").read_text()
            (top / "seeds").write_text((top / "seeds").read_text() + line)
            (keep / "key").write_bytes(key[:96] + bytes([key[96] + 1]) + key[97:])
        path.write_text(H(9, made.encode()).hex() if "trial" in line else made)
        print(f"batch {number}\nwrote {path}", flush=True)
        number += 1


class Stand(Shift):
    files, links, known = ["requests"], {"weights": "link"}, b"known"
    count, requests, linked = lambda self: None, lambda self, text: text.encode(), lambda *_: True

    def __init__(self, faults, top=None, words=(), **more):
        self.top, self.out = top or Path(tempfile.mkdtemp(dir=room)), {}
        self.prover = [sys.executable, __file__, self.top]
        if not top:
            (self.top / "keep/master").mkdir(parents=True)
            for folder in "keep", "keep/master":
                (self.top / folder / "key").write_bytes(os.urandom(32) + bytes(72))
            (self.top / "program").write_text('{}\n{"op": "open", "keep": "", "stack": "weights", "tails": 36, "t": 1}\n')
        (self.top / "faults").write_text(""), (self.top / "seeds").touch()
        super().__init__(
            self.top,
            Path(tempfile.mkdtemp(dir=self.top)),
            self.top / "keep",
            self.top / "program",
            words,
            self.top / "mark",
            **more,
        )
        top or self.walk(self.first)
        (self.top / "faults").write_text(faults), (self.top / "tried").write_text("")

    def command(self, name, proof, keep):
        return [*self.prover, name, proof, "--keep", keep]

    def judge(self, folder, text, keep):
        if text == vars(self).get("unread"):
            raise Halt("no verdict")
        return not (folder / "proof").read_text().startswith("refused"), ""

    def release(self, folder, text, keep, said):
        assert text not in self.out
        self.out[text] = (folder / "proof").read_text().split()

    def turn_on(self, texts, left=False):
        """What left honestly, what left without its masks, what was given up, and whether it halted."""
        halted, lost = False, []
        try:
            for at in range(0, len(texts), step := 7 if self.words else 99):
                self.prove(texts[at : at + step])
                lost += self.settle()
            while self.owes():
                self.prove()
                lost += self.settle()
        except Halt:
            halted, texts = (self.top / "HALTED").exists(), texts[: at + step]
        self.stop()
        lost = {text for text, _ in lost + self.settle() + vars(self).get("refused", [])}
        assert sorted([*self.out, *lost]) == sorted(texts) and (
            left or not [*self.top.rglob("proof"), *self.top.rglob("requests")]
        ), (self.out, lost)
        tried = {*(self.top / "tried").read_text().splitlines()}
        assert all(sum(x.split()[0] == text for x in tried) == 1 for text in self.out), "a batch keeps its seed"
        return (
            sum(x[0] == "-" for x in self.out.values()),
            sum(x[0] != "-" for x in self.out.values()),
            len(lost),
            halted,
        )


def expect(faults, texts, result, **more):
    said = (stand := Stand(faults, **more)).turn_on(texts)
    assert said == result, (faults, said)
    return stand


def shaken(seed):
    draw = random.Random(seed)
    faults = " ".join(draw.choices(["-", "refused", "3", "4", "masks"], [150, 1, 1, 1, 1], k=90))
    more = dict(
        patient=draw.random() < 0.5,
        words=["--sleeps"] * draw.randrange(2),
        hold=draw.randrange(1, 4),
        every=draw.randrange(20),
    )
    assert (
        not Stand(faults, twice=seed % 2, **more).turn_on(
            [*map(str, range(30)), *["long", "hard"][: draw.randrange(3)]]
        )[1]
        * seed
        % 2
    ), seed


if sys.argv[1:]:
    sys.exit(prover(*sys.argv[1:]))
with tempfile.TemporaryDirectory() as room:
    Path(room, ".scratch").touch()
    Path(total := f"{room}/total.fit").write_text('{"words": {"patience": "30"}}')
    Path(first := f"{room}/first.fit").write_text('{"words": {"defer": "1"}}')
    assert not any(waits([total[:-4], "p", *x, "--batches"], "p") for x in (["--fit"], ["--fit", total], ["--patience", "3"]))
    assert waits([total[:-4], "p"], "p") and waits([total[:-4], "p", "--fit", first], "p")
    six = [*"abcdef"]
    expect("", six, (6, 0, 0, False))
    for faults in (
        "- - - refused",
        "- - - 3",
        "- - - 4",
        "- - - 12",
        "- - - 14",
        "- - masks 4",
        "- - - break",
        "- masks - - - - - masks",
    ):
        halted = expect(faults, six, (0, 0, 6, True), patient=True)
    for faults, blamed in ("- - kill", 0), ("- - 12", 0), ("- - 10", 0), ("- - 1", 1):
        try:
            (stand := Stand(faults)).prove(six)
        except Halt:
            assert (
                sum(why != STOPPED for _, why in stand.settle()) == blamed and (stand.top / "HALTED").exists()
            ), faults
    (lone := Stand("")).links, lone.booked = None, lambda keep: 0
    try:
        assert not lone.copy()
    except Halt:
        assert (lone.top / "keep/key").exists(), "the only copy keeps its key"
    keeps.opens = lambda _: ("", ("", ("weights", 36)), 1)
    rooms = type("Rooms", (keeps.Kept, Stand), {})
    assert rooms("- masks - - - - 11", patient=True).turn_on(six) == (0, 0, 6, True)
    assert rooms("- - - - - - 11", patient=True).turn_on(six) == (6, 0, 0, False)
    assert rooms("- - 11").turn_on(["long"]) == (1, 0, 0, False)
    for faults, result in ("- masks drop drop refused", (0, 0, 6, True)), ("- - drop - drop drop", (3, 0, 3, False)):
        (dropping := rooms(faults)).refused = []
        assert dropping.turn_on(six) == result, faults
    (dropping := rooms("- - drop drop drop", words=["--sleeps"], every=4)).refused = []
    [dropping.prove([x]) for x in six[:5]], dropping.stop()
    assert (dropping.top / "tried").read_text().count("known") == 2, "drops put off no trial"
    expect("- - - - - 8", ["long", "longer"], (1, 0, 1, False))
    expect("- masks", six, (0, 0, 6, True), twice=1)
    expect("- masks", six, (5, 1, 0, False))  # No check sees this.
    assert (strict := Stand("- - refused", strict=True)).turn_on(six, left=True)[3] and [*strict.top.rglob("proof")]
    expect("- - 15", six, (0, 0, 6, False), patient=True)
    for words in [], ["--sleeps"]:  # It ends, and halts no site.
        (mute := Stand("", words=words)).unread = six[2]
        assert not mute.turn_on(six)[3] and six[2] not in mute.out and mute.unasked and [*mute.top.glob("PROVING.*")]
    (mute := Stand("", strict=True)).unread = six[2]
    assert mute.turn_on(six, left=True)[3]
    expect("- refused 15", six, (0, 0, 6, True), patient=True)
    (cut := Stand("", words=["--sleeps"], every=99)).judge = lambda *_: (time.sleep(2) or False, "")
    cut.prove(["a", "b"]), cut.stop()
    assert not cut.out and (cut.top / "HALTED").exists() and [*cut.top.glob("PROVING.*")]
    expect("", [*"abc", "long", "hard", *"def"], (7, 0, 1, False))
    try:
        assert not Stand("", halted.top)
    except Halt:
        pass

    many = [*map(str, range(40))]
    copies = [
        [
            x[2]
            for _, x in sorted(
                expect("", [*many[:3], text, *many[4:]], (40, 0, 0, False)).out.items(),
                key=lambda x: x[0].replace("long", "3"),
            )
        ]
        for text in ("3", "long")
    ]
    assert copies[0] == copies[1] and copies[0].count("keep.1") == 16

    [Path(room, x).write_text('{"words": {}}') for x in ("fit", "fit.slow")]
    Stand("", words=["--fit", f"{room}/fit"]).walk()
    (killed := Stand("")).walk()
    killed.stop()
    (killed.top / "gone/start0/0").mkdir(parents=True)
    (killed.top / "gone/start0/0/proof").touch(), (killed.top / "PROVING.gone").touch(), (killed.top / "seen").touch()
    expect("", six, (0, 0, 6, True), top=killed.top)
    with ThreadPoolExecutor(6) as pool:
        [*pool.map(shaken, range(30))]

    (top := Path(room, "keys")).mkdir()
    (key := top / "key").write_bytes(os.urandom(32) + b"marked".ljust(72, b"\0") + struct.pack("<64sQ", b"1" * 64, 5))
    assert records(key, top) is None
    vouch(top, 3, top, "lost")
    assert struct.pack("<64sQ", b"1" * 64, 8) in records(key, top)

    for folder in "private/turn", "out/a":
        (top / folder).mkdir(parents=True)
    for name in "private/turn/text", "out/a/reply", "out/replaced", "theirs":
        (top / name).write_text("text")
    (top / "private/turn/link").symlink_to(top / "theirs")
    erase.later(top / "private", 0, top / "private/turn", top / "out")
    shutil.copy(top / "theirs", top / "new"), (top / "new").rename(top / "out/replaced")
    erase.due(top / "private")
    assert sorted(str(x.relative_to(top)) for x in top.rglob("*") if x.is_file() and x.read_bytes() == b"text") == [
        "out/replaced",
        "theirs",
    ]
    (top / "private/watched").write_text(
        json.dumps(
            [
                [0, str(top / "out"), "re.*", (top / "out").stat().st_ino],
                [0, str(top / "none"), "", 0],
                [0, str(top), "theirs", 0],
            ]
        )
    )
    erase.due(top / "private"), erase.due(top / "private")
    assert not (top / "out/replaced").exists() and (top / "theirs").exists()
print("passed")
