# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What passes if nobody vouched for the weights, or replies are padded, and on an unlisted key: python3 tests/vouched.py DIR"""

import json
import lzma
import os
import re
import shutil
import subprocess
import sys
import tempfile
from base64 import b64encode
from hashlib import blake2b
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
from check import REFUSED
from own import take
from record import folder_sum, tagged
from statement import keys

ROOT = Path(__file__).resolve().parent.parent
STORED = ROOT / "examples/stored"
write = lambda path, rows: path.write_text("".join(json.dumps(r) + "\n" for r in rows))
read = lambda path: [*map(json.loads, path.open())]


def check(asked, found=None, words=(), flag="--show", **pins):
    """A home on the stored kit. The findings are typed, or else come from the stored batch."""
    (home := Path(tempfile.mkdtemp(dir=sys.argv[1]), "home")).mkdir(mode=0o700)
    shutil.copytree(STORED / "kit", home / "kit"), shutil.copytree(STORED / "given/keep", home / "keep")
    (home / "asked").mkdir(), (home / "checked").mkdir(), (given := home.with_name("a")).mkdir()
    write(home / "pins", [read(STORED / "ids")[0] | {"salt": "0" * 32} | pins])
    if words:
        (home / "text").mkdir()
        (home / "text/bytes").write_text(
            "".join(f"{b64encode(x.encode(errors='surrogateescape')).decode()} {i}\n" for i, x in enumerate(words) if x)
        )
    write(home / "asked/000000.t.a", asked)
    take(home)
    if found:
        write(home / "checked/a.000000", found)
    else:
        shutil.copytree(STORED / "given", given / "batches/0")
        write(
            given / "replies",
            [{"reply": r["reply"], "proofs": [r | {"batch": "0"}]} for r in read(STORED / "given/receipts")],
        )
    done = subprocess.run(
        [sys.executable, ROOT / "check.py", home, given, "--toy", flag], stdout=subprocess.PIPE, text=True
    )
    return done.returncode, done.stdout, home


code, said, home = check(read(STORED / "requests"))
assert code == 0, said
usual = {"temperature": 0, "limit": 500, "reply": [3] * 99 + [7], "ending": "finished", "cut": False, "state": "yes"}
usual |= {"score": [900, 0, 1], "toy": True} | {x: read(max(home.glob("checked/*")))[0][x] for x in ("build", "proved", "told")}

other = check(read(STORED / "requests"))[2]  # A cut proof behind another build's yes is a no, and the score stays.
write(kept := max(other.glob("checked/*")), rows := [r | {"build": ""} for r in read(kept)])
os.truncate(other.with_name("a") / "batches/0/proof", 20)
done = subprocess.run([sys.executable, ROOT / "check.py", other, other.with_name("a"), "--toy", "--close"], stdout=subprocess.PIPE, text=True)
assert done.returncode == 1 and "closed as NOT PASSED" in done.stdout and read(max(other.glob("checked/*"))) == rows, done.stdout


def group(*kinds, **pins):
    rows = [usual | {"prompt": [5, i], "seed": f"{i:064}"} | r for i, r in enumerate(kinds)]
    return check(rows, rows, **pins)[:2]


exact, drawn, far = {"score": [0, 0, 1]}, {"temperature": 256}, {"score": [281600, 100, 1]}
assert group(exact | {"proved": None})[0] == 3 * bool(usual["proved"])
for kinds, plain, vouched in (
    ([{}] * 40, 2, 0),
    ([{}], 2, 6),
    ([drawn] * 40, 0, 0),
    ([drawn], 6, 6),
    ([exact] * 40, 0, 0),
    ([exact] * 40 + [{}], 2, 0),
    ([drawn] * 40 + [{}], 2, 0),
    ([drawn] * 40 + [exact], 0, 0),
    ([drawn] * 40 + [{"probe": "drawn"}], 0, 0),
    ([exact] * 40 + [{"reply": [7], "score": [516, 0, 1]}], 2, 0),
    ([far] * 40, 4, 4),
    ([{"score": [14000, 0, 1]}] * 40, 2, 2),
):
    (one, said), (other, told) = group(*kinds, vouched="nobody"), group(*kinds, vouched="a witness")
    assert (one, other) == (plain, vouched), said + told
    assert "nobody vouched" not in told and "by a witness" in told and (one == other or "nobody vouched" in said)
assert group({})[0] == 6
assert [group({}, vouched=x)[0] for x in (" ", True, "a\nb", " None ", "n/a", "-", "No one.")] == [3, 3, 3, 2, 2, 2, 2]
assert [group({}, vouched=x)[0] for x in ("a, with Lean", "a) (b", "a\uff0c b", "A. O'Neil & Co")] == [3, 3, 3, 6]
words = (
    " ",
    "\u200b",
    "a",
    "b",
    " ab",
    " ba",
    "\n",
    "",
    "\udcff",
    "\xa0",
    "\x1b",
    "[0m",
    "\uff41",
    "ab",
    "\u0301",
    "\ue000",
)
reply = lambda *tokens, **more: drawn | {"reply": [*tokens] * (96 // len(tokens)) + [7]} | more
plain = reply(4, 5)
for kinds, code in (
    ([plain] * 40, 0),
    ([reply(4, 5, 6)] * 40, 0),
    ([reply(4, 0)] * 40, 2),
    ([reply(4, 1)] * 40, 2),
    ([reply(4, 8)] * 40, 2),
    ([reply(9, 13)] * 40, 2),
    ([reply(4, 14, 14, 14)] * 40, 2),
    ([reply(4, 15)] * 40, 2),
    ([reply(4, 10, 11)] * 40, 2),
    ([reply(0, 12, 3)] * 40, 2),
    ([reply(0, 2, 3)] * 40, 2),
    ([reply(4, 5, 4, 1)] * 40, 2),
    ([reply(4, 5, 4, 1, temperature=0)] * 40 + [plain] * 300, 2),
    ([reply(4, 1)] + [plain] * 39, 0),
    ([reply(4, 1)] * 2 + [plain] * 38, 2),
    ([reply(4, 1), plain | {"score": [97 * 2816, 0, 1]}] + [plain] * 38, 2),
    ([reply(4, 1)], 2),
    ([reply(4, 1, **exact)] * 40, 0),
):
    found, said = group(*kinds, words=words)
    assert found == code and "no look" not in said and (code == 0 or "padded replies" in said.splitlines()[-1]), said
assert group(reply(4, 1, temperature=128), *[plain] * 39, words=words)[0] == 2
assert "no look for padding" in group(plain)[1] and group(reply(4, 1), words=words, flag="--take-padded")[0] == 6
last = lambda *more: subprocess.run(
    [sys.executable, ROOT / "check.py", home, *more], stdout=subprocess.PIPE, text=True
).stdout
[x.unlink() for x in home.glob("checked/*")]
pin = lambda: write(home / "pins", [read(home / "pins")[0] | {"kit": folder_sum(home / "kit")}])
assert "listed as the stored example" in last()
pin()
assert "PENDING (the safeguard on trust, without" in last()
(home / "kit/note").write_text("a")
pin()
refused = "NO VERDICT: this verifier key isn't listed"
marked = "(an unlisted verifier key: not shown sound until Lean keeps it, "
unkept = refused if REFUSED else marked
assert marked in last("--unkept") and refused in last("--unkept", "--kept")
assert unkept in last() and refused in last("--kept") and refused in last("--kept", "--toy")
assert "PENDING (the safeguard on trust, without" in last("--toy") and refused in last("--kept", "--once")
stand_in = b"#!/bin/sh\necho group of 1: pending: replies or proofs are still due\n"  # All that Lean is asked here.
program = read(home / "kit/facts")[0]["program"]
for tool, more, sign in ("klv", {}, ","), ("klv", {"take": True}, ":"), ("klt", {}, ":"):
    (kept := home.with_name(tool + sign) / program).mkdir(parents=True)
    [((kept / x).write_bytes(stand_in), (kept / x).chmod(0o700)) for x in {tool, "klv"}]
    write(kept / "own.json", [{"klv": blake2b(stand_in).hexdigest()[:64]} | more]), take(kept.parent)
    assert unkept in last("--lean", kept.parent)
    kept.with_name("made").mkdir(), (kept.with_name("made") / folder_sum(home / "kit")).touch()
    assert (unkept if sign == ":" else "PENDING (an unlisted verifier key, ") in last("--lean", kept.parent)
    assert (refused in last("--lean", kept.parent, "--kept", "--toy")) == bool(more)
    assert refused in last("--lean", kept.parent, "--kept", "--lean", "off")
lean = home.with_name("klv,")
write(home / "asked/000001.t.b", read(STORED / "requests"))  # behind a group that was closed without Lean
write(home / "checked/a.000000", [usual | {"prompt": [5], "seed": "0" * 64}])
(home / "notes").write_text("closed a PASSED\n")
assert "closed groups with less of Lean" in last("--lean", lean)
write(home / "checked/a.000000", [usual | {"prompt": [5], "seed": "0" * 64, "lean": "x", "proved": None}])
assert "less of Lean" not in (said := last("--lean", lean)) and ("less of the proved" in said) == bool(usual["proved"])
write(path := lean / program / "own.json", [read(path)[0] | {"twin": "0" * 64}]), path.with_name("twin").touch()
assert "less of Lean" in last("--lean", lean)  # Lean didn't check the twin then.
(lean / program).rename(lean / ("1" * 64))  # Only stray facts name the kept program.
write(home / "kit/x.facts", [{"program": "1" * 64}])
pin(), (lean / "made" / folder_sum(home / "kit")).touch()
assert unkept in last("--lean", lean)
(path := home / "kit/ranges.thin").write_text(path.read_text().replace('"toy":true', '"toy":false', 1))
pin()
assert unkept in last("--toy")
once = lambda public, *more: subprocess.run(
    [sys.executable, ROOT / "check.py", STORED / "kit", STORED / "ids", public, "--once", "--toy", *more],
    stdout=subprocess.PIPE,
    env=os.environ | {"XDG_CACHE_HOME": tempfile.mkdtemp(dir=sys.argv[1])},
).returncode
shutil.copytree(STORED / "given", public := home.with_name("public"))
(proof := bytearray((path := public / "keep/weights.proof").read_bytes()))[-1] ^= 1
assert once(public) == 0 and once(public, "--requests", STORED / "requests") == 3
assert path.write_bytes(proof) and once(public) == 1
path.unlink(), path.symlink_to(STORED / "given/keep/weights.proof")
assert once(public) == 3
(packed := home.with_name("packed")).mkdir()
[(packed / f"{x.name}.xz").write_bytes(lzma.compress(x.read_bytes())) for x in (STORED / "kit").iterdir()]
for code in 0, 0, 3:  # A large key comes so.
    code and (packed / "note").touch()
    words = sys.executable, ROOT / "check.py", packed, STORED / "ids", STORED / "given", "--once", "--toy"
    assert subprocess.run(words, stdout=subprocess.PIPE).returncode == code
for name, old, new in ("model", "5e5", "5e4"), ("par", "16000", "15000"), ("constraints", "expect = 9", "expect = 8"):
    shutil.copytree(STORED / "kit", kit := home.with_name(name))  # Other texts, and facts to fit.
    [(kit / x).write_text((kit / x).read_text().replace(old, new)) for x in (name, "spec")]
    write(kit / "facts", [read(kit / "facts")[0] | keys.digests(keys.inputs(kit)) | {"states": tagged((kit / "spec").read_bytes())}])
    for more in ["--once"], ["--requests", STORED / "requests"]:
        words = sys.executable, ROOT / "check.py", kit, STORED / "ids", STORED / "given", "--toy", *more
        done = subprocess.run(words, stdout=subprocess.PIPE, text=True, env=os.environ | {"XDG_CACHE_HOME": tempfile.mkdtemp(dir=sys.argv[1])})
        assert done.returncode == 3 and re.search("commit key|names another spec", done.stdout), done.stdout
facts = read(STORED / "kit/facts")[0]
for key, x in dict(bits=facts["bits"][::-1], policy=True, judges={"a": 9}, judge=1, extra=2, ahead=1, most=9, slots=2, spans=2, far=True, start=6, vocabulary=9, hottest=9, grades=1).items():
    write(kit / "facts", [facts | {key: x}])
    words = sys.executable, ROOT / "check.py", kit, STORED / "ids", STORED / "given", "--toy", "--once"
    assert f"fact {key} doesn't follow" in subprocess.run(words, stdout=subprocess.PIPE, text=True).stdout, key
print("ok")
