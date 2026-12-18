# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The small files for Lean that a toy's provider offers, honest and not: python3 run/tests/offered.py PLAN SITE HOME FOLDER OUT

KL names Lean's programs. HOME has asked, FOLDER is the answer, and OUT is new. It takes 8 GB of disk, and goes if all passes.
"""

import json
import lzma
import os
import re
import shutil
import subprocess
import sys
from itertools import count
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path[0] = str(ROOT)
from own import take
from run.lean import digest

plan, site, home, folder, out = (Path(x).resolve() for x in sys.argv[1:])
numbers = count()
(built := out / "built").mkdir(parents=True)
[(built / x.name).symlink_to(x) for x in Path(os.environ["KL"]).resolve().glob("kl?")]
shutil.copytree(site / "public", out / "site/public", ignore=shutil.ignore_patterns("lean"))
[shutil.copytree(site / "text", x / "text") for x in (out / "site", out)]
take(out / "site")
public, pins = out / "site/public", json.loads((home / "pins").read_text())
pins = [x for key, x in pins.items() if key not in ("salt", "vouched")]


def call(name, *words, cache="client"):
    env = os.environ | {"KL": str(built), "XDG_CACHE_HOME": str(out / cache)}
    words = [sys.executable, ROOT / f"{name}.py", *words]
    done = subprocess.run(words, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(name, done.returncode, done.stdout.splitlines()[-1:], flush=True)
    return done.returncode, done.stdout


def fresh(source=public):
    """A copy of the home, which takes what it is offered."""
    left = lambda at, names: names if at.endswith("/checked") else {"lean", "notes", "got", ".own"}
    take(new := shutil.copytree(home, out / f"home{next(numbers)}", ignore=left))
    return new, call("run/lean", "accept", new, source)[0]


def listed(*lines, mark=subprocess.check_output([built / "klv", "note"], text=True).strip(), twin=lambda x: x):
    lines += tuple(map(twin, twins))
    (built / "lean.sums").write_text(f'# "klv note" prints {mark}:\n' + "".join(x + "\n" for x in lines))


def checked(home, *words, **more):
    code, said = call("check", home, folder, "--toy", *words, **more)
    return [code, *re.findall(r"(?m)^line \d+: (\w+)", said)], said.splitlines()[-1]


twins = []
listed()
assert call("run/lean", "offer", plan, public, cache="maker")[0] and not (public / "lean").exists()
call("run/lean", "keep", plan, "--seals", public / "keep", cache="maker")
said = re.findall("(?m)^[0-9a-f]{64} .*", call("run/lean", "offer", plan, public, "--sums", cache="maker")[1])
lines, twins, lowered = ([x for x in said if {*x.split()[1:2]} & kinds] for kinds in ({"own", "small"}, {"twin.small"}, {"plan"}))
assert bool(twins) == ("root" in (home / "pins").read_text())
listed(*lines)
assert call("run/lean", "offer", plan, public, "--keep", cache="unsealed")[0]  # A listed program needs its listed seal.
listed(*lines, *(x for x in said if x.split()[1:2] == ["seal"]))
assert "--keep" in call("run/lean", "offer", plan, public, cache="provider")[1] and not (public / "lean").exists()
assert not call("run/lean", "offer", plan, public, "--keep", cache="provider")[0]
other = shutil.copytree(plan, out / "other" / plan.name, symlinks=True)  # A plan from elsewhere is refused.
assert all("planned here" in call("run/lean", "offer", other, public, *x, cache="maker")[1] for x in ([], ["--sums"]))
(other / ".own").unlink(missing_ok=True), take(other)
assert lines[-1] in call("run/lean", "offer", other, public, "--sums", cache="maker")[1]
(out / "small").write_bytes(b"")
assert call("run/lean", "take", home / "kit", out / "small", digest(out / "small"))[0] == 3
names = sorted(x.split()[0] for x in lines)
rooted = sorted({*os.listdir(public / "lean")} - {*names})
assert rooted == [x[:64] for x in twins[:1]] and all((public / "lean" / x).exists() for x in names)
usual, said = checked(plain := fresh(out)[0])
assert "without Lean" in said and "yes" in usual

own, code = fresh()
assert not code and checked(own)[0] == usual and "taken on trust, with Lean" in (said := checked(own)[1])
assert ("hasn't compared" in said) == (len(names) > 2) and "batches alone" not in said
assert checked(own, "--kept")[0] == [3]
assert checked(own, "--lean", "needed")[0] == usual and "without Lean" in checked(own, "--lean", "off")[1]
listed(*lines[1:])
assert "without Lean" in checked(own)[1] and checked(own, "--lean", "needed")[0] == [3]
listed(*lines)
next((new := fresh()[0]).glob("lean/*/small")).write_bytes(b"")  # an own fault
assert (said := checked(new))[0][0] == 3 and "--lean off" in said[1]
if (ROOT / "client/road.wasm").exists() and shutil.which("node"):
    assert subprocess.run(["node", ROOT / "tests/page.mjs", fresh()[0], folder, "--toy"]).returncode == usual[0]
code, said = checked(fresh()[0], cache="maker")  # An own keep comes first, and writes the same files.
assert code == usual and "with Lean" in said and "taken on trust" not in said
(bare := out / "ids").write_text(json.dumps({key: x for key, x in json.loads((home / "pins").read_text()).items() if key != "salt"}))
batch = shutil.copytree(min(folder.glob("batches/*")), out / "batch")
shutil.copytree(home / "keep", batch / "keep", dirs_exist_ok=True)
x = json.loads(next(open(folder / "replies")))["proofs"][0]
r = json.loads(next(open(max(plain.glob("checked/*")))))
if x["batch"] == min(folder.glob("batches/*")).name and not r["temperature"]:  # without a home
    (batch / "receipts").write_text(json.dumps(x) + "\n")
    (mine := out / "mine").write_text(json.dumps({key: r[key] for key in ("prompt", "reply", "seed", "temperature", "limit")}) + "\n")
    read = lambda: call("check", home / "kit", bare, batch, "--requests", mine, "--text", home / "text", "--toy", cache="bare")[1].splitlines()[-1]
    assert "without Lean" in read() and not call("run/lean", "accept", home / "kit", public, cache="bare")[0]
    assert re.match("(PASSED|NOT PASSED).*taken on trust.*with Lean", read())
held = lambda top: {x.name: x.read_bytes() for x in top.rglob("held.*")}
assert held(own).items() >= held(out / "maker").items() != set()
assert not call("run/lean", "accept", own, public)[0] and not held(own) and checked(own)[0] == usual
(own / "lean/mine").mkdir()
assert call("run/lean", "accept", own, public)[0] and (own / "lean/mine").exists()
(own / "lean/mine").rmdir()
[x.unlink() for name in ("kept", "base") for x in (out / "maker").rglob(name)]
assert "taken on trust" in checked(fresh()[0], cache="maker")[1]
if len(names) > 2:
    listed(*lines, "0" * 64 + f" roster {plan.name}")
    assert "compared" not in checked(fresh()[0])[1]


def alone(home):
    code, said = checked(home, "--lean", "needed")
    return code == usual and "taken on trust, with Lean's tool for toys on the batches alone" in said


for name in rooted:  # Without a fit file for the twin the mark says less.
    for twin in (lambda x: ""), (lambda x: x[:-1] + "x"), (lambda x: x.replace(f" {plan.name} ", " other ")):
        listed(*lines, twin=twin)
        assert alone(new := fresh()[0]) and not [*new.glob("lean/*/twin.small")]
        assert " other " in twin(twins[0]) or alone(own)
    listed(*lines)
    assert not alone(own)
    for file, change in ("twin.small", Path.unlink), ("twin.small", lambda x: x.write_bytes(b"")), ("klo", Path.unlink):
        change(next((new := fresh()[0]).glob(f"lean/*/{file}")))
        assert alone(new)
    (public / "lean" / name).unlink()
    assert alone(new := fresh()[0])
    assert not call("run/lean", "offer", plan, public, cache="provider")[0] and (public / "lean" / name).exists()
    assert not call("run/lean", "accept", new, public)[0] and not alone(new) and checked(new)[0] == usual

bomb = lzma.compress(bytes(2**30), preset=0)
for name in names + rooted:
    good = (public / "lean" / name).read_bytes()
    changed = lzma.compress(lzma.decompress(good) + b"\n")
    for content in None, b"", good[:-99], changed, bomb, lzma.decompress(good), "link", "folder":
        other = shutil.copytree(public, out / f"public{next(numbers)}")
        (path := other / "lean" / name).unlink()
        if type(content) is bytes:
            path.write_bytes(content)
        elif content:
            path.symlink_to(public / "lean" / name) if content == "link" else path.mkdir()
        assert not call("run/ask", new := out / f"home{next(numbers)}", "--open", other, *pins)[0]
        assert not [*new.glob("lean/*/twin.small" if name in rooted else "lean"), *new.glob(".?????*")]
        assert (new / "lean").exists() == (name in rooted)
for wrong in dict(mark="build 1"), {}:
    listed(*(lines if wrong else (x[:-1] + "x" for x in lines)), **wrong)
    new, code = fresh()
    assert code and checked(new)[0] == usual and "without Lean" in checked(new)[1]
listed(*lines)
assert not call("run/ask", new := out / "opened", "--open", public, *pins)[0] and (new / "lean").exists()

for name in (
    "weights.proof",
    "safeguard.proof",
    *["twin.proof", "root.proof"] * bool(twins),
):  # Only Lean meets the change.
    shutil.copy(plain / "notes", (new := fresh()[0]) / "notes")
    (content := bytearray((new / "keep" / name).read_bytes()))[-1] ^= 1
    (new / "keep" / name).write_bytes(content)
    (new / "keep/sums").unlink(missing_ok=True)
    assert (said := checked(new))[0][0] == 3 and "no" not in said[0], said

folder = shutil.copytree(folder, out / folder.name)  # True copies may lie beside each batch.
[
    shutil.copytree(home / "keep", x / "keep", ignore=shutil.ignore_patterns("*s", "safeguard.*f"), dirs_exist_ok=True)
    for x in folder.glob("batches/*")
]
shutil.copy(plain / "notes", (new := fresh()[0]) / "notes")
assert checked(new)[0] == usual
[x.write_bytes(x.read_bytes()[:-99]) for x in folder.glob("batches/*/keep/*.proof")]  # Rust's yes is noted.
shutil.copy(plain / "notes", (new := fresh()[0]) / "notes")
assert (said := checked(new))[0] == usual and "batches alone" not in said[1]

(spool := out / "spool").mkdir(mode=0o700)
take(spool)
call("run/door", out / "site", spool, "--add", "client", "client", out / "token")
with subprocess.Popen(
    [sys.executable, ROOT / "run/door.py", out / "site", spool, "--port", "0"], stdout=subprocess.PIPE, text=True
) as door:
    try:
        address = door.stdout.readline().strip()
        assert not call("run/call", new := out / "called", "open", address, out / "token", *pins)[0]
        assert (new / "lean").exists() and not (new / "public/lean").exists()
        assert len([*new.glob("lean/*/twin.small")]) == len(rooted)
        assert not call("run/call", new := out / "none", "open", address, out / "token", *pins, "--no-lean")[0]
        assert not (new / "lean").exists()
        (path := public / "lean" / names[0]).rename(out / "aside")
        path.symlink_to(out / "aside")
        assert not call("run/call", new := out / "late", "open", address, out / "token", *pins)[0]
        assert call("run/call", new, "lean")[0] == 2 and not (new / "lean").exists()
        (out / "aside").replace(path)
        assert call("run/call", new, "lean")[0] == 0 and (new / "lean").exists()
        if lowered:  # The verifier's programs come the same way, and need no klv.
            (built / "programs.sums").write_text("\n".join(lowered))
            assert not call("run/lean", "offer", plan, public, cache="provider")[0]
            assert call("run/call", new, "lean")[0] == 0 and len([*new.glob("proved/*/plan")]) == len(lowered)
            shutil.copy(plain / "notes", (new := fresh()[0]) / "notes")
            assert checked(new, "--lean", "needed")[0] == usual
            [x.unlink() for x in built.glob("kl?")]
            shutil.copy(plain / "notes", (new := fresh()[0]) / "notes")
            code, said = checked(new)
            assert code == usual and "without Lean, with the proved" in said and "batches only" not in said
            for name in ["twin.proof", "root.proof", None] * bool(twins):
                shutil.copy(plain / "notes", (other := fresh()[0]) / "notes")
                [x.write_bytes(x.read_bytes()[:-1] + b"x") for x in other.glob(f"keep/{name}" if name else "proved/*.*/plan")]
                (other / "keep/sums").unlink(missing_ok=True)
                assert ("of the twin the verifier says NO" if name else "without the proved") in checked(other)[1]
            assert not call("run/lean", "accept", plain, public)[0]
            assert "by another build" in call("check", plain, "--toy")[1]
    finally:
        door.terminate()
shutil.rmtree(out)  # Each home has a copy of the programs.
print("passed")
