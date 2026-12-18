# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The verifier behind check.py and the page, on the stored example: python3 tests/lowered.py DIR

The page is tried if build.sh wasm has run.
"""

import json
import lzma
import os
import re
import shutil
import subprocess
import sys
from argparse import Namespace
from itertools import count
from contextlib import suppress
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
os.environ.pop("KL", None)
from check import proved_for
from faults import Halt
from functions.ends.revealed import committed
from own import take
from proved import door
from run.shift import Site

out, stored, numbers = Path(sys.argv[1]).resolve(), ROOT / "examples/stored", count()
[programs] = ROOT.glob("proved/stored/" + "?" * 64)
plan, new = door.digest((programs / "plan").read_bytes()), lambda: out / str(next(numbers))
CLIENT, WITH = ("--requests", stored / "requests"), "with the proved verifier on all proofs, its programs taken on trust, its theorem leaves out toys"


def call(*words, cache=None, **env):
    env = os.environ | {"XDG_CACHE_HOME": str(cache or new())} | env
    done = subprocess.run(words, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(said := f"{done.returncode} {done.stdout.splitlines()[-1]}", flush=True)
    return said


def check(*words, given=stored / "given", ids=stored / "ids", tree=ROOT, **more):
    return call(sys.executable, tree / "check.py", stored / "kit", ids, given, "--toy", *words, **more)


def page(*words, given=stored / "given", lowered=programs.parent):
    words = stored / "kit", stored / "ids", given, "--toy", "--programs", lowered, *words
    return call("node", ROOT / "tests/page.mjs", *words)


def changed(folder, name, at=-1):
    (content := bytearray((path := shutil.copytree(folder, copy := new()) / name).read_bytes()))[at] ^= 1
    path.write_bytes(content)
    return copy


def made_here(folder=programs, **more):
    """A cache as behind run/lean.py keep."""
    shutil.copytree(folder, (home := door.private((cache := new()) / "proved-inference/lean" / programs.name)) / "proved")
    (home / "own.json").write_text(json.dumps({"proved": [door.digest((folder / "plan").read_bytes()), programs.name]} | more))
    return cache


def listing(text):
    (door.private(folder := new()) / "programs.sums").write_text(text)
    return str(folder)


sources = subprocess.check_output([ROOT / "proved/out/fv", "sources"]).strip()
plans = [x for x in (lzma.decompress(x.read_bytes()) for x in ROOT.glob("proved/stored/lean/*")) if x[64:73] == b"  sources"]
assert all(x.startswith(sources) and door.digest(x) in door.LOWERED.read_text() for x in plans)
assert f"# sources {sources.decode()}\n" in door.LOWERED.read_text()
assert all(door.listed(x.split()[-1]) for x in (ROOT / "run/lean.sums").open() if x.split()[1] == "own")
assert (said := check(*CLIENT, cache=(cache := new()))).startswith("0 PASSED") and WITH in said
[heads] = cache.glob("*/heads/*")
assert heads.write_bytes(b"x") and WITH in check(*CLIENT, cache=cache) and heads.stat().st_size > 1
for name, at in ("proof", 0), ("proof", 40), ("proof", 10**6), *((f"keep/{x}.{y}", -1) for x in ("weights", "safeguard") for y in ("proof", "names")):
    assert check(*CLIENT, given=(spoilt := changed(stored / "given", name, at))).startswith("1 NO")
    assert check("--once", given=spoilt)[0] == "01"[name.endswith(".proof")]
    for size in 0, 20, (spoilt / name).stat().st_size - 1:
        (spoilt / name).write_bytes((stored / "given" / name).read_bytes()[:size])
        assert re.match("1 NO.* too short", check(*CLIENT, given=spoilt))
assert check(*CLIENT, given=changed(stored / "given", "keep/weights.proof", 70), cache=cache).startswith("1 NO")  # Held heads serve no other file.
(five := shutil.copytree(stored / "given", new())).joinpath("receipts").write_text(5 * (five / "receipts").read_text())
(asked := new()).write_text(5 * CLIENT[1].read_text())
assert WITH in check(*(SPLIT := ("--requests", asked, "--abreast", "3")), given=five)  # in calls on two requests and on one
assert WITH in check(*SPLIT[:2], given=five)
assert ("fast build" in said) == ("with fast" in call(ROOT / "proved/out/fv", "--version"))
assert WITH in check("--once")
(pinned := new()).write_text(json.dumps(json.loads((stored / "ids").read_text()) | {"kit": (ROOT / "client/kits.txt").read_text()[:64]}))
(ids := new()).write_text(json.dumps(json.loads((stored / "ids").read_text()) | {"weights": "0" * 64}))
assert check(*CLIENT, ids=ids).startswith("1 NO") and check("--once", ids=ids).startswith("1 NO")

words = {x: stored / f"given/keep/{y}" for x, y in zip("weights names gweights gnames".split(), "weights.proof weights.names safeguard.proof safeguard.names".split())}
words |= dict(zip(("gid", "id"), (x for _, x in sorted(json.loads((stored / "ids").read_text()).items()))))
words |= {"batch": stored / "given/proof", "receipts": stored / "given/receipts", "requests": stored / "given/receipts"}
receipt, lines = json.loads((stored / "given/receipts").read_text()), []
for more in {"bits": receipt["bits"] ^ 1}, {"bits": None}, {"opening": ""}, {"opening": "01" + receipt["opening"][2:]}, {"score": [1, 0, 0]}, {"number": receipt["number"] ^ 1}:
    (line := new()).write_text(json.dumps(receipt | more))
    lines.append(("1", {"receipts": line, "requests": line}))
for code, more in ("5", {}), ("1", {"batch": changed(stored / "given", "proof", 10**6) / "proof"}), ("1", {"id": "0" * 64}), ("1", {"gid": "0" * 64}), *lines:  # alone
    assert call(ROOT / "proved/out/fv", "verify", programs, f"plan={plan}", "toy=yes", *(f"{x}={y}" for x, y in (words | more).items()))[0] == code
alone = lambda folder, **more: call(ROOT / "proved/out/fv", "verify", folder, "plan=" + door.digest((folder / "plan").read_bytes()), "toy=yes", *(f"{x}={y}" for x, y in (words | more).items()))
(few := changed(programs, "batch.program", 22) / "plan").write_text(  # The lowest score isn't listed.
    few.read_text().replace(*(door.digest((x / "batch.program").read_bytes()) for x in (programs, few.parent)))
)
(hot := new()).write_text(json.dumps(receipt | {"temperature": 321}))
assert "doesn't list this score" in alone(few.parent) and "doesn't take this temperature" in alone(programs, requests=hot)

(bare := new()).write_text(json.dumps(committed(receipt)))
assert "with the proved" in (said := check(*(BARE := ("--committed", bare)))) and said[0] == "2"

names = [call("sh", "-c", f'{sys.executable} {ROOT}/check.py {stored}/kit {stored}/ids {stored}/given --toy --committed {bare} | grep ^batch', **x) for x in ({}, {"KL": listing("")})]
assert names[0] == names[1]  # as by the provider's tool
for more in {"commitment": "0" * 64}, {"number": receipt["number"] ^ 1}:
    (line := new()).write_text(json.dumps(committed(receipt) | more))
    assert check("--committed", line).startswith("1 NO")
for more in {"number": receipt["number"] ^ 1}, {"receipt": receipt["receipt"] + "00" * 2**12}, {"receipt": "00"}, {"receipt": receipt["receipt"][:-64]}, {"opening": receipt["opening"][:-64]}:
    (other := shutil.copytree(stored / "given", new())).joinpath("receipts").write_text(json.dumps(receipt | more))
    assert (said := check(*CLIENT, given=other)).startswith("1 NO") and "too short" not in said
(other / "proof").unlink()
assert check(*CLIENT, given=other)[0] == "2"
for name, code in (names[0][-64:], "0"), ("0" * 64, "1"):
    assert check(*CLIENT, given=shutil.copytree(stored / "given", new() / name))[0] == code

for text in "", f"{plan} plan x - {'0' * 64}\n", f"{'0' * 64} plan x - {programs.name}\n":
    assert "without the proved verifier" in check(*CLIENT, KL=listing(text))
said = check(*CLIENT, "--lean", "off", cache=made_here(), KL=listing(""))
assert "with the proved verifier" in said and "taken on trust" not in said
assert "without the" in check(*CLIENT, "--lean", "off", cache=made_here(take=True), KL=listing(""))
for at in 0, -2, -74, -147:  # other sources and indexes
    assert "without the" in check(*CLIENT, "--lean", "off", cache=made_here(changed(programs, "plan", at)), KL=listing(""))
for name in "weights", "safeguard", "batch":
    said = check(*CLIENT, "--lean", "off", cache=made_here(changed(programs, f"{name}.program")))
    assert said.startswith("3 ") and "isn't the plan's" in said
for name, digits in ((x, y) for x in ("weights", "safeguard", "batch") for y in (64, 128)):  # for another key
    at = re.search(rb"(?=\d{,20}[a-f])[0-9a-f]{%d}" % digits, content := (programs / f"{name}.program").read_bytes()).end() - 9
    (own := changed(programs, f"{name}.program", at) / "plan").write_text(own.read_text().replace(door.digest(content), door.digest(own.with_name(f"{name}.program").read_bytes())))
    assert check(*CLIENT, "--lean", "off", cache=made_here(own.parent)).startswith("3 ")

# A client's tree without stored programs, whose verifier prints other words
(fv := (tree := new()) / "proved/out/fv").parent.mkdir(parents=True)
[shutil.copy(ROOT / name, tree / name) for name in ("check.py", "proved/programs.sums")]
(tree / "verifier").mkdir()
[(tree / x).symlink_to(ROOT / x) for x in ("proved/door.py", "proved/FV")]
[(tree / x.name).exists() or (tree / x.name).symlink_to(x) for x in ROOT.iterdir()]
home = made_here() / "proved-inference/lean" / programs.name
door.offer("x", {"": (home, {"proved": [plan, programs.name]})}, public := door.private(new()))
accept = lambda public, cache: call(sys.executable, ROOT / "run/lean.py", "accept", stored / "kit", public, cache=cache)[0] == "0"
assert accept(public, cache := new())
for role, edit, start in (
    (CLIENT, "", "0 PASSED"),
    (CLIENT, "s/^slot ./slot 9/", "3 "),
    (CLIENT, "s/G 0/G 4/", "3 "),
    (CLIENT, "s/, passed/, NOT PASSED/", "3 "),
    (CLIENT, "/^YES: 1/d", "3 "),
    (SPLIT, "/^YES: 5/d", "0 PASSED"),
    (SPLIT, "/^YES: 1/d", "3 "),
    (SPLIT, "/^YES: 2/d", "3 "),
    (SPLIT, "0,/^slot/!s/G 0/G 4/", "3 "),
    (SPLIT, "s/^batch ......./batch $((1000000 + $$))/", "3 "),
    ((*SPLIT[:3], "1"), "/^YES: 5/d", "3 "),
    (CLIENT, "s/bits /bits 1/", "3 "),
    (BARE, "s/bits /bits 1/", "3 "),
    (BARE, "s/commitment ./commitment x/", "3 "),
    (CLIENT, "/^batch /d", "3 "),
    (CLIENT, "/ binds /d", "3 "),
    (CLIENT, "/^slot/d", "3 "),
):
    fv.write_text(f'#!/bin/bash\nset -o pipefail; {ROOT}/proved/out/fv "$@" | sed "{edit}"\n')
    fv.chmod(0o700)
    assert check(*role, given=five if asked in role else stored / "given", tree=tree, cache=cache).startswith(start)
for text in "", "x", "#!/bin/sh\nkill -6 $$\n":
    fv.write_text(text)
    assert check(*CLIENT, tree=tree, cache=cache).startswith("3 ")
shutil.copy(ROOT / "proved/out/fv", fv)
(bare_home := new()).mkdir(mode=0o700), shutil.copy(pinned, bare_home / "pins"), take(bare_home)
[shutil.copytree(stored / x, bare_home / Path(x).name) for x in ("kit", "given/keep")]
assert "lacks programs" in call(sys.executable, ROOT / "check.py", bare_home, "--once", "--unkept", KL=listing(""))  # No tool for a listed key
assert all("lacks programs" in check(*x, tree=tree) for x in (CLIENT, BARE, ["--once"]))
assert check(*CLIENT, given=five, tree=tree).startswith("1 NO")  # That hides nothing else.
shutil.copytree(stored / "given/keep", public / "keep")
assert WITH in check("--once", given=public, tree=tree, cache=(first := new())) and WITH in check(*CLIENT, tree=tree, cache=first)
(handed := shutil.copytree(stored / "given", new()) / "lean").symlink_to(public / "lean")
assert "lacks programs" in check(*CLIENT, given=handed.parent, tree=tree)
handed.unlink(), shutil.copytree(public / "lean", handed)
assert WITH in check(*CLIENT, given=handed.parent, tree=tree)
(mine := next(cache.rglob("proved")) / "mine").touch()
assert not accept(public, cache) and mine.exists()
door.relay(stored / "kit", again := door.private(new()), public)
assert os.listdir(again / "lean") and accept(again, new())
(site := door.private(new()) / "public").symlink_to(public)  # A provider asks it ahead of a release.
(keep := door.private(new()) / "public").symlink_to(public / "keep")
asks = Namespace(fv=door.held(site.parent, stored / "kit/proof.thin"), files="", public=site, room=Namespace(shape=Namespace(far=0)))
asks.ids = json.loads((stored / "ids").read_text())
doubt = lambda **x: Site.objection(asks, str(min(os.sched_getaffinity(0))), shutil.copytree(five, new()), keep.parent, [receipt | x])
with patch.object(door, "FV", Path("/bin/true")), suppress(SystemExit):  # Another build ends the call, and halts no site.
    assert door.held(new(), stored / "kit/proof.thin") == "ended"
assert f"spec={stored}/kit/spec" in asks.fv  # Only toys pass without.
with patch.object(door, "CACHE", made_here(changed(programs, "plan", -2)) / "proved-inference"):  # Listed programs go ahead of own ones.
    assert f"plan={plan}" in door.held.__wrapped__(site.parent, stored / "kit/proof.thin")
    assert f"plan={plan}" not in door.held(new(), stored / "kit/proof.thin")
(linked := shutil.copytree(stored / "kit", new())).joinpath("twin.thin").touch()
[shutil.copytree(programs, out / "taken/proved" / x) for *_, x in door.lowered_names(linked)]
with patch("check.o", Namespace(lean=made_here() / "proved-inference/lean"), create=True):  # A taken twin goes with taken programs.
    assert [proved_for(linked, out / "taken", new(), x)[0][f"fv-{programs.name}"].name for x in (0, 1)] == ["proved", programs.name]
two = [(x, "proved", x) for x in (programs.name, "b")]
for others, text, names in ("ab", {}, "ab"), ("b", {}, "p-"), ("b", {"text": True}, "pb"):  # A set has one kind of programs.
    taken = new()
    [shutil.copytree(programs, taken / "proved" / x) for x, *_ in two if x == "b" or "a" in others]
    with patch("check.o", Namespace(lean=made_here(**text) / "proved-inference/lean"), create=True), patch("check.lowered_names", lambda _: two), patch("check.PROVED", new()):
        found = proved_for(linked, taken, new(), 0)[0]
    assert "".join(y.name[0] if (y := found[f"fv-{x}"]) else "-" for x, *_ in two) == names.replace("a", programs.name[0])
(torn := door.private(new()) / "public").symlink_to(changed(public, f"lean/{plan}"))
with suppress(SystemExit):
    assert door.held(torn.parent, stored / "kit/proof.thin") == "ended"
with suppress(Halt):
    assert doubt(seed="X") == "ended"
assert doubt() == "" and "says NO:" in doubt(reply=[0, 0, 0, 1]) and not door.held(new(), stored / "kit/proof.thin")
shutil.copytree(public / "lean", tree / "proved/stored/lean")
subprocess.run(["sh", shutil.copy(ROOT / "proved/unpack.sh", tree / "proved"), fv.parent], check=True)
assert WITH in check(*CLIENT, tree=tree) and WITH in check(*CLIENT, tree=tree, KL=listing(""))  # A toy's need no list.
assert "without the" in check(*CLIENT, "--lean", "off", cache=made_here(text=False), KL=listing(""))
stale = changed(programs, "plan", 0)  # of other sources
door.lay(older := door.private(new()), map(Path.read_bytes, stale.iterdir()))
text = listing(f"{door.digest((stale / 'plan').read_bytes())} plan x - {programs.name}\n")
assert call(sys.executable, ROOT / "run/lean.py", "accept", stored / "kit", older, KL=text)[0] == "1"
for path in public.glob("lean/*"):
    good = path.read_bytes()
    for content in b"", good[:-99], lzma.compress(lzma.decompress(good) + b"\n"), lzma.decompress(good):
        path.write_bytes(content)
        assert not accept(public, other := new()) and not [*other.rglob("proved")]
    path.write_bytes(good)

if (ROOT / "client/out/fv.wasm").exists() and shutil.which("node"):
    FAST = ", its fast build in part unproved"
    assert all(page(*x).replace(FAST, "") == check(*x).replace(FAST, "") for x in (CLIENT, BARE, ["--once"]))
    assert page(*CLIENT, given=changed(stored / "given", "proof", 10**6)).startswith("1 NO")
    assert "needs --toy" in call("node", ROOT / "tests/page.mjs", stored / "kit", pinned, stored / "given", *CLIENT)
    assert WITH in (said := page(*SPLIT, given=five)) and said[0] == "0"
    assert "without the" in page(*CLIENT, lowered=changed(programs.parent, f"{programs.name}/plan", 40))
    assert page(*CLIENT, lowered=changed(programs.parent, f"{programs.name}/batch.program")).startswith("3 ")
print("ok")
