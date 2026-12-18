# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls build emit, plan and offer with it, or refuse, on stand-ins for Lean's programs: python3 tests/emitted.py DIR"""

import json
import lzma
import os
import subprocess
import sys
from argparse import Namespace
from functools import partial
from pathlib import Path
from threading import Timer
from time import sleep

sys.path.insert(0, str(ROOT := Path(__file__).resolve().parent.parent))
from own import No, scratch, take

os.environ.pop("KL", None)
os.environ |= {"XDG_CACHE_HOME": str((top := scratch(sys.argv[1])) / "cache"), "PATH": f"{top}/bin:{os.environ['PATH']}"}
import kit
from plan import first_visit, taped, thin
from run import lean, rooms, setup


def lay(name, text):
    (path := top / name).parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text if type(text) is bytes else text.encode())
    path.chmod(0o700)


def refuses(why, call, *words, **more):
    try:
        call(*words, **more)
    except (SystemExit, No) as end:
        assert why in str(end), end
    else:
        raise AssertionError(f"false accept: {why}")


def start(*words):
    return subprocess.Popen([sys.executable, *words], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def ends(code, why, *words):
    said = (done := start(*words)).communicate()[0]
    assert done.returncode == code and why in said, said


build, emit = ("run/lean.py", "build", top / "lean"), lean.BUILT / "emit"
for name in "bin/lake", *(f"lean/.lake/build/bin/kl{x}" for x in "vqbtored"), "lean-spec/x", "proved/x":
    lay(name, "#!/bin/sh\n")
lay("lean/tools/check.sh", "echo '0 min  build: '")
lay("lean/certificates/certificates.xz", lzma.compress(b""))
ends(1, "readable is missing", *build)
lay("readable/.lake/build/bin/emit", '#!/bin/sh\nmkdir -p $4/tape0; echo $2 > $4/tape0/addresses; echo text > $4/tape0/batch\n')
lay("readable/build.sh", f"until [ -e {top}/go ]; do sleep .1; done; exit $(cat {top}/go)")
ends(1, "check.sh fetch", *build, "--checked")
for x in "readable/out", "proved/.lake", "lean-spec/.lake":
    (top / x).symlink_to(top / "bin")
    ends(1, "is a link", *build)
    (top / x).unlink()
assert not lean.BUILT.exists()

lay("plan/proof.jsonl.moves", head := "a\nb\nc\nd\n")
lay("compiled.txt", thin.digest(b"a\nb\nd\n") + " set key batch\n")
taped.__file__, plan = top / "taped.py", top / "plan"
real = {"a": {"record": {}}}
lay("model/config.json", "{}")
whole = "run/all.py", top / "model", top / "all", "--spec", "bf16"
for code in 0, 1:  # A plan beside the build waits for emit, and an older one doesn't serve.
    (top / "go").unlink(missing_ok=True), lean.drop_early()
    building = start(*build)
    while not (lean.EARLY / "klt").exists():
        sleep(0.1)
    (work := top / f"work{code}").mkdir()
    early = [subprocess.Popen([lean.EARLY / x / "emit", "circuits", "a", "b", work]) for x in ("", "ahead")]
    sleep(1)
    assert not emit.exists() and [x.poll() for x in early] == [None, None]
    lay("go", str(code))
    assert [building.wait(), *(bool(x.wait()) for x in early)] == [code] * 3 and emit.exists() != code
    kit.settle(lean.BUILT)
    if not code:
        assert not rooms.unready(real) and (grounds := kit.grounds({}, partial(int)))
        taped.all_compiled(plan / "proof.jsonl", [plan / "0/tape"])
        assert (plan / "0/tape/addresses").read_text() == "set\n" and (plan / "proof.jsonl.moves").read_text() == "a\ntext\nb\nc\nd\n"
        lay("plan/proof.jsonl.moves", head)
assert grounds != kit.grounds({}, partial(int))
for new in {"index": 2}, {}:  # A link loses its label with its program.
    lay("link", '{"index":2,"written":3,"described":4}\nx')
    first_visit.name_index(top / "link", new)
    assert (top / "link").read_text() == '{"index":2}\nx'
refuses("No keys", taped.all_compiled, plan / "proof.jsonl", [plan / "0/tape"])
refuses("emit is missing", kit.planned, {}, top / "none", lean=lean.BUILT)
assert "emit" in rooms.unready(real) and not rooms.unready({"a": {"toy": True}})
ends(3, "lacks emit", *whole)
os.environ["KL"] = str(lean.BUILT)
ends(3, "lacks emit", *whole, "--lean")
del os.environ["KL"]
lay("go", "0")
ends(0, "trusted as they lie", *build)
lay("proved/out/aeneas/x", ""), lay("readable/check.sh", f"cd {top}; mv text readable/.lake")
lay("lean/tools/check.sh", "mv ../built .lake/build; echo '0 min  build: '")
ends(1, "as pinned", *build, "--checked")
lay("proved/pins", "library=" + subprocess.check_output(["sh", "-c", "sha256sum ./x | sha256sum"], cwd=top / "proved/out/aeneas", text=True))
afresh = lambda: [(top / x).rename(top / to) for x, to in (("lean/.lake/build", "built"), ("readable/.lake", "text")) if (top / x).exists()]
ends(1, "from nothing", *build, "--checked")
afresh()
for x in "readable/out", "lean/.lake/build":
    (top / x).mkdir(), ends(1, "from nothing", *build, "--checked"), (top / x).rmdir()
ends(0, "other sources in readable/", *build, "--checked")
assert (lean.BUILT / "checked").exists()
usual = (top / "bin/lake").read_text()
lay("bin/lake", '#!/bin/sh\n[ "$1" != build ]\n')
afresh(), ends(1, "but the proofs in", *build, "--checked")
assert not (lean.BUILT / "checked").exists()
lay("bin/lake", usual)
afresh(), ends(0, "wasn't run", *build, "--checked")
ends(3, "keep PK --own", "run/lean.py", "keep", plan, "--hiding", "--text")
ends(0, "klv", *build, "--klv")
assert not emit.exists() and not any(lean.EARLY.rglob("emit"))

# An offer has the files from the text, and klv's own stay unless the proofs are checked.
lay("plan/proof.jsonl", "{}\n"), lay("plan/proof.jsonl.thin", '{"toy":false}\n'), take(plan)
label = (ROOT / "plan/written.txt").read_text().split()[-4]
for x in "proof", "ranges":
    lay(f"listed/{x}.jsonl", "{}\n"), lay(f"listed/{x}.jsonl.thin", f'{{"toy":false,"written":"{label}"}}\n')
assert lean.closed(top / "listed")
(top / "listed/ranges.jsonl.thin").unlink()
assert not lean.closed(top / "listed")
home = lean.home_of(plan / "proof.jsonl.thin")[0]
lean.closed, lean.fits, lean.offers = lambda out: {"": ["set", "key"]}, bool, lambda x: ({x[0]: {"own": "a", "small": "b"}}, False, "set")
sys.argv[1:] = ["again"]


def offered(file, *how, **told):
    def run(words, env):
        calls.append(" ".join(["aside"] * (env["XDG_CACHE_HOME"] != os.environ["XDG_CACHE_HOME"]) + [x for x in words if x in ("keep", "--text", "again")]))
        calls[-1] == "keep --text" and sys.exit("0")
        return subprocess.CompletedProcess(words, 0)

    [x.unlink() for x in home.glob("[bk]*")]
    (home / file).touch(), (home / "own.json").write_text(json.dumps({"klv": lean.digest(lean.BUILT / "klv"), file: "0"} | told))
    calls, usual, subprocess.run = [], subprocess.run, run
    try:
        refuses(told.get("why", "0"), lean.offer, plan, top / "public", *how)
    finally:
        subprocess.run = usual
    return calls


assert offered("kept", why="lacks emit") == [] == lean.by_text(plan)
ends(0, "klv", *build)
aside = ["aside keep --text", "aside again"]
assert offered("kept") == aside == offered("kept", "--sums") and not lean.by_text(plan)
assert offered("bare") == ["keep", *aside] == offered("none", "--keep") and offered("none", why="isn't kept") == []
assert offered("bare", text=False) == ["keep --text"] and not lean.by_text(plan)
rooms.real = lambda out: [1]
lean.kernel.words, lean.lean, lean.pin_of = lambda *_: [0], lambda *_: pin, lambda *_: pin
for pin in lean.PINS[0], "0":  # They stand for a keep under listed digests alone.
    for text in False, True:  # Neither unchecked files count, nor the labels alone.
        offered("bare", text=text, done=[pin])
        assert lean.unkept(plan, "bare") and lean.passed(plan) != (pin == "0")
        (home / "bare").unlink()
        assert bool(lean.unkept(plan, "bare")) == (pin == "0" or not text)
klo = lean.digest(lean.BUILT / "klo")
old = {"together": "p", "klv": lean.digest(lean.BUILT / "klv"), "done": ["a", True], "roster": ["r"], "twin.bare done": ["a", "b", klo]}
(home / "tie").touch()
for less in {}, {"roster": ["s"]}, {"twin.bare done": ["a", "c", klo]}, {"twin.bare done": ["a", "b", "o"]}, {"together": False}, {"together": "q"}, {"text": True}, {"text": True, "hid": ["a"]}, {"take": True}:
    assert bool(lean.hidden(home, old | less, ["a", "b"], ["r"], "p")) == (not less)
assert lean.hidden(home, old | {"text": False, "hid": ["a", "b"]}, ["a"], ["s"], "p")
lean.kernel.labels, lean.fence = lambda *_: [f"{i:065}"[::-1] for i in range(8)], lambda *_: sys.exit("through")
lay("plan/proof.jsonl.moves.texts", f"\n{home.name}")
for at, i in lean.PLACES.items():
    for other in {}, {"written": "4"}, {"link": "link" not in at}, {"index": "x"}:
        lay(file := f"plan/{at}.jsonl.thin", text := json.dumps({"written": str(i), "link": "link" in at} | other))
        lean.LABELLED.append(thin.digest(text.encode()))
        refuses("another's label" if other else "through", lean.keep, plan)
    (top / file).unlink()
refuses("isn't listed", lean.from_text, plan, lean.closed(plan), [""], None, ())
lay("public/lean/a", ""), lay("public/lean/b", "")
assert offered("kept") == aside  # The verifier's programs are still due.
(lean.BUILT / "checked").write_text(lean.tools_sum() + "\nset\n")
assert offered("kept") == ["keep --text"]

# A no of the comparison lasts, and the text speaks for whole sets alone.
keys, notes = {x: ["hidden-8K", x] for x in ("to1K", "to4K", "to8K")}, {}
for x in keys:
    lay(f"set/{x}/proof.jsonl", "{}\n"), lay(f"set/{x}/proof.jsonl.thin", f'{{"toy":false,"x":"{x}"}}\n')
    lay(f"set/{x}/proof.jsonl.moves.texts", "\n" + (at := lean.home_of(top / f"set/{x}/proof.jsonl.thin")[0]).name)
    notes[x] = at / "own.json"
told = lambda key: [json.loads(x.read_text()).get(key) for x in notes.values()]
vars(lean).update(written=lambda _: "ab", par_sum=lambda _: "p", keep_one=lambda _, x, *more: notes[x])
lean.fence = lambda *_: [x.write_text(json.dumps(old | {"noes": []})) for x in notes.values()]
for said, left in ([], "p"), (["NO"], False), (None, None):
    lean.lean = lambda *_, failing: sys.exit("1") if said is None else failing.extend(said)
    refuses("1", lean.keep, top / "set") if said is None else lean.keep(top / "set")
    assert told("together") == [left] * 3 and all(told("roster")) == (said is not None)
lean.ThreadPoolExecutor.map = lambda *_: ()
for some, bare in (keys, True), ([*keys][1:], False), (keys, False):
    notes["to8K"].with_name("bare").touch() if bare else notes["to8K"].with_name("bare").unlink(missing_ok=True)
    words = lean.from_text, top / "set", {x: keys[x] for x in some}, [*some], None, ()
    refuses("2", *words) if bare else words[0](*words[1:])
    assert any(told("roster")) == (some == keys and not bare)

# Setup checks its proofs as clients do, with the listed programs, and lends its own only if these are lacking.
(home / "own.json").write_text(json.dumps({"text": False}))  # also behind a test of the labels alone
done = Namespace(returncode=0, stdout="proved verifier on all proofs")
vars(setup).update(room=Namespace(verifier=lambda _: [0, top / "bin/x"]), public=top / "public", whole=plan, toy=0, pinned=lambda _: {}, labelled=lean.closed, asked=lambda *_: done)
(top / "go").unlink(), lean.drop_early()
building = start(*build)  # It is awaited.
while not (lean.EARLY / "klt").exists():
    sleep(0.1)
Timer(1, lay, ("go", "0")).start()
setup.lowered, setup.BUILT = lambda _: emit.stat(), lean.EARLY
for laid in True, False:
    (staged := top / f"staged{laid}").mkdir()
    setup.door.relay, calls = lambda *x: laid and x[2] in calls, []
    setup.subprocess = Namespace(run=lambda words, **_: calls.extend(words) or done, STDOUT=0)
    setup.o = Namespace(unkept=False)
    laid or (lean.BUILT / "klv").unlink()  # The build has failed.
    laid or refuses("No proof leaves", setup.as_clients, staged)
    setup.o.unkept = not laid
    setup.as_clients(staged)
    assert ("--keep" in calls[-1:]) == laid and {"offer", f"KL={lean.BUILT}"} <= {*calls} and (staged / "lean/a").exists() == laid != (staged / lean.CACHE.name / "lean").exists()
print("ok")
