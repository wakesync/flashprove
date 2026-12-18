# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Handed folders, links and odd files change nothing of the user's: python3 tests/harm.py DIR"""

import io
import os
import resource
import shutil
import subprocess
import sys
import tarfile
import tempfile
from itertools import count
from pathlib import Path

__debug__ or sys.exit("This needs its asserts.")
ROOT = Path(__file__).resolve().parent.parent
top, stored, numbers = Path(sys.argv[1]).resolve(), ROOT / "examples/stored", count()
os.environ |= {"XDG_CACHE_HOME": f"{top}/cache", "XDG_STATE_HOME": f"{top}/state"}
os.environ.pop("ONE_USER", None)
os.environ.pop("PROVE_REPLACES", None)
resource.setrlimit(resource.RLIMIT_AS, (2**33, 2**33))
os.environ.setdefault("JOB_FOLDER", str(top))
(user := top / "user").mkdir(mode=0o755, parents=True)
for name in "file", "proof", "key", "log", "0", "pins", "due", "mine.jsonl":
    (user / name).write_text("mine")
seen = lambda: sorted((x.name, x.lstat().st_mode, x.is_file() and x.read_bytes()) for x in (user, *user.iterdir()))
before = seen()


def new():
    (folder := top / str(next(numbers))).mkdir()
    return folder


def refused(what, *words, says=""):
    done = subprocess.run(
        words if "/" in str(words[0]) else [sys.executable, *words[words[0] == "" :]],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=120,
    )
    said = done.stdout + done.stderr
    assert (
        0 < done.returncode < 100 and says in said and "\x1b" not in said and len(said) < 9999 and seen() == before
    ), (what, done.returncode, said[-999:])
    print("refused:", what, flush=True)


PLANTS = {
    "a link": lambda path: path.symlink_to(user / "file"),
    "a second name": lambda path: path.hardlink_to(user / "file"),
    "a link to nothing": lambda path: path.symlink_to(user / "new"),
}
ODD = {
    "a link": PLANTS["a link"],
    "a pipe": os.mkfifo,
    "endless": lambda path: path.symlink_to("/dev/zero"),
    "huge": lambda path: open(path, "wb").truncate(2**40),
    "deep": lambda path: path.write_text("[" * 2**20),
    "many lines": lambda path: path.write_text("{}\n" * 2**23),
    "empty": Path.touch,
    "escapes": lambda path: path.write_text('{"number": "\x1b[2J\\nPASSED' + "x" * 2**20 + '"}\n'),
    "a folder": Path.mkdir,
}

honest = shutil.copytree(stored / "given", top / "honest")
for name in (
    "proof",
    "receipts",
    "layout",
    "keep/weights.names",
    "keep/weights.proof",
    "keep/safeguard.proof",
    "keep/weights.link",
):
    for what, plant in ODD.items():
        if not name.endswith(("layout", "link")) or what in ("a link", "a pipe", "endless", "huge"):
            given = shutil.copytree(
                honest, new() / "given", copy_function=os.link, ignore=lambda at, _: [Path(name).name]
            )
            plant(given / name)
            role = ["--requests", stored / "requests"]
            os.environ["XDG_CACHE_HOME"] = str(given.parent)
            refused(f"{name}, {what}", "check.py", stored / "kit", stored / "ids", given, *role, "--toy", says="NO")
            what == "huge" and os.truncate(given / name, 0)
refused("endless receipts", ROOT / "verifier/target/release/verifier", stored / "kit/proof.thin", "/dev/zero", "--receipts", "/dev/zero", says="NO")
painted = shutil.copytree(stored / "kit", new() / "kit") / "proof.thin"
painted.write_text(painted.read_text().replace('"vocabulary":', '"vocabulary":"\\u001b[2J\\nyes' + "x" * 2**14 + '","was":', 1))
refused("a key with escapes", "fp", "spec", painted.parent, says="NO: vocab")
(painted := new() / "record").mkdir(), [shutil.copy(x, painted.parent) for x in ROOT.glob("examples/fastest.[mp]*")]
(painted / "settings.json").write_text('{"start": {}, "layers": [{"\\u001b[2J\\n- yes": {"boost": 2}}]}')
texts = painted.with_name("fastest.model"), "examples/fastest.constraints", painted.with_name("fastest.par")
refused("settings with escapes", "", "run/index.py", *texts, new() / "keys", "--from", painted.parent, says="NO: the setting ?[2J?- yes.boost")
refused("an error with escapes", "", "-c", "import own; raise ValueError(chr(27))", says="ValueError: ?")
receipt = (stored / "given/receipts").read_text()
given = shutil.copytree(stored / "given", new() / "given")
(given / "receipts").write_text(receipt.replace("{", '{"score": [0, 0, 1], ', 1))
refused(
    "a name twice",
    "check.py",
    stored / "kit",
    stored / "ids",
    given,
    "--requests",
    stored / "requests",
    "--toy",
    says="NO",
)

for what, entry in {
    "a way up": dict(name="../file"),
    "a whole path": dict(name=str(user / "file")),
    "a link": dict(type=tarfile.SYMTYPE, linkname=str(user / "file")),
    "a bomb": dict(size=2**29),
}.items():
    with tarfile.open(kit := new() / "kit.txz", "x:xz", preset=0) as packed:
        x = tarfile.TarInfo("x")
        [setattr(x, *pair) for pair in entry.items()]
        packed.addfile(x, io.BytesIO(bytes(x.size)))
    refused(f"a packed kit with {what}", "check.py", kit, stored / "ids", stored / "given", "--requests", stored / "requests", says="NO")
(kit := shutil.copytree(stored / "kit", new() / "kit") / "facts").write_text(
    kit.read_text().replace('"program": "', f'"program": "{user}/../user", "was": "')
)
refused(
    "a kit that names Lean's folder",
    "check.py",
    kit.parent,
    stored / "ids",
    stored / "given",
    "--requests",
    stored / "requests",
    "--toy",
    says="NO",
)
for name, mode, says in ("note", 0o666, "Other accounts"), (".facts", 0o600, "no file of a key"):
    with tempfile.TemporaryDirectory(dir="/dev/shm") as shared:
        os.chmod(shared, 0o755), (own := shutil.copytree(stored / "kit", Path(shared, "kit")) / name).touch(), own.chmod(mode)
        refused(f"a key with {name}", "check.py", own.parent, stored / "ids", stored / "given", "--once", "--toy", says=says)
for name in "note", "a.note":
    (own := shutil.copytree(stored / "kit", new() / "kit") / name).write_text("see" + " " * 60 + "below\nPASSED\n" + "x" * 2**14)
    refused(f"lines in {name}", "check.py", own.parent, stored / "ids", given, "--requests", stored / "requests", "--toy", says="notes: see below\n    PASSED\n    x")
(own := shutil.copytree(stored / "kit", new() / "kit") / "x").symlink_to("/proc/self/cwd/x")
refused("a key with a link", "check.py", own.parent, stored / "ids", stored / "given", "--once", "--toy", says="is a link")
(own := new() / ("0" * 64)).symlink_to(honest)
refused("a link with a batch's name", "check.py", stored / "kit", stored / "ids", own, "--requests", stored / "requests", "--toy", says="another batch's name")
refused("a way that ends early", "", "-c", f"import own; own.sheltered('{new()}/x/y', there=True)", says="isn't there")
for what, plant in ("open", lambda path: path.mkdir() or path.chmod(0o777)), (
    "linked",
    lambda path: path.symlink_to(user),
):
    plant((cache := new()) / "proved-inference")
    os.environ["XDG_CACHE_HOME"] = str(cache)
    refused(
        f"an {what} cache",
        "check.py",
        stored / "kit",
        stored / "ids",
        stored / "given",
        "--requests",
        stored / "requests",
        "--toy",
        says="ther",
    )

subprocess.run([sys.executable, "own.py", began := new()], cwd=ROOT, check=True)
(handed := shutil.copytree(began, new() / "copy") / "private/served/venv/bin").mkdir(parents=True)
(handed / "python").write_text(f"#!/bin/sh\ntouch {user}/ran\n")
(handed / "python").chmod(0o755)
(handed.parents[3] / "pins").touch()
for folder in handed.parents[3], user:
    for words in (
        ["run/write.py", "serve", folder],
        ["run/write.py", "lay", user, folder],
        ["check.py", folder],
        ["erase.py", folder],
        ["run/service.py", folder, new()],
        ["check.py", stored / "kit", stored / "ids", honest, "--requests", stored / "requests", "--lean", folder],
        ["run/ask.py", folder, user / "file", new()],
        ["run/toy.py", "make", folder, "--fastest"],
        ["run/kit.py", "rooms", folder, new()],
        ["examples/toy.py", folder],
    ):
        refused(f"{words[0]} in {folder.name}", "", *words, says="wasn't begun here")
(began / "private").mkdir(mode=0o700), (served := began / "private/served").symlink_to(handed.parents[1])
refused("a stranger's writer", "", "run/write.py", "serve", began, says="don't run")
served.unlink(), (shutil.copytree(handed.parents[1], served) / "config.json").touch()
refused("a checkpoint's writer", "", "run/write.py", "serve", began, says="don't run")
shutil.rmtree(served.parent)
(began / "open").touch(), (began / "open").chmod(0o666), began.chmod(0o755)
refused("a file that others can change", "erase.py", began, says="others can change it")
(began / "open").unlink(), began.chmod(0o700)
(began / "due").symlink_to(user / "file")
(began / "due.lock").symlink_to(user / "file")
refused("a linked list", "erase.py", began, says="stays as it is")
(began / "behind").symlink_to(user)
refused("erasing behind a link", "", "-c", f"import erase; erase.erase('{began}/behind/file')", says="behind a link")
os.environ["XDG_CACHE_HOME"] = f"{top}/cache"
with tempfile.TemporaryDirectory(dir="/dev/shm") as shared:
    os.chmod(shared, 0o777)
    (way := new() / "way").symlink_to(shared)
    (tree := new() / "tree").mkdir(), tree.with_name(".cargo").mkdir()
    tree.with_name(".cargo").joinpath("config.toml").write_text(f'[build]\nrustc-wrapper = "{handed}/python"\n')
    subprocess.run(
        ["cp", "-r", "--parents", *"build.sh rust-toolchain.toml VERSION client/src client/kits.txt third_party".split(), tree],
        cwd=ROOT,
        check=True,
    )
    (tree / "client/src/road/main.rs").write_text("no program")
    refused("settings above the tree", tree / "build.sh", "road", says="error")
    (closed := new()).chmod(0o700)
    (closed / "way").symlink_to(shared)
    for way in Path(shared), way, closed / "way", Path(f"{closed}{'/..' * 40}{shared}"):
        refused("a folder that others can swap", "", "run/door.py", user, way / "spool", says="Other accounts")
        refused(
            "a plan that others can swap",
            "kit.py",
            "plan",
            ROOT / "examples",
            way / "plan",
            "--toy",
            says="Other accounts",
        )
        refused(
            "Lean's programs that others can swap",
            "/usr/bin/env",
            "-uKL",
            f"XDG_CACHE_HOME={way}",
            sys.executable,
            "run/lean.py",
            "keep",
            user,
            says="Other accounts",
        )
        refused(
            "a program that others can swap",
            "",
            "-m",
            "plan.master",
            stored / "kit/proof.thin",
            way / "program",
            says="ther accounts",
        )
        refused(
            "lines that others can swap",
            "check.py",
            stored / "kit",
            stored / "ids",
            honest,
            "--committed",
            way / "lines",
            says="Other accounts",
        )
(public := new() / "lines").symlink_to(user / "file")
for role in "--committed", "--requests":
    refused("lines behind a link", "check.py", stored / "kit", stored / "ids", honest, role, public, "--toy", says="symbolic links")
(public := new() / "settings.json").symlink_to(user / "file")
refused("linked settings", "", "-c", f"from run.kit import copied; copied('{public.parent}')", says="symbolic links")
public.rename(public.with_name("proof.jsonl.thin"))
refused("a plan with a link, for Lean", "", "run/lean.py", "keep", public.parent, says="no plain file")
(room := new() / "\x1b[2J").mkdir(), (room / "proof.jsonl").touch()
refused("a room with escapes in its name, for Lean", "", "run/lean.py", "keep", room.parent, says="no plain file")
(model := new() / "model").write_text('{"function": "exact"}')
refused("a plan in a used folder", "kit.py", "plan", model, user, "--toy")
model.write_text('{"function": "exact", "safeguard": {"token_bytes": "%s"}}' % (name := "ab" * 32))
model.with_name(name).symlink_to("/dev/zero")
refused("endless tokens beside a record", "kit.py", "plan", model, new(), "--toy", says="symbolic links")
refused("batches in a used folder", "batches.py", stored / "kit/proof.thin", stored / "requests", user)
refused("a spec into a used folder", "", "-m", "statement.specified", "lower", "examples/maverick-bf16.model", user)
for act in (
    f"rm {user}/file",
    f"echo > {user}/log",
    f"mv {user}/key {began}",
    f"ln -s {user} {began}/x; touch {began}/x/new",
):
    refused(f"{act.split()[0]} behind the fence", "own.py", began, "--", "sh", "-c", act)
refused(
    "a folder's removal",
    "",
    "-c",
    f"import os, shutil; os.environ.pop('JOB_FOLDER', 0); import own; own.SCRATCH.clear(); shutil.rmtree('{user}', True)",
    says="no scratch",
)
refused(
    "a file that is shut away",
    "",
    "-c",
    f"import own; own.shut_out({{own.Path('{user}')}}, []); open('{model}'); open('{user}/key')",
    says="key",
)
refused("a test in a used folder", "own.py", "--scratch", ROOT / "tests", says="is in use")
refused(
    "a test in Python too",
    "/usr/bin/env",
    "PYTHONPATH=.",
    sys.executable,
    "tests/tick.py",
    ROOT / "tests",
    says="is in use",
)
refused(
    "its removal",
    "",
    "-c",
    f"import own, subprocess, sys; own.shut_out({{own.Path('{user}')}}, [own.Path('{top}')]); sys.exit(subprocess.call(['rm', '{user}/key']))",
    says="key",
)
(lone := new() / "tests").mkdir(), shutil.copy(ROOT / "own.py", lone.parent)
(lone / "lone.py").write_text(f"import os, own\nraise SystemExit(os.system('echo > {user}/log') > 0)")
refused(
    "a test by itself",
    "/usr/bin/env",
    "-u",
    "JOB_FOLDER",
    f"PYTHONPATH={lone.parent}",
    sys.executable,
    lone / "lone.py",
)
with tempfile.TemporaryDirectory(dir="/dev/shm") as far:
    Path(far, "mine").write_text("mine")
    refused("a named file", "", "-m", "plan.master", stored / "kit/proof.thin", f"{far}/mine", says="exists")
    refused("its removal", "", "-c", f"import os, own; os.remove('{far}/mine')", says="exists")
    Path(far, ".own").write_bytes(bytes(16))
    refused("under a bare mark", "", "-c", f"import own; open('{far}/mine', 'w')", says="exists")
with tempfile.TemporaryDirectory(dir="/dev/shm") as far:
    model.write_text('{"function": "exact", "for_tests": true}')
    refused("a plan begins its folder first", "kit.py", "plan", model, f"{far}/plan")
    subprocess.run([sys.executable, "-c", f"import own; own.begun(own.Path('{far}/plan'))"], cwd=ROOT, check=True)
refused("no asserts", "", "-O", "kit.py", says="asserts")

subprocess.run(
    [sys.executable, "tests/tick.py", tick := new() / "a b;c", "--cards", "1"],
    cwd=ROOT,
    check=True,
    env=os.environ | {"PYTHONPATH": "."},
    stdout=subprocess.DEVNULL,
)
refused(
    "a proof over a file",
    ROOT / "cpu/prove",
    tick / "setup",
    user / "proof",
    "--keep",
    new(),
    "--test-keys",
    says="already",
)
for what, plant in PLANTS.items():
    for name in "proof", "weights.head":
        plant((keep := new()) / name)
        refused(
            f"the prover's {name}, {what}",
            ROOT / "cpu/prove",
            tick / "setup",
            keep / "proof",
            "--keep",
            keep,
            "--test-keys",
            says="stays as it is",
        )
    with tempfile.TemporaryDirectory(dir="/dev/shm") as shared:
        for proof in Path(shared, "proof"), Path(f"/dev/..{new()}/proof"):
            proof.symlink_to(user / "file")
            refused(
                "the prover's proof below /dev",
                ROOT / "cpu/prove",
                tick / "setup",
                proof,
                "--keep",
                new(),
                "--test-keys",
                says="stays as it is",
            )
    plant(path := new() / "program")
    refused(f"a program, {what}", "", "-m", "plan.master", tick / "setup", path, says="stays as it is")
with tempfile.TemporaryDirectory(dir="/dev/shm") as keep:
    os.chmod(keep, 0o777), (closed / "keep").symlink_to(keep)
    groups = {*os.getgroups(), *[1] * (os.geteuid() == 0)} - {os.getegid()}
    for way in keep, f"{closed}{'/..' * 40}{keep}", closed / "keep", *groups:
        if way in groups:
            os.chown(keep, -1, way), os.chmod(way := keep, 0o770)
        refused(
            "the prover's folder, open",
            ROOT / "cpu/prove",
            tick / "setup",
            f"{way}/proof",
            "--keep",
            way,
            "--test-keys",
            says="ther accounts",
        )
        refused(
            "the verifier's too",
            ROOT / "verifier/target/release/verifier",
            tick / "program",
            "--tape",
            way,
            says="ther accounts",
        )
(path := new() / "program.jsonl").symlink_to(user / "mine.jsonl")
refused("a program, a link of its kind", "", "-m", "plan.master", tick / "setup", path, says="stays as it is")
setup = [ROOT / "cpu/prove", tick / "setup", (keep := new()) / "proof", "--keep", keep]
setup[2].touch(), setup[2].chmod(0o644)
subprocess.run(setup, check=True, stdout=subprocess.DEVNULL)
assert all(x.stat().st_mode & 0o77 == 0 for x in keep.rglob("*"))
setup[2].unlink()
refused("a second setup", *setup, says="empty folder")
(key := new() / "key").write_bytes(bytes(104) + b"marked".ljust(72, b"\0"))
for more in ("--keep", key.parent), ("--weights-key", key), ("--master-key", key):
    refused("a marked key", *setup[:4], new(), *more, says="real key")
(bill := new() / "bill").touch(), bill.chmod(0o666)
with open(bill) as early:
    subprocess.run([ROOT / "verifier/target/release/verifier", tick / "program", "--tape", bill.parent])
    assert bill.read_text() and not early.read() and bill.stat().st_mode & 0o77 == 0
(tick / "up").write_text((tick / "setup").read_text().replace('"stack":"weights"', '"stack":"../user/weights"'))
(tick / "pads").write_text(
    (tick / "setup").read_text().replace("{", '{"config":{"padding":{"x":{"file":"../user/key"}}},', 1)
)
refused(
    "a padded file that leaves its folder",
    ROOT / "cpu/prove",
    tick / "pads",
    (keep := new()) / "proof",
    "--keep",
    keep,
    says="no such file",
)
refused(
    "a stack that leaves its folder",
    ROOT / "cpu/prove",
    tick / "up",
    (keep := new()) / "proof",
    "--keep",
    keep,
    says="no such stack",
)
print("ok")
