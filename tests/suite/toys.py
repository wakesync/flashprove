# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Toys from key to verdict, by both provers under the same PRF keys and seeds, which are drawn here and differ from one another.

    python3 tests/suite/toys.py key NAME      plans the key, and prints its folder
    python3 tests/suite/toys.py cpu NAME      proves by cpu/prove, asks check.py with Lean, and prints the folder
    python3 tests/suite/toys.py cards NAME    proves by build/prove --strict, which must write the same bytes (cards.py)

NAME[/ROOM] is one of tests/recorded.py, also with the words eight (cards) and real (work, positions and tails), or member:NAME of tests/joined.py.
The folder is laid like examples/stored. given and other are batches on the first copy, and linked is one on a later copy, with links, root and twin.
The files requests, committed, receipts and openings (as the prover wrote them), ids and seed are given's; the others' have their names ahead.
With XDG_CACHE_HOME=$(realpath FOLDER/cache) check.py finds what Lean has kept.
KL names Lean's programs. Results stay in out/ until a source or build changes.
"""

import fcntl
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from hashlib import blake2b
from inspect import getsource
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path[1:1] = str(ROOT), str(ROOT / "tests")
import joined
import kit
import recorded
import far_tokens, whole  # recorded takes them late, and the mark must have them
from functions.ends import revealed
from plan import common, members
from plan.first_visit import VERIFIER, header_of
from record import STACKS, digest
from run.seeds import H

KL = Path(os.environ.get("KL", "")).resolve()
CPU, BATCHES = ROOT / "cpu/prove", {"given": "keep", "other": "keep", "linked": "later"}
REAL = dict(work=10, lanes_work=18, draw_work=21, position_bits=108, weight_tails=8192, root_points=5)
EIGHT = dict(second_running=458752, index_running=458752)
ONE = '{"prompt": [0], "reply": [0], "seed": "%064d", "temperature": 0}\n' % 0


def run(*words, **more):
    if (done := subprocess.run([*map(str, words)], cwd=ROOT, stdout=subprocess.PIPE, text=True, **more)).returncode:
        sys.exit(f"exit {done.returncode}: {' '.join(map(str, words))}\n{done.stdout[-1000:]}")
    return done.stdout


def link(path, to):
    path.symlink_to(os.path.relpath(to, path.parent))


def anew(folder):
    folder.exists() and shutil.rmtree(folder)
    folder.mkdir()
    return folder


def kept(folder, make, *grounds):
    """Makes the folder anew unless its mark fits. Returns the mark, which is new then."""
    folder.parent.mkdir(parents=True, exist_ok=True)
    with open(f"{folder}.mark", "a+") as mark:
        fcntl.flock(mark, fcntl.LOCK_EX)
        mark.seek(0)
        if not ((old := mark.read()).startswith(new := digest(*grounds)) and folder.exists()):
            mark.truncate(0)
            make(anew(folder))
            mark.write(old := new + os.urandom(8).hex())
        return old


def plan_record(name, out):
    model, small, words = recorded.described("-".join(x for x in name.split("-") if x not in ("eight", "real")))
    model["settings"] = out / "made"
    if "-eight" in name:
        model, small = model | dict(cards=8, slots=4), small | EIGHT
        recorded.ints.SIZES["small"][0]["width"] = 1024
    if "-real" in name:
        model, small = model | dict(work=23), small | REAL
    model["settings"].mkdir()
    recorded.write(name, model, words)
    kit.plan(model, out / "plan", partial(lambda *x: recorded.planner(small, words, *x), model))


class Key:
    def __init__(self, name):
        (KL / "klt").exists() or sys.exit("not run without KL")
        re.fullmatch(r"(member:)?\w[\w-]*", name) or sys.exit(__doc__)
        self.member = name.removeprefix("member:") * (":" in name)
        top = joined.OUT if self.member else recorded.OUT / name
        self.plan, self.made = top / "plan", top / "made" / self.member
        self.home = self.plan / str(self.member and 1 + joined.MEMBERS.index(self.member) or 0)
        self.asks = ["--toy", "--lean", "needed"] * ("judge" not in name)  # check.py takes a judge only beside the served key.
        self.shared = ROOT / "out/suite" / top.name
        self.top = self.shared / self.member
        tests = {Path(getattr(x, "__file__", None) or "/") for x in sys.modules.values()}
        tests = sorted(x for x in tests if x.parent in (ROOT / "tests", ROOT / "tests/long"))
        words = [os.environ.get(x) for x in ("TINY", "CELLS", "JOIN", "SET")] * bool(self.member)

        def plan(out):
            run(sys.executable, joined.__file__, KL) if self.member else plan_record(name, out)
            "chain" in header_of(kit.batches(self.plan)[0])["config"] or kit.apart(self.plan, KL, *[True] * name.startswith("long"))

        kit.settle(KL)
        self.mark = kept(top, plan, kit.grounds(REAL | EIGHT, partial(int)), *tests, VERIFIER, getsource(plan_record), getsource(plan), words)
        self.function = json.loads((self.plan / "record/record.json").read_text())["function"]
        self.rooms = [x.removesuffix("proof").rstrip("/") for x in members.served(self.plan, self.home)] if self.member else kit.kernel.batches(self.plan)

    def program(self, name):
        return members.own(self.plan, self.home, name)

    def index(self, name):
        found = common.indexes(self.plan)
        return found.get(self.plan / f"{name}.jsonl") or found.get(self.plan / f"0/{name}.jsonl")

    def lay(self, out, room=None):
        """The weights with the circuits."""
        out.mkdir()
        for path in *self.made.iterdir(), *self.home.glob("tape*"), *self.home.glob("words"):
            link(out / path.name, path)
        (out / "tape").exists() or room is None or link(out / "tape", self.plan / room / "0/tape")

    def steps(self):
        """Programs without clients, in rounds: name, folder of keys, the second one."""
        twin, guard = (self.home / "twin.jsonl").exists(), lambda x, y, at, more="": [(x, at + more), (y, f"{at}/guard{more}")]
        yield guard("master", "guard.master", "keep", "/master") + [("root.master", "apart/master")] * twin
        yield [*guard("setup", "guard.setup", "keep"), *guard("setup", "guard.setup", "later")] + [("root.setup", "apart"), ("root.setup", "apart.later")] * twin
        yield guard("ranges", "guard", "keep") + [("root", "apart")] * twin
        yield guard("link", "guard-link", "later") + [("root-link", "apart.later")] * twin
        yield [("twin", "keep", "apart")] * twin


def draw(site):
    for at in "keep", "keep/guard", "apart":
        (site / at / "master").mkdir(parents=True)
        (later := site / at.replace("keep", "later").replace("apart", "apart.later")).mkdir()
        link(later / "master", site / at / "master")
        for home in site / at, site / at / "master", later:
            (home / "key").touch(0o600)
            (home / "key").write_bytes(os.urandom(32) + b"keyed streams".ljust(72, b"\0") + b"toy".ljust(72, b"\0"))
    (site / "seed").write_text(os.urandom(32).hex())
    (site / "one").write_text(ONE)


def on_cpu(function, program, proof, seed, keep, second, requests, *more):
    """This prover hashes seed and requests to its key. It gets what the GPU prover hashes as its seed, and finds no requests at that moment."""
    keys = [(x / "key").read_bytes()[:32] if x else bytes(32) for x in (keep, second)]
    asked = requests.read_bytes() if requests else b""
    plan = header_of(program).get("plan") or H(9, program.read_bytes()).hex()
    with TemporaryDirectory(dir=proof.parent) as work, open(f"{work}/requests", "wb") as late:
        Path(work, "seed").write_bytes(bytes.fromhex(seed) + b"".join(keys) + blake2b(asked).digest()[:32] + plan.encode() + b"0")
        words = "--weights-key", keep / "key", "--master-key", next(keep.glob("master/key"), keep / "key"), "--seed", f"{work}/seed"
        words += "--model", f"functions/{function}/model.py", "--replay", work, *["--requests", late.name] * bool(requests)
        try:
            fcntl.fcntl(late, fcntl.F_SETLEASE, fcntl.F_WRLCK)  # An open waits for this, behind the look at the size.
        except OSError:
            sys.exit("not run without leases on files")
        with ThreadPoolExecutor() as pool:
            job = pool.submit(run, CPU, program, proof, "--keep", keep, *["--second", second] * bool(second), *words, *more)
            while fcntl.fcntl(late, fcntl.F_GETLEASE) == fcntl.F_WRLCK and not job.done():
                time.sleep(0.01)
            late.write(asked), late.close(), job.result()


def outputs(at, *kinds):
    return [x for kind in kinds for x in (f"--{kind}", at.replace("*", kind))]


def indexed(key, prover, out):
    def one(name, program):
        (out / name).mkdir(parents=True)
        (out / f"{name}.seal").write_bytes(kit.committed(key.plan, program, out / name, prover))

    with ThreadPoolExecutor() as pool:
        [*pool.map(one, *zip(*{name: x for x, name in reversed(common.indexes(key.plan).items())}.items()))]


def commit(key, site, weights, indexes, prove):
    """All but batches, under the keys in SITE."""

    def step(name, keep, second=None):
        more = ["--index", indexes / own] if (own := key.index(name)) else []
        more += ["--check"] * ("." not in name and name not in ("master", "setup")) + outputs(f"{site}/twin.*", "receipts", "openings") * bool(second)
        seed, proof = H(26, f"{(site / 'seed').read_text()}{name}{keep}".encode()).hex(), site / f"{name}.{keep.replace('/', '.')}.proof"
        prove(key.program(name), proof, seed, site / keep, second and site / second, second and site / "one", "--weights", weights, *more)

    with ThreadPoolExecutor() as pool:
        [[*pool.map(lambda x: step(*x), steps)] for steps in key.steps()]


def words(key, site, copy, room):
    """The program of a batch, both folders of keys, and the index's name."""
    name = f"{room}/proof".lstrip("/")
    return key.program(name), site / copy, site / copy / "guard", key.index(name)


def heads(**files):
    return [x for stack, at in files.items() for x in ("--head", f"{stack}={at}", "--names", f"{stack}={at.with_suffix('.names')}")]


def tell(out, name, program, files):
    """The prover's receipts and openings move out of the folder, and the clients' lines come."""
    ahead = f"{name}." * (name != "given")
    receipts, openings = ((out / name / x).rename(out / f"{ahead}{x}") for x in ("receipts", "openings"))
    more = *heads(**files), *(y for x in (out / name).glob("layout") for y in ("--layout", x)), "--openings", openings
    said = run(VERIFIER, program, out / name / "proof", "--toy", "--seal", program.with_suffix(".seal"), *more)
    lines = revealed.told(map(json.loads, open(receipts)), openings.read_text(), said)
    (out / name / "receipts").write_text("".join(json.dumps(x) + "\n" for x in lines))
    (out / f"{ahead}committed").write_text(revealed.every(openings.read_text(), said))


def hand(out, name, site, copy, program):
    """Lays what a client gets of the proof, receipts and openings in OUT/NAME."""
    ahead, homes = f"{name}." * (name != "given"), {"weights": copy, "safeguard": f"{copy}/guard"}
    (keep := out / name / "keep").mkdir()
    program == "proof" or (out / name / "total").touch()
    for stack, (first, later) in STACKS.items():
        shutil.copy(site / homes[stack] / f"public/{stack}.names", keep)
        shutil.copy(*site.glob(f"{first}.keep*.proof"), keep / f"{stack}.proof")
        copy == "keep" or shutil.copy(*site.glob(f"{later}.later*.proof"), keep / f"{stack}.link")
    ids = {x: (site / homes[x] / f"public/{x}.id").read_bytes().hex() for x in homes}
    if copy != "keep" and (twin := site / "twin.keep.proof").exists():
        ids["root"] = (site / "apart/public/safeguard.id").read_bytes().hex()
        files = "root.apart.proof", "apart/public/safeguard.names", "ranges.keep.proof", "keep/public/weights.names"
        [shutil.copy(site / x, keep / y) for x, y in zip(files, ("root.proof", "root.names", "twin.proof", "twin.names"))]
        both = heads(weights=keep / "twin.proof", safeguard=keep / "root.proof")
        said = run(VERIFIER, out / "kit/twin.thin", twin, "--toy", *both, "--openings", own := site / "twin.openings")
        (keep / "twin.receipt").write_text(json.dumps(*revealed.told(map(json.loads, open(site / "twin.receipts")), own.read_text(), said)) + "\n")
        run(VERIFIER, out / "kit/root-link.thin", site / "root-link.apart.later.proof", "--toy")
        shutil.copy(twin, keep / "twin.proof")
    (out / f"{ahead}ids").write_text(json.dumps(ids) + "\n")
    tell(out, name, out / f"kit/{program}.thin", {x: keep / f"{x}.{'proof' if copy == 'keep' else 'link'}" for x in homes})


def judge(out, name, *more):
    ahead = f"{name}." * (name != "given")
    words = out / "kit", out / f"{ahead}ids", out / name, "--committed", out / f"{ahead}committed", *more
    env = os.environ | {"XDG_CACHE_HOME": str(x.resolve()) for x in out.glob("cache")}
    done = subprocess.run([sys.executable, ROOT / "check.py", *words], stdout=subprocess.PIPE, text=True, env=env)
    print(name, done.stdout.splitlines()[-1], file=sys.stderr)
    done.returncode == 6 or sys.exit(done.stdout)


def cpu(key, room):
    def first(out):
        draw(out / "drawn"), key.lay(out / "weights")
        commit(key, shutil.copytree(out / "drawn", out / "site", True), out / "weights", indexes, partial(on_cpu, key.function))

    def kits(out):
        run(sys.executable, "kit.py", "make", key.plan, indexes, out / "kit")
        run(sys.executable, "run/lean.py", "keep", key.plan, env=os.environ | {"XDG_CACHE_HOME": str(out)})

    def batch(out, name):
        ahead, site = f"{name}." * (name != "given"), shutil.copytree(once / "site", out / f"work/{name}", True)
        program, *keys, index = words(key, site, BATCHES[name], room)
        asked = [{x: r[x] for x in r.keys() - {"number", "extra"}} for r in map(json.loads, open(key.made / "requests"))]
        if ahead:
            asked = [r | {"reply": r["reply"][: i % 3 : -1], "seed": os.urandom(32).hex()} for i, r in enumerate(asked[::-1], len(name))]
        (site / "asked").write_text("".join(json.dumps(r) + "\n" for r in asked * (1 + 7 * ("-eight" in key.top.name))))
        more = [*key.made.glob("prompt"), *[program] * ("judge" in key.top.name)]
        run(sys.executable, "batches.py", program, site / "asked", site / "batches", *more)
        shutil.copy(site / "batches/0", requests := out / f"{ahead}requests")
        (out / f"{ahead}seed").write_text(seed := os.urandom(32).hex())
        (out / name).mkdir()
        files = "--index", indexes / index, "--weights", out / "weights", "--check", *outputs(f"{out}/{name}/*", "receipts", "openings", "layout")
        on_cpu(key.function, program, out / name / "proof", seed, *keys, requests, *files)
        hand(out, name, site, BATCHES[name], "total" if "total" in room else "proof")

    def batches(out):
        key.lay(out / "weights", room)
        link(out / "kit", made / "kit" / room.removesuffix("-total")), link(out / "cache", made)
        with ThreadPoolExecutor(int(os.environ.get("ABREAST", 3))) as pool:
            [*pool.map(partial(batch, out), BATCHES)]
        shutil.rmtree(out / "work")
        [judge(out, name, *key.asks) for name in BATCHES if key.asks]

    room in key.rooms or sys.exit(f"The rooms are {key.rooms}")
    indexes, made, once = key.shared / "index", key.shared / "kits", key.top / "once"
    mark = kept(indexes, partial(indexed, key, CPU), key.mark, CPU)
    with ThreadPoolExecutor() as pool:
        more = pool.submit(kept, made, kits, mark, VERIFIER, ROOT / "run/lean.py", KL / "klo")
        mark = kept(once, first, mark, Path(__file__), *sorted(ROOT.glob("cpu/*.py")))
    kept(out := key.top / room / "cpu", batches, mark, more.result(), ROOT / "batches.py", ROOT / "check.py", ROOT / "client/target/release/road")
    return out


if __name__ == "__main__":
    if len(sys.argv) < 3 or sys.argv[1] not in ("key", "cpu", "cards"):
        sys.exit(__doc__)
    if sys.argv[1] == "cards":
        os.execv(sys.executable, [sys.executable, Path(__file__).with_name("cards.py"), "toy", *sys.argv[2:]])
    signal.signal(signal.SIGIO, signal.SIG_IGN)
    name, _, room = sys.argv[2].partition("/")
    said, sys.stdout = sys.stdout, sys.stderr
    key = Key(name)
    print(cpu(key, room or key.rooms[0]) if sys.argv[1] == "cpu" else key.plan, file=said)
