# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes Lean's verifier klv ready for check.py, which then asks it for every verifier key (VK) whose prover key (PK) is kept.

    python3 run/lean.py build [SOURCE] [--klv | --checked]   builds klv from its source, which checks all proofs there, and then emit; SOURCE is lean/ in or beside this tree
    python3 run/lean.py keep PK [DIGEST ...] [--hiding | --text] [--length-keys A,B] [--index-records FOLDER]   lets Lean check the schedules (not with --text), and keeps what checks need
    python3 run/lean.py keep PK --own [--hiding] [--text] [--index-records FOLDER]   the same for keys that were made here, on their own digests; all parts must pass
    python3 run/lean.py rooms PK SETTINGS [--length-keys ...]   plans the keys for long requests here, and keeps them with --hiding
    python3 run/lean.py beside PK ... [links=N,...] [safeguards=own]   checks that the keys of all sites that share PRF keys or a root hide together, one PK a site, with so many links each; setup calls this
    python3 run/lean.py take VK FILE DIGEST [PROGRAM]   takes on trust what the same build has kept, written or held elsewhere
    python3 run/lean.py offer PK PUBLIC [--keep|--sums]   lays the small files for clients' quick first checks in PUBLIC/lean; setup calls this
    python3 run/lean.py accept HOME|VK PUBLIC            takes these on trust, or anew, for this home alone, or for checks under VK without a home; opening a home, or fp verify-commitment, does so too

PK is by kit.py plan --lean, and the provider proves with it. For keep it may be anyone's, if its schedules' digest is in plan/pinned.py; a given digest trusts their author (guide/known-limits.md, 2). A provider proves only with its own.
Each length key and each total program has its own digest of schedules and kept file, and keep ends with Lean's check that they stand on the same commitments, which name no other spec. With --length-keys it keeps these alone. A call without it keeps the rest, and makes that check. Programs are checked side by side, as far as the memory goes (plan/common.py). A refused program doesn't stop the others. PROGRAM names it as VK does, such as total or ROOM.proof.
Only the first check on a copy of the weights reads the large file "kept". Length keys share one, "base", beside a small file "own" for each. It may be deleted then, and keep makes it again, for those that --length-keys names. A home with taken files then goes by those, unless check.py --lean names the kept ones' folder.
Lean also checks the record of each index, which lies beside the program or in FOLDER. Until there is one, keep stops at the file "bare", and a later call goes on from there.
Lean ties the programs to the spec, which only a toy may lack.
A judge's PK is kept as any other, ahead of those that it serves. A twin is kept beside the batch's file, in a file of that name, if its digest is listed or given too.
run/lean.sums has the digests of emit's files and index records, not of held files. Take DIGEST from there, and not from whoever hands the file over.
The file roster names the programs that passed this check, behind --text those of the text's set. Take each key's own, then base for one of them, then roster.
offer takes a kept PK, or keeps it with --keep, and lays only files that run/lean.sums lists. With --sums it prints their lines instead. It takes only a PK of your own or of run/plans.sums. accept takes all that the home's key needs or nothing, if the list is of this build and names them for its programs.
A linked key has one more such file, for its twin. Without it the others still serve, and Lean speaks on the batches alone.
keep --text serves keys in plan/written.txt, under listed digests alone. This script tests these and compares the labels. The program emit writes the files from readable/, as the lists have them, and checks circuits and index records. Whole sets get a roster without klr. Its files replace klv's own, and count as taken on trust, not as kept, unless build --checked has checked the proofs there, from nothing and without parts (readable/README.md has the cost). The claims rest on three checks: it runs lean/tools/check.sh and readable/check.sh, and proved/check.sh is to be run behind it. offer calls keep --text, short of that check in a cache of its own (text), so that klv's files stay. Planning takes emit too, but for toys. build --klv leaves it out and removes a built one; that does for accept, take and a plain keep.
If proved/build.sh lower has run, as in build, keep also lowers each kept file to the programs that the verifier needs. offer and accept carry those that proved/programs.sums lists, and accept needs no klv for that.
rooms takes the words of run/long/setup.py plan, and needs only the public settings.json. The same call goes on behind what is done.
--hiding also runs Lean's check of completeness and zero knowledge, which check.py doesn't need; with --text it only asks that an earlier call passed it. The variable KL names a folder with programs that are already built, which are trusted like a build of your own, and so are files checked, lean.sums and programs.sums there.
"""

import os
import sys

if (
    __name__ == "__main__" and os.environ.pop("PYTHONPATH", None) is not None
):  # No module comes from the caller's folders.
    os.execv(sys.executable, sys.orig_argv)
import atexit
import ctypes
import fcntl
import hashlib
import json
import lzma
import re
import resource
import shlex
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor, wait
from contextlib import suppress
from functools import cache, partial
from itertools import islice
from pathlib import Path
from tempfile import TemporaryDirectory, mkdtemp
from threading import Lock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from check import CACHE, PROVED, REFUSED, SUMS, batch_programs, locked, packing, small_twins, stand_in, twin_of
from functions.ends.shape import Shape
from own import No, begun, fence, handed, loads, private, sheltered, taken, usage
from plan import pinned
from plan.common import at_once, cores, header_of, held, indexes
from plan.moves import kernel
from plan.thin import LABELLED, STAMP, for_clients
from plan.tried_masks import masked
from record import tagged
from run import rooms

from proved import door

BUILT = sheltered(os.environ.get("KL") or CACHE / "lean/built").resolve()
EARLY = CACHE / "lean/early"  # what plans need, while a build's proofs are still checked
PINS = [*sum(pinned.PINS.values(), ()), *pinned.APART.values()]
ROOM = {"LEAN_NUM_THREADS": str(min(cores(), 48)), "LEAN_ABORT_ON_PANIC": "1"}
ONCE = dict(oseal="ranges.jsonl", gseal="0/guard.jsonl")  # by the kernel's words for their seals
PLACES = {"ranges": 0, "0/link": 0, "0/guard": 2, "0/guard-link": 2, "0/root": 6, "0/root-link": 6, "0/twin": 7}  # in kernel.labels
TEXT = ("emit",)
LACKS = f"{BUILT} lacks emit, which plans and listed files need: python3 run/lean.py build"
noes = set()  # what fails beside a yes
homes, waiting, once = Lock(), [], cache(print)
# Bytes of memory for a byte that is read, and the most seen
NEEDS = dict(pin=(2, 45e9), keep=(8.7, 116e9), plans=(6.1, 142e9), room=(10.5, 140e9), split=(25, 35e9), seal=(65, 81e9))
ELSE = 5.5, 110e9
EMIT = {"labels": 13e9, "fastest-256K": 100e9, "fastest": 45e9, "hidden-bf16": 60e9, "hidden-": 200e9, "hidden": 120e9, "": 72e9}


def digest(path):
    """Lean's digest of a file: the first half of BLAKE2b-512."""
    with open(path, "rb") as file:
        return hashlib.file_digest(file, "blake2b").hexdigest()[:64]


TIED = partial(ctypes.CDLL(None).prctl, 1, ctypes.c_ulong(9))  # A program ends with this call.


def lean(program, *words, failing=None, last=-1):
    read = {x for word in words if os.path.isfile(x := str(word).rpartition("=")[2])}
    each, most = NEEDS.get(words[0], ELSE)
    if program == "emit":  # It goes by the text, not by the files.
        each = most = next(x for begins, x in EMIT.items() if words[0].startswith(begins))
    done = held(
        min(4e9 + each * sum(map(os.path.getsize, read)), most),
        partial(
            subprocess.run,
            env=ROOM | os.environ,
            capture_output=True,
            text=True,
            preexec_fn=TIED,
        ),
        [BUILT / program, *words],
        line=waiting,
    )
    print(re.sub(r"[^\n\t -~]", "?", said := done.stderr + done.stdout), end="", flush=True)
    noes.update(found := re.findall("(?m)^(.*: NO)\\b", said) * (not done.returncode))
    failing is None or failing.extend(found)
    return sys.exit(f"NO: {program} ended with code {done.returncode}") if done.returncode else said.split()[last]


def fits(klv):
    """Whether the list of digests is of this build."""
    said = subprocess.run([klv, "note"], capture_output=True, text=True, timeout=60).stdout
    return f'"klv note" prints {said.strip()}:' in SUMS.read_text()


def tools_sum():
    return " ".join(digest(x) for x in (*map(BUILT.joinpath, ("klv", "klo", *TEXT)), PROVED / "out/lower") if x.exists())


def checked(plan):
    """Whether the proofs on this set were checked beside these programs."""
    sums, _, closed = (handed(BUILT, "checked") or b"").decode("latin1").partition("\n")
    return plan in closed.split() and sums == tools_sum()


def pinned_library(proved):
    """Its code runs in the build. The sum is that of check.sh."""
    top = proved / "out/aeneas"
    files = sorted((x for x in top.rglob("*") if x.is_symlink() or not x.is_dir()), key=bytes)
    lines = "".join(f"{hashlib.sha256(handed(x.parent, x.name)).hexdigest()}  ./{x.relative_to(top)}\n" for x in files)
    return not top.is_symlink() and f"library={hashlib.sha256(lines.encode()).hexdigest()}" in (handed(proved, "pins") or b"").decode().split()


def drop_early():
    for path in *EARLY.rglob("kl?"), *EARLY.rglob("emit"):
        path.unlink()


def emits():
    return all((BUILT / x).exists() for x in TEXT)


def build(source=None):
    """Without its cache Mathlib is built too."""
    source = (
        source
        or next(filter(Path.exists, (ROOT / "lean", ROOT.with_name("lean"))), None)
        or sys.exit("Lean's source isn't here")
    )
    whole = "--checked" in sys.argv or "--klv" not in sys.argv and "programs"
    text, *near = map(source.resolve().with_name, ("readable", "lean-spec", "proved"))
    for x in source, *[text, *near] * bool(whole):
        x.exists() or sys.exit(f"{x} is missing. build --klv goes without it, but makes no emit.")
        if sheltered(x).stat().st_uid != ROOT.stat().st_uid:
            sys.exit(f"{x} is another account's")
    if whole is True and not pinned_library(near[1]):
        sys.exit(f"--checked takes Aeneas's library as pinned: bash {near[1]}/check.sh fetch")
    tops = source, near[1], *[text, near[0], near[0] / "rust"] * bool(whole)
    if odd := [x for top in tops for x in (top / ".lake", top / "out", *top.glob(".lake/*"), *top.glob(".lake/*/*")) if x.is_symlink()]:
        sys.exit(f"{odd[0]} is a link, and Lake would write behind it")
    if old := [str(x) for x in (*(x / ".lake" for x in tops[1:]), text / "out", *[source / ".lake/build"] * (whole is True)) if whole and x.exists()]:
        whole is True and sys.exit(f"--checked builds from nothing, so unpack afresh: {' '.join(old)}")
        print("These are trusted as they lie, and can run code. Unless they are your own, unpack afresh:", *old, flush=True)
    shutil.which("lake") or sys.exit("Lake is missing: elan installs it.")
    fcntl.flock(end := open(private(EARLY / "ahead") / "end", "w"), fcntl.LOCK_EX)
    fcntl.flock(lock := open(EARLY / "ahead/lock", "w"), fcntl.LOCK_EX)
    drop_early()
    [(BUILT / x).unlink(missing_ok=True) for x in ("checked", *TEXT)]
    for at in (EARLY, EARLY / "ahead") * bool(whole):  # This one waits for the build's end.
        (at / "emit").write_text(f'#!/bin/sh\nexec flock -so {shlex.join([end.name, str(BUILT / "emit")])} "$@"\n')
        (at / "emit").chmod(0o700)
    for name in (names := ("klb", "klo", "klt")):  # Each waits for the program of its name.
        (part := EARLY / "part").write_text(f'#!/bin/sh\nexec flock -so "${{0%/*}}/lock" "${{0%/*}}/../{name}" "$@"\n')
        part.chmod(0o700), part.replace(EARLY / "ahead" / name)
    subprocess.run(["lake", "exe", "cache", "get"], cwd=source)
    with subprocess.Popen(["bash", "tools/check.sh"], cwd=source, stdout=subprocess.PIPE, text=True) as check:
        for line in check.stdout:
            print(line, end="", flush=True)
            if re.match(r"\d+ min  build: ", line):
                [Path(shutil.copy(source / ".lake/build/bin" / name, part)).replace(EARLY / name) for name in names]
                lock.close()
    if check.returncode:
        sys.exit(drop_early() or 1)
    for name in "klv", "klq", "klb", "klt", "klo", "klr", "kle", "kld":
        shutil.copy(source / ".lake/build/bin" / name, private(BUILT))
    (BUILT / "certificates").write_bytes(lzma.decompress((source / "certificates/certificates.xz").read_bytes()))
    if source.resolve() == ROOT / "lean":
        subprocess.run(["sh", PROVED / "build.sh", "lower"]).returncode and whole is True and sys.exit(drop_early() or "NO: lower isn't built")
    if whole is True:
        resource.setrlimit(resource.RLIMIT_STACK, resource.getrlimit(resource.RLIMIT_STACK)[1:] * 2)
        if subprocess.run(["lake", "build"], cwd=near[1], env=os.environ | {"LEAN_NUM_THREADS": str(min(cores(), at_once(4e9)))}).returncode:
            sys.exit(drop_early() or f"NO: klv is built, but the proofs in {near[1]} aren't")
    if whole:
        if subprocess.run(["bash", *([text / "check.sh"] if whole is True else [text / "build.sh", whole])]).returncode:
            sys.exit(drop_early() or f"NO: klv is built, but {LACKS}")
        [Path(shutil.copy(text / ".lake/build/bin" / x, BUILT / "part")).replace(BUILT / x) for x in TEXT]
    if whole and hashlib.sha256(re.sub(rb"(?m)^\w+  \..*\n", b"", subprocess.check_output(["bash", text / "build.sh", "sum"]))).hexdigest() not in SUMS.read_text():
        print("run/lean.sums is of other sources in readable/, so emit may give other files.")
    if whole is True:
        (BUILT / "checked").write_text(tools_sum() + "\n" + subprocess.check_output(["bash", text / "build.sh", "closed"], text=True))
        print(f"emit's files now count as your own. {near[1]} was built, but its check.sh wasn't run.")
    print(BUILT / "klv", digest(BUILT / "klv"))
    if not fits(BUILT / "klv"):
        print("run/lean.sums is of another build, so its files don't serve this one.")


def home_of(program):
    home = begun(private(private(CACHE) / "lean") / tagged(for_clients(program)))
    return home, json.loads(path.read_text()) if (path := home / "own.json").exists() else {}


def placed(program, name, lay, tool="klv", checks=(), **more):
    """Kept and held files serve only the build that made them, so they lie beside it. The checks run meanwhile, and must pass."""

    def laid():
        try:
            return lay(part)
        except SystemExit:
            with homes:
                cleared(program, name, tool)
            raise

    (part := (home := home_of(program)[0]) / f"part.{name}").unlink(missing_ok=True)
    try:
        with ThreadPoolExecutor() as pool:
            jobs = [*map(pool.submit, filter(None, (*checks, laid)))]
        own = {name: [job.result() for job in jobs][-1]} | dict.fromkeys({"take"} & {*sys.argv}, True) | {f"{name} done": None}
        with homes:
            told = cleared(program, name, tool)
            for x in {"klv", tool, *["klo"] * (name in kernel.APART)}:
                Path(shutil.copy(BUILT / x, home / f"part.{x}")).replace(home / x)
            part.replace(home / name)
            noted(home / "own.json", told | own | more)
    finally:
        part.unlink(missing_ok=True)
    print("kept in", home, "for", BUILT / tool, told["klv"])


def cleared(program, name, tool):
    """Removes what a new file of that name ends. Returns the notes that stay."""
    (home, old), new = home_of(program), {"klv": digest(BUILT / tool)}
    path, afresh = home / "own.json", name in ("bare", "kept") or old.get("klv") != new["klv"]
    for x in (
        home / name,
        *(
            path,
            *map(home.joinpath, ("bare", "kept", "base", "own", "sums", "klt", "klo", *kernel.APART)),
            *(home / f"{x}.bare" for x in kernel.APART),
            *home.glob("held.*"),
        )
        * afresh,
    ):
        x.unlink(missing_ok=True)
    for other in home.parent.glob("*/own.json") if afresh and {"take", "base"} <= old.keys() else ():
        if (told := json.loads(other.read_text())).get("base") == old["base"] and "take" not in told:
            for x in other.with_name("sums"), *other.parent.glob("held.*"):  # They may rest on a file that was taken.
                x.unlink(missing_ok=True)
    return new if afresh else old


def noted(path, told):
    """Others may be reading it."""
    (part := path.with_name("part.json")).write_text(json.dumps(told))
    part.replace(path)


def seal_of(out, program, seals):
    found = *([seals / f"{indexes(out)[program]}.seal"] if seals else []), Path(f"{program}.seal")
    return next(filter(Path.is_file, found), None)


def taken_seal(program, seal, own):
    own.write_bytes(handed(seal.parent, seal.name, 2**20) or b"")
    name, listed = tagged(for_clients(kernel.shown(program))), SUMS.read_text()
    if name in listed and fits(BUILT / "klv") and not re.search(f"(?m)^{digest(own)} seal .* {name}$", listed):
        sys.exit("NO: this program is listed with another index record")
    return own


def sealed(out, name, names, seals, tool="klv", again=None):
    """The file kept is the bare one with the checked seals inside. again() makes the bare one anew. Of several programs' files, split() takes the rest."""
    home, old = home_of(kernel.shown(batch := out / name / "proof.jsonl"))
    programs = {"seal": batch} | {key: out / x for key, x in ONCE.items() if out / x in indexes(out)}
    if all((found := {key: seal_of(out, x, seals) for key, x in programs.items()}).values()):
        with TemporaryDirectory(dir=home) as work:
            own, *more = (taken_seal(programs[key], seal, Path(work, key)) for key, seal in found.items())
            sums = {x.name: digest(x) for x in (own, *more)}
            if (other := any(old.get(key) != x for key, x in sums.items())) or (home / "bare").exists():
                (home / "bare").exists() or again()
                words = f"kept={old['bare']}", *(f"{x.name}={x}" for x in more)
                new = lean(tool, "seal", home / "bare", own, part := Path(work, "kept"), *words)
                with homes:
                    for x in (*map(home.joinpath, ("base", "own", "sums")), *home.glob("held.*")) * other:
                        x.unlink(missing_ok=True)
                    part.replace(home / "kept")
                    noted(home / "own.json", home_of(kernel.shown(batch))[1] | {"kept": new} | sums)
                    (home / "bare").unlink(missing_ok=True)
    elif (home / "bare").exists():
        (sys.exit if seals else print)(
            f"{name or 'The key'} serves no check yet: keep it again with its index records (--index-records FOLDER)."
        )
    lowered(kernel.shown(batch))
    if names and (home / "kept").exists():
        split(out, name, names, tool)


def lower(program, kind, name, rests, *words):
    home, old = home_of(program)
    if (tool := PROVED / "out/lower").exists() and "take" not in old and old.get(kind, [])[1:] != (by := [name, rests, digest(tool)]):
        [x.unlink() for x in home.glob(f"{kind}/*")]
        with suppress(SystemExit):
            new = lean(tool, *words)
            with homes:
                noted(path := home / "own.json", json.loads(path.read_text()) | {kind: [new[5:], *by]})


def lowered(program, beside=None):
    """The verifier's programs, from the kept file, or that of a twin or judge beside it."""
    home, old = home_of(program)
    file, toy = beside.name.split(".")[0] if beside else "kept", ["toy"] * (home / "klt").exists()
    if not (own := home / file).exists():
        return
    if beside:
        return lower(program, kind := f"proved.{file}", f"{home.name}.{tagged(for_clients(beside))}", old[file], own, old[file], home / kind, *toy)
    specs = [*program.parent.glob("proof.jsonl.spec")]
    if Shape(program).judge:  # Those whom it serves find it so.
        return [shutil.copyfile(x, home / "spec") for x in specs]
    lower(program, "proved", home.name, old[file], own, old[file], home / "proved", *(f"spec={x}" for x in specs), *toy)
    for name, spec in judges_of(program.parent):
        for theirs in (x.parent for x in home.parent.glob("*/spec") if x.read_text() == spec and x.with_name("kept").exists()):
            if "take" not in (told := json.loads((theirs / "own.json").read_text())) and told["klv"] == old["klv"]:
                more = theirs / "kept", told["kept"], home / (kind := f"proved.judge-{name}.proof"), f"spec={theirs}/spec", f"served={specs[0]}", f"name={name}", *toy
                lower(program, kind, f"{home.name}.{theirs.name}", told["kept"], *more)


def judges_of(out):
    """Their names, and the files that their programs name."""
    from statement import keys

    for name, x in keys.judges(texts := keys.inputs(out)).items():
        yield name, keys.key_file(keys.of_judge(texts, name, handed(out, f"record/{keys.get(x, 'model')[1]}").decode()), "")


def split(out, name, names, tool):
    """Parts a room's kept file into its own and what the rooms share, which one of them keeps."""
    home, old = home_of(kernel.shown(out / name / "proof.jsonl"))
    (base := home / "part.base").unlink(missing_ok=True)
    new = {"own": lean(tool, "split", home / "kept", base, home / "own", f"kept={old['kept']}"), "base": digest(base)}
    with homes:
        others = [home_of(kernel.shown(out / x / "proof.jsonl")) for x in {*names} - {name}]
        base.replace(home / "base")
        noted(home / "own.json", old | new)
        for x in "kept", *["base"] * any(
            told.get("base") == new["base"] and (other / "base").exists() for other, told in others
        ):
            (home / x).unlink()


def passed(out, name=""):
    """Whether the program's pin is published or kept."""
    own = CACHE / "lean" / tagged(for_clients(kernel.shown(out / name / "proof.jsonl"))) / "own.json"
    told = json.loads(own.read_text()) if own.exists() else {}
    counts = told.get("klv") in (digest(x) for x in (BUILT / "klv", BUILT / "klt") if x.exists()) and "text" not in told
    return lean(kernel.tools(BUILT), "pin", *kernel.words(out, name)) in (*PINS, *told.get("done", ())[: bool(counts)])


def vouched(out):
    names = kernel.batches(out)
    if any(masked(out / name / "proof.jsonl") for name in names):
        if not all((out / name / "proof.jsonl.moves").exists() and passed(out, name) for name in names):
            sys.exit(
                "No verifier key: the circuits of this class rest on Lean's check, so its schedules must be listed or kept (run/lean.py keep)."
            )


def required(out):
    """If client/src/road/unkept.txt says so, only plans that Lean has passed get keys and commitments."""
    from run.published import listed

    strict = REFUSED or any(out.glob("*.class"))  # A spec may narrow a class by its one-time program alone.
    if strict and "--unkept" not in sys.argv and any(rooms.real(out)) and not listed(out):
        names = kernel.batches(out)
        if not all(BUILT.exists() and (out / x / "proof.jsonl.moves").exists() and passed(out, x) for x in names):
            sys.exit(
                f"NO: Lean hasn't kept {out}. Plan with its programs (run/lean.py build), and call run/lean.py keep. --unkept goes on without shown soundness."
            )


def made(kit=None, *judges):
    """Lean's check covers programs, and not a key's further files. So a key counts as kept only if it was made here too."""
    folder = private(private(private(CACHE) / "lean") / "made")
    known = lambda x: (folder / x).exists() or x in (ROOT / "client/kits.txt").read_text()
    if kit and all(map(known, map(rooms.kit_sum, judges))):
        (folder / rooms.kit_sum(kit)).touch()
    return folder


def unkept(out, file="kept"):
    """The parts of a plan that this build hasn't kept here. Ahead of the seals the file is "bare"."""
    names, toy, found = kernel.batches(out), not any(rooms.real(out)), []
    parts = file, *["roster"] * (any(names) and not toy)
    parts += tuple(kind for kind in kernel.APART if (out / f"0/{kind}.jsonl").exists())
    if file == "kept" and not (toy or Shape(kernel.shown(out / names[0] / "proof.jsonl")).judge):
        parts += "proved", *(f"proved.{x}" for x in parts if x == "twin"), *(f"proved.judge-{x}.proof" for x, _ in judges_of(out))
    build = (tool := BUILT / ("klt" if toy else "klv")).exists() and digest(tool)
    for name in names:
        path = CACHE / "lean" / tagged(for_clients(kernel.shown(out / name / "proof.jsonl"))) / "own.json"
        own = json.loads(path.read_text()) if path.exists() else {}
        own |= {x: 0 for x in kernel.APART if file == "bare" and f"{x}.bare" in own}
        [own.pop(x) for x in kernel.APART if own.get(x) and not path.with_name("klo").exists()]
        untold = "text" in own and not (own["text"] and own["done"][0] in PINS and not path.with_name("bare").exists())
        found += [f"{name} {x}".strip() for x in parts if x not in own or "take" in own or own["klv"] != build or untold]
    return found


class Every(list):
    def __contains__(self, pin):
        return pin in PINS or print("This digest of schedules isn't listed:", pin) or True


def keep(out, *pins, mine=False, only=(), among=list, seals=None):
    assert "=" not in f"{out}{CACHE}{BUILT}", "Lean's programs take no path with = in it"
    all(re.fullmatch("[0-9a-f]{64}", pin) for pin in pins) or usage(__doc__)
    if odd := [
        x
        for x in (
            *out.rglob("*.jsonl*"),
            *out.glob("0/tapes/*"),
            *out.glob("0/*.laid"),
        )
        if not x.resolve().is_relative_to(out) or x.exists() != (x.is_file() or x.is_dir()) or not str(x.relative_to(out)).isprintable()
    ]:
        sys.exit(f"NO: {ascii(str(odd[0]))} is no plain file of this prover key")
    names, pins = kernel.batches(out) or sys.exit("NO: there is no prover key"), among([*pins, *PINS])
    room = {name: name.split("/")[0].removesuffix("-total") for name in names}
    if unknown := {*only} - {*room.values()}:
        sys.exit(f"NO: there is no length key {ascii(unknown.pop())}")
    some = [name for name in names if not only or room[name] in only]
    if not all((out / name / "proof.jsonl.moves.texts").exists() for name in names):
        sys.exit(f"NO: {out} has no schedules. Plan with Lean's programs (run/lean.py build). --unkept goes on without shown soundness.")
    if any(
        f"\n{header_of(kernel.shown(x)).get('written') or tagged(for_clients(kernel.shown(x)))}" not in Path(f"{x}.moves.texts").read_text()
        for x in (out / name / "proof.jsonl" for name in names)
    ):
        sys.exit("NO: a schedule names another program")
    shown = {*out.glob("*.thin"), *out.glob("0/*.thin"), *(kernel.shown(out / name / "proof.jsonl") for name in names)}
    if any({*STAMP} & {*header_of(x)} and tagged(x.read_bytes()) not in LABELLED for x in shown):
        sys.exit("NO: a program has a label, but isn't in client/src/road/labelled.txt")
    for name in names:
        header = header_of(kernel.shown(out / name / "proof.jsonl"))
        if "written" in header and [header["written"] + header["texts"], header["index"]] != kernel.labels(out, name)[4:6]:
            sys.exit("NO: a program has another's label")
    for at, i in PLACES.items():
        for header in (x for x in map(header_of, out.glob(f"{at}.jsonl.thin")) if "written" in x):
            label, index = (*kernel.labels(out, names[0]), "", "", "")[i : i + 2]
            if [header["written"], header.get("index", index), bool(header.get("link"))] != [label[:-64], index, "link" in at]:
                sys.exit(f"NO: {at} has another's label")
    fence(*(home_of(kernel.shown(out / name / "proof.jsonl"))[0] for name in names))
    if "--text" in sys.argv:
        return from_text(out, closed(out) or sys.exit("NO: these aren't keys of one set in plan/written.txt"), some, seals, only)
    lines, refused, pool = [], [], ThreadPoolExecutor(3 * len(names))
    wait([pool.submit(pin_of, out, name) for name in some])
    if any(rooms.real(out)) and not written(out):
        sys.exit("NO: keys are kept with their texts, and this plan lacks them")
    jobs = {name: pool.submit(keep_one, out, name, pins, mine, names, only, seals) for name in some}
    twins = [
        (name, pool.submit(keep_twin, out, name, pins, mine, seals, jobs[name].result, kind, *texts))
        for name in some
        for kind, texts in kernel.apart(out).items()
    ]
    for name, job in jobs.items():
        try:
            lines.append(job.result())
        except SystemExit as why:
            print(why)
            refused.append(some.pop(some.index(name)) or "the key")
    pool.shutdown()
    if any(names) and (only or refused):
        print("The length keys aren't compared, since that takes all of them.")
    if compared := lines and all(lines) and not (only or refused):
        planned = all(json.loads(x.with_name("own.json").read_text())["done"][1] for x in lines)
        for path in (line.with_name("own.json") for line in lines):
            noted(path, {key: x for key, x in json.loads(path.read_text()).items() if key not in ("roster", "together")})
        lean("klr", "roster", *lines, *written(out)[1:2] * planned, failing=(failing := []))  # The number of proofs rests on the plans.
        planned and lean("klr", "keys", *lines, failing=failing)
        together = planned and not failing and par_sum(out)
        for path in (line.with_name("own.json") for line in lines):
            noted(path, json.loads(path.read_text()) | {"roster": (alike := sorted(x.parent.name for x in lines)), "together": together})
            path.with_name("roster").write_text(" ".join([digest(BUILT / "klv"), *alike]))
    [job.result() for name, job in twins if name in some]
    for name in some:
        [lowered(kernel.shown(out / name / "proof.jsonl"), kernel.shown(out / f"0/{x}.jsonl")) for x in kernel.apart(out)]
    owns = {
        name or "the key": home_of(kernel.shown(out / name / "proof.jsonl"))[1]
        for name in some
        if compared or not any(names)
    }
    hidden = [name for name, own in owns.items() if own.get("done", "  ")[1] is True]
    noes.update(*(own.get("noes", ()) for own in owns.values()))
    print(
        "Completeness and hiding are checked for:",
        ", ".join(hidden) or "nothing",
        *["but for", *map(ascii, noes)] * bool(noes),
    )
    refused and sys.exit(f"NO: not kept: {', '.join(refused)}")
    if any((home_of(kernel.shown(out / name / "proof.jsonl"))[0] / "bare").exists() for name in some):
        print("NOT YET KEPT: checks don't ask Lean until a call with --index-records PUBLIC/keep has checked the index records.")
        mine or among is Every or sys.exit(2)
    closed(out) and print("These files are klv's own. The listed ones come from keep --text, which offer calls.")
    return len(hidden) == len(names) and not noes


def closed(out):
    """For each key its set and name in readable/, if all programs are listed for one set. A toy has none."""
    rows = {x[1]: x[3:5] for x in map(str.split, (ROOT / "plan/written.txt").read_text().splitlines())}
    told = {x: header_of(kernel.shown(out / x / "proof.jsonl")) for x in kernel.batches(out)}
    sets = {x: rows.get(header.get("written"), [0]) for x, header in told.items() if not header["toy"]}
    once = (out / f"{at}.jsonl.thin" for at in ("ranges", "0/guard", "0/root", "0/twin") if any(out.glob(f"{at}.jsonl*")))
    whole = all(x.exists() and "written" in header_of(x) for x in once)
    return whole and len(plans := {x[0] for x in sets.values()}) == 1 and all(plans) and sets


def untexted(out, *more):
    """Whether the listed files are still to be written."""
    return any(home_of(kernel.shown(out / x / "proof.jsonl"))[1].keys().isdisjoint(("text", *more)) for x in closed(out) or ())


def entire(sets):
    """Whether these are all keys of their set."""
    rows = [x.split()[3:5] for x in (ROOT / "plan/written.txt").read_text().splitlines() if x[0] != "#"]
    once = "weights", "safeguard", "root", "twin"
    return all(x in sets.values() for plan, _ in sets.values() for x in rows if x[0] == plan and x[1] not in once)


def by_text(out, own=True):
    """The word for a further keep. Unchecked, emit's files weigh less than klv's, so they replace none unasked, and aren't one's own."""
    sets = emits() and closed(out)
    return ["--text"] * bool(sets and (all(checked(x) for x, _ in sets.values()) and entire(sets) or not (own or untexted(out))))


def from_text(out, sets, some, seals, only):
    """Ahead of the index records it tests the labels alone. Returns whether an earlier keep --hiding has passed all."""
    emits() or sys.exit(f"NO: {LACKS}")
    names, apart = [*sets], kernel.apart(out)
    homes = {name: home_of(kernel.shown(out / name / "proof.jsonl"))[0] for name in names}
    work, tools, par = private(homes[names[0]] / "records"), tools_sum(), any(names) and par_sum(out)

    def one(name):
        (_, *words), (plan, key), program = kernel.words(out, name), sets[name], kernel.shown(out / name / "proof.jsonl")
        own = [pin_of(out, name), *(lean("klo", "pin", kind, twin, *words, *more) for kind, (twin, *more) in apart.items())]
        {*own} <= {*PINS} or sys.exit("NO: the schedules' digest isn't listed, and only it fixes the labels' ends")
        old, labels = home_of(program)[1], kernel.labels(out, name)
        hid = hidden(homes[name], old, own, any(names) and sorted(x.name for x in homes.values()), par)
        done = {"done": [own[0], bool(hid), tools, labels], "text": False, "noes": old.get("noes", []) * bool(hid)} | hid
        if old.get("done") != done["done"] or "take" in old:
            said = re.findall(r"\w{64,}", " ".join(lean("emit", "labels", plan, key, *words, last=slice(-22, None))))
            if [x[:-64].partition(";")[0] for x in labels] != said[: len(labels)]:
                sys.exit(f"NO: the labels of {key} aren't those of the text")
            placed(program, "bare", Path.touch, **done, **{f"{x}.bare": None for x in apart})
        records = {"seal": out / name / "proof.jsonl"} | {role: out / x for role, x in ONCE.items()}
        if not all((found := {role: seal_of(out, x, seals) for role, x in records.items()}).values()):
            return seals and sys.exit(f"NO: {key} lacks index records")
        found = {role: taken_seal(records[role], x, work / f"{key}.{role}") for role, x in found.items()}
        done |= {role: digest(x) for role, x in found.items()} | {"bare": None}
        old = home_of(program)[1] | {"text": False}
        if done.items() <= old.items() and {"own" if name else "kept", *apart} <= {*old} & {*os.listdir(homes[name])} and not only:
            [lowered(program, *x) for x in ([()] * (not name) + [[kernel.shown(out / f"0/{kind}.jsonl")] for kind in apart])]
            return print("already kept in", homes[name])
        (twin := work / key).unlink(missing_ok=True)
        words += kernel.ends(out, name), *(f"{role}={x}" for role, x in found.items())
        placed(program, "kept", lambda to: lean("emit", plan, key, to, twin, *words) and digest(to), **done)
        lowered(program)
        for kind in apart:
            placed(program, kind, lambda to: digest(twin.replace(to)))
            lowered(program, kernel.shown(out / f"0/{kind}.jsonl"))
        name and split(out, name, names, "klv")

    with ThreadPoolExecutor() as pool:
        [*pool.map(one, some)]
    bare = any((homes[name] / "bare").exists() for name in some)
    alike = sorted(x.name for x in homes.values()) * (any(names) and some == names and entire(sets) and not bare)  # The theorems are on the set.
    for name in some:
        noted(path := homes[name] / "own.json", json.loads(path.read_text()) | {"text": checked(sets[name][0])} | ({"roster": alike} if alike else {}))
        alike and path.with_name("roster").write_text(" ".join([digest(BUILT / "klv"), *alike]))
    checked(sets[names[0]][0]) or print("The proofs in readable/ weren't checked with this build, so these files count as taken on trust.")
    if bare:
        print("NOT YET KEPT: that takes a call with --index-records PUBLIC/keep.")
        sys.exit(2)
    told = [json.loads((homes[name] / "own.json").read_text()) for name in some]
    return some == names and all(x["done"][1] and not x["noes"] for x in told)


def hidden(home, old, pins, alike, par):
    """The note that keep --hiding has passed these digests, the twin's too, and compared the set under these parameters. That check still counts."""
    tied = (home / "tie").exists() and [*pins, digest(BUILT / "klo")] in [(old.get(f"twin{x} done") or [])[:3] for x in ("", ".bare")]
    seen = old.get("hid", []) if "text" in old else pins[: 1 + tied] * (not alike or old.get("roster") == alike)
    passed = old.get("done", ())[:2] == [pins[0], True] and old["klv"] == digest(BUILT / "klv") and "take" not in old
    return {"hid": seen, "together": par} if passed and {*pins} <= {*seen} and old.get("together", False) == par else {}


def par_sum(out):
    return digest(written(out)[1][4:])


@cache
def pin_of(out, name):
    """A toy has none."""
    toy = loads(next(kernel.shown(out / name / "proof.jsonl").open()))["toy"]
    return not toy and lean(kernel.tools(BUILT), "pin", *kernel.words(out, name))


@cache
def written(out):
    """The words by which Lean ties a key's file to the whole spec and the parameters."""
    from statement import keys

    atexit.register(shutil.rmtree, work := Path(mkdtemp()))
    files = [str(work / name) for name, x in keys.filed(out).items() if (work / name).write_text(x)]
    return files and [f"written={','.join(files[:-1])}", f"par={files[-1]}"]


def keep_one(out, name, pins, mine, names, named, seals):
    """One of several programs gets a line from klr, which takes klq's place. Returns that file."""
    (batch, *texts), program = kernel.words(out, name), kernel.shown(out / name / "proof.jsonl")
    if not (own := pin_of(out, name)):
        placed(program, "bare", lambda bare: lean("klt", "keep", batch, bare, *texts), "klt")
        return sealed(out, name, names[1:] and names, seals, "klt")
    if own not in pins:
        print(f"{name}: this digest of schedules isn't listed") if mine else sys.exit("NO: the schedules' digest is neither listed nor given")
    if (
        type(pins) is Every
        and own not in PINS
        and tagged(for_clients(program)) in SUMS.read_text()
        and fits(BUILT / "klv")
    ):
        sys.exit("NO: this program is listed with other schedules")
    texts += f"proofs={BUILT}/certificates", f"pin={own}"
    (home, old), done = home_of(program), [own, (mine or "--hiding" in sys.argv) and not Shape(program).narrow()]  # Lean's honest prover has all scores.
    "--hiding" in sys.argv and not done[1] and print(f"{name or 'The key'} doesn't list all scores, so completeness and hiding aren't checked.")
    line = any(names) and home / "line"
    if (
        old.get("klv") == digest(BUILT / "klv")
        and old.get("done") in ([*done, old.get("bare")], [own, True, old.get("bare")])
        and "take" not in old
        and (not line or line.exists())
    ):

        def again():
            if lean("klv", "keep", batch, home / "bare", *texts, *written(out)) != old["bare"]:
                sys.exit("NO: the file isn't as before")

        (home / "kept").exists() or (home / "bare").exists() or line and not named or again()
        sealed(out, name, line and names, seals, again=again)
        return print("already kept in", home) or line
    check, failing, veil = None, [], ["veil=1"] * vars(Shape(program))["class"]
    if line:
        line.unlink(missing_ok=True)
        (part := home / "part.line").unlink(missing_ok=True)
        first = {f"{name}/other".lstrip("/"), f"{name}-total"} & {*names}
        words = "room", batch, part, *texts, *["plans=0"] * (not done[1]), *["first=1"] * bool(first)
        check = lambda: [lean("klr", *words, failing=failing), part.replace(line)]
    elif done[1]:
        check = lambda: lean("klq", batch, *texts, *veil, failing=failing)
    crowd = [partial(lean, "klq", batch, *texts, *veil, f"shapes={x}", failing=failing) for x in out.glob("record/shapes") if done[1]]
    if veil and done[1] and not (crowd or own in PINS):
        print("No list of members was given (index --crowd), so Lean doesn't check that real shapes look alike.")
    if done[1] and not (line or Shape(program).judge):  # This holds the number of proofs and the commit keys.
        crowd.append(lambda: [lean("klr", x, line_of("klr", "room", home, out, name), *more, failing=failing) for x, *more in (["roster", written(out)[1]], ["keys"])])

    def lay(bare):
        done.append(lean("klv", "keep", batch, bare, *texts, *written(out)))
        return done[-1]

    placed(program, "bare", lay, checks=[check, *crowd], done=done, noes=failing)
    sealed(out, name, line and names, seals)
    return line


def keep_twin(out, name, pins, mine, seals, first, kind, twin, *more):
    """It moves in once first() has returned, which waits for the batch's file. Ahead of its seal it is bare."""

    def whole(lay):
        def both(kept):
            with TemporaryDirectory(dir=kept.parent) as work:
                own = taken_seal(once, seal, Path(work, "seal"))
                return lean("klo", "seal", bare := Path(work, "bare"), own, kept, f"kept={lay(bare)}")

        return both if seal else lay

    (batch, *texts), program = kernel.words(out, name), kernel.shown(out / name / "proof.jsonl")
    seal = (once := out / ONCE["oseal"]) in indexes(out) and seal_of(out, once, seals)
    file = kind + ".bare" * (seal is None)
    if not (pin := pin_of(out, name)):
        toy = lambda kept: lean("klo", "toy", kind, batch, twin, kept, *texts, *more)
        return placed(program, file, whole(toy), "klt", [first])
    mine or pin in pins or first()
    if (own := lean("klo", "pin", kind, twin, *texts, *more)) not in pins:
        return print(f"The {kind} isn't kept, since its digest is neither listed nor given.")
    texts += (*more, f"proofs={BUILT}/certificates", f"b.proofs={BUILT}/certificates", f"pin={pin}", f"b.pin={own}")
    hiding = mine or "--hiding" in sys.argv or home_of(program)[1].get("done", "  ")[1] is True
    part = (home := home_of(program)[0]) / "part.tie"
    note = lambda file, sum: {f"{file} done": [pin, own, digest(BUILT / "klo"), sum]}
    kept = lambda file, sum: note(file, sum).items() <= home_of(program)[1].items() and (home / file).exists() and (home / "tie").exists() >= hiding and (home / "klo").exists() >= (file == kind)
    done = note(file, sum := seal and digest(seal))
    if kept(file, sum) and (first(), kept(file, sum))[1]:
        return print(f"The {kind} is already kept in", home)
    if kept(bare := f"{kind}.bare", None) and (first(), kept(bare, None))[1]:
        return placed(program, file, whole(lambda to: shutil.copyfile(home / bare, to) and home_of(program)[1][bare]), **done)
    [x.unlink(missing_ok=True) for x in (part, home / "tie")]
    check = hiding and (lambda: [lean("klo", "plans", kind, batch, twin, *texts, f"line={part}"), part.replace(home / "tie")])
    placed(program, file, whole(lambda kept: lean("klo", "keep", kind, batch, twin, kept, *texts)), checks=[first, check], **done)


def line_of(program, kind, home, out, name):
    """It serves this build and pin again."""
    if not (file := home / f"{kind}.{digest(BUILT / program)[:16]}{pin_of(out, name)[:16]}").exists():
        batch, *texts = kernel.words(out, name)
        (part := home / f"part.{kind}").unlink(missing_ok=True)
        lean(program, kind, batch, part, *texts, f"proofs={BUILT}/certificates", f"pin={pin_of(out, name)}")
        part.replace(file)
    return file


def beside(*plans, links=()):
    """A lone plan counts as one room."""

    kits, seats, wanted, roots = [], [], {}, [*{x.read_text() for out in plans for x in out.glob("0/root.jsonl.bound")}]
    for out in plans:
        kits.append(homes := {})
        for name in (names := kernel.batches(out) or sys.exit(print(f"{out} has no prover key.") or 3)):
            home, old = home_of(kernel.shown(out / name / "proof.jsonl"))
            tied = (home / "tie").exists() or not (out / "0/root.jsonl.bound").exists()
            if old.get("done", "  ")[1] is not True or old["klv"] != digest(BUILT / "klv") or not (tied and (out / name / "proof.jsonl.moves").exists()):
                sys.exit(print(f"Keep {out} with --hiding first.") or 3)
            homes[name] = home
            wanted |= dict.fromkeys([("klr", "room", home)] * (not any(names)) + [("klo", "seat", home)] * bool(roots), (out, name))
    with ThreadPoolExecutor(8) as pool:
        made = dict(zip(wanted, pool.map(lambda x: line_of(*x, *wanted[x]), wanted)))
    kits = [
        {
            pin_of(out, name): (made.get(("klr", "room", x), x / "line"), made.get(("klo", "seat", x)), x / "tie")
            for name, x in homes.items()
        }
        for out, homes in zip(plans, kits)
    ]
    words = [x for homes in kits for x in ("+", *(x for x, *_ in homes.values()))]
    lean("klr", "keys", *(x for x in words if x != "+"))
    frames = {loads(next((out / "0/setup.jsonl").open()))["model"] for out in plans}
    said = lean("klr", "beside", *words[1:], *links, *["frames=any"] * (len(frames) > 1), last=slice(None))
    firsts = re.findall(r"from pin (\w+):", " ".join(said))  # A kit counts by the room that klr names.
    for i, (out, homes, first) in enumerate(zip(plans, kits, firsts, strict=True)):
        seats += (f"{'room:' * (pin != first)}{seat}" for pin, (_, seat, _) in homes.items())
        seats += (f"{i}:{roots.index(x.read_text())}:{homes[first][2]}" for x in out.glob("0/root.jsonl.bound"))
    try:
        roots and lean("klo", "group", *seats, "par=" + ",".join(written(x)[1][4:] for x in plans))
    except SystemExit as why:
        "code 2" in str(why) or sys.exit(why)
        sys.exit(print("Twins and counts pass, but a spec fixes parts of the weights, so hiding in the group stays argued.") or 2)


def offers(programs):
    """For each program the listed files of a quick first check by name, whether a roster is listed, and their plan. The first has the one that rooms share."""
    rows = [x.split() for x in SUMS.read_text().splitlines() if x[:1] not in "#"]
    own = {row[-1]: row for row in rows if row[1] == "own" and row[-1] in programs}
    whole = {row[1]: row[0] for row in rows if {row[2]} == {x[2] for x in own.values()}}
    if len(own) < len({*programs}) or "small" not in whole:
        raise No("run/lean.sums lists no small files for these programs")
    files = {x: {"own": own[x][0]} for x in programs}
    files[programs[0]]["small"] = whole["small"]
    return files, "roster" in whole, own[programs[0]][2]


def offer(out, public, how=None):
    names = kernel.batches(out) or sys.exit("NO: there is no prover key")
    programs = [kernel.shown(out / name / "proof.jsonl") for name in names]
    tool = "klt" if loads(next(programs[0].open()))["toy"] else "klv"
    from run.published import listed

    mine = any((x / ".own").is_file() and taken(x) for x in (out, *[out.parent.parent] * out.match("private/plans")))
    if not (mine or listed(out)):
        raise No(f"{out} wasn't planned here")
    twin = (path := out / "0/twin.jsonl").exists() and tagged(for_clients(kernel.shown(path)))

    def found(*kinds):
        build = digest(BUILT / tool)
        homes = (x for x in map(home_of, programs) if x[1].get("klv") == build)
        return [(home / x, told[x]) for home, told in homes for x in kinds if x in told and (home / x).exists()]

    due = untexted(out, "take")
    if not (sums := how == "--sums"):
        files, _, plan = offers([tagged(for_clients(x)) for x in programs])
        wanted = {x for some in files.values() for x in some.values()}
        twins = small_twins(twin, plan)
        if not fits(BUILT / "klv"):
            raise No("run/lean.sums is of another build")
        lies = lambda x: (public / f"lean/{x}").exists()
        laid = not due or all(any(map(lies, door.listed(x))) for x in files)
        if laid and all(map(lies, wanted)) and (any(map(lies, twins)) or not (twins and (how or found("twin")))):
            return
    short = len(found("own")) < len(names) * any(names) or not found("base", "kept") or how == "--keep" and twins and not found("twin")
    if short or due:
        if not (out / names[0] / "proof.jsonl.moves").exists():
            raise No("the prover key has no schedules; another provider's folder lean serves as well")
        if how != "--keep" and len(found("bare", "kept", "own")) < len(names):
            raise No(
                f"the key isn't kept. That takes one to three hours and up to 121 GB, with length keys more, and emit up to 150 minutes and 200 GB a key: run/lean.py offer {out} {public} --keep"
            )
        if closed(out) and not emits():
            raise No(LACKS)
        call = lambda *words, **more: subprocess.run([sys.executable, __file__, *words], env=os.environ | more).returncode
        words = "keep", out, "--seals", public / "keep"
        (short or by_text(out, False)) and call(*words, *by_text(out, False)) and sys.exit(1)
        if untexted(out):
            aside = dict(XDG_CACHE_HOME=private(CACHE / "text"), KL=BUILT)
            sys.exit(bool(call(*words, "--text", **aside)) or call(*sys.argv[1:], **aside))
    files = found("own")
    (kept, sum), *_ = found("base" if files else "kept") or sys.exit("The file base is gone: keep --length-keys makes it.")
    fence(CACHE, public)
    with TemporaryDirectory(dir=CACHE) as work:
        if lone := not files:
            files.append((own := Path(work, "own"), lean(tool, "split", kept, base := Path(work, "base"), own, f"kept={sum}")))
        files.append((base, digest(base)) if lone else (kept, sum))
        # Its bytes name the program beside which the twin was kept. Each is listed, and any serves all rooms.
        rooted = found("twin") if sums else found("twin")[: bool(twins)]
        if sums:
            print("List these only if you have planned here, and not taken PK from someone.")
            for name, (home, told) in zip(names, map(home_of, programs)):
                print(told["seal"], "seal", out.name, name or "-", home.name)
            once = {out / x: told.get(key) for key, x in ONCE.items()}
            for x, sum in once.items():
                sum and print(sum, "seal", out.name, indexes(out)[x], tagged(for_clients(kernel.shown(x))))
            for name, (path, sum) in zip(names, files[:-1]):
                print(sum, "own", out.name, name or "-", kept.parent.name if lone else path.parent.name)
            for name, (_, sum) in zip(names, rooted * (len(rooted) == len(names))):
                print(sum, "twin.small", out.name, name or "-", twin)
            if twin and len(rooted) < len(names):
                print("The twin gets no lines until it is kept beside all programs.")
            return print(files[-1][1], "small", out.name)
        if {sum for _, sum in files} != wanted:
            raise No("run/lean.sums lists other files")
        files += (rooted := [x for x in rooted if x[1] in twins])
        if twin and not rooted:
            print("The twin's file isn't kept here or not listed, so clients have Lean on the batches alone.")
        (public / "lean").mkdir(exist_ok=True)
        (public / "lean").chmod(0o755)
        packed = ThreadPoolExecutor().map(lambda x: lzma.compress(x[0].read_bytes()), files)
        for (_, sum), content in zip(files, packed):
            (part := public / "lean/.part").write_bytes(content)
            part.chmod(0o644), part.replace(part.with_name(sum))
    print("Clients with this build of klv take", public / "lean")


def accept(home, get, kit=None):
    """get(name) gives a public file's bytes. A fault leaves the home as it is."""

    def fetched(path, sum):
        with open(path, "xb") as file:
            file.writelines(islice(rooms.parts(packed := get(f"lean/{sum}") or b"", bool(packed)), 32))
        return digest(path) == sum

    def offered(path, sum):
        with suppress(Exception):
            if fetched(path, sum):
                return True
        path.unlink(missing_ok=True)

    try:
        if not (BUILT / "klv").exists():
            raise No("klv isn't built (run/lean.py build)")
        if shutil.disk_usage(home).free < 3 * 2**30:
            raise No("the disk has less than 3 GiB left")
        earlier = {x.parent for x in home.glob("lean/*/own.json") if '"take"' in x.read_text()}
        if (home / "lean").is_file() or {*home.glob("lean/*")} - earlier:
            raise No(f"{home}/lean holds more than taken files; move it away")
        files, alike, plan = offers(programs := batch_programs(kit := kit or home / "kit")[0])
        twin = twin_of(kit)
        twins = sorted(small_twins(twin, plan)) * (BUILT / "klo").exists()
        toy = loads(next(min(kit.glob("*ranges.thin")).open()))["toy"]
        with TemporaryDirectory(dir=home, prefix=".") as work:
            tools = [Path(shutil.copy(BUILT / x, work)) for x in ("klv", *["klt"] * toy)]
            if not fits(tools[0]):
                raise No("run/lean.sums is of another build")
            told = {"klv": digest(tools[-1]), "take": True} | ({"roster": sorted(files)} if alike else {})
            for program, some in files.items():
                private(folder := Path(work, "lean", program))
                for name, sum in some.items():
                    if not fetched(folder / name, sum):
                        raise No("the provider doesn't offer the listed ones")
                if program == programs[0] and (
                    rooted := next((x for x in twins if offered(folder / "twin.small", x)), None)
                ):
                    some["twin.small"] = rooted
                    shutil.copy(BUILT / "klo", folder)
                [os.link(x, folder / x.name) for x in tools]
                (folder / "own.json").write_text(json.dumps(told | some))
            lock = locked(home)
            (home / "lean").exists() and (home / "lean").rename(Path(work, "old"))
            folder.parent.rename(home / "lean")
            os.close(lock)
    except (Exception, SystemExit) as why:
        return print(f"No files for Lean are taken: {ascii(str(why))[1:-1]}", file=sys.stderr)
    print(
        "Checks ask Lean too, on files that run/lean.sums lists and that are taken on trust.",
        *["No listed file for the twin is offered, so Lean speaks on the batches alone."] * bool(twin and not rooted),
        file=sys.stderr,
    )
    return True


def all_rooms(out, *words, seals):
    """The plan is made here, so its pins are one's own."""
    subprocess.run([sys.executable, ROOT / "run/long/setup.py", "plan", out, *words]).returncode and sys.exit(1)
    keep(out, mine=True, seals=seals)


if __name__ == "__main__":
    given = [word for word in sys.argv[1:] if word not in ("--hiding", "--text", "--checked", "--klv")]
    {"--hiding", "--text"} <= {*sys.argv} and "--own" not in given and usage(__doc__)
    seals = given[-2:-1] == ["--seals"] and Path([given.pop(), given.pop()][0]).resolve()
    match given:
        case "build", *source:
            build(*map(Path, source))
        case "keep", out, "--own":
            hides = keep(out := begun(Path(out).resolve(), new=False), among=Every, seals=seals)
            (left := unkept(out, "kept" if seals or all(Path(f"{x}.seal").exists() for x in indexes(out)) else "bare")) and sys.exit(
                f"NO: not kept: {', '.join(left)}"
            )
            hides or "--hiding" not in sys.argv or sys.exit("NO: completeness and hiding aren't checked for all")
        case "keep", out, *pins, "--rooms", only:
            keep(Path(out).resolve(), *pins, only=only.split(","), seals=seals)
        case "keep", out, *pins:
            keep(Path(out).resolve(), *pins, seals=seals)
        case "rooms", out, *words:
            all_rooms(Path(out).resolve(), *words, seals=seals)
        case "offer", out, public, *how if how in ([], ["--keep"], ["--sums"]):
            try:
                offer(Path(out).resolve(), Path(public).resolve(), *how)
            except No as why:
                sys.exit(print(f"Nothing is offered: {why}", file=sys.stderr) or 2)
            programs = {x: kernel.shown(Path(out, x, "proof.jsonl")) for x in kernel.batches(Path(out))}
            [lowered(x, y) for x in programs.values() for y in (None, *map(kernel.shown, Path(out).glob("0/twin.jsonl")))]
            kept = {x: home_of(y) for x, y in programs.items()}
            untexted(Path(out), "take") or door.offer(Path(out).resolve().name, kept, how != ["--sums"] and Path(public))
        case "accept", home, public:
            if kit := not Path(home, "pins").exists() and sheltered(home).resolve():
                kit = packing(kit)[0]
                home = private(private(private(CACHE) / "taken") / stand_in(kit).name)
            else:
                home = begun(Path(home).resolve(), new=False)
            fence(home, shared=())
            get = lambda name: handed(public, name, 2**28)
            sys.exit(not any([accept(home, get, kit), door.accept(home, get, kit)]))
        case "beside", *plans if plans:
            try:
                beside(*(Path(x).resolve() for x in plans if "=" not in x), links=[x for x in plans if "=" in x])
            except (Exception, SystemExit) as why:  # Only Lean's 1 is a no.
                if str(why) in ("2", "3") or str(why).endswith("ended with code 1"):
                    raise
                sys.exit(print(f"NO ANSWER: {ascii(str(why))}") or 3)
        case "take", _, file, sum if Path(file).name == "roster":
            digest(file) == sum or sys.exit("NO: the file has another digest")
            build, *alike = re.findall("[0-9a-f]{64}", Path(file).read_text())
            for path in filter(Path.exists, (CACHE / "lean" / x / "own.json" for x in alike)):
                if (old := json.loads(path.read_text()))["klv"] == build:
                    path.write_text(json.dumps(old | {"roster": alike, "take": True}))
                    print("noted in", path.parent)
        case "take", kit, file, sum, *program if len(program) < 2 and re.fullmatch(
            r"kept|base|own|twin|held\.\w{64}", name := Path(file).name
        ):
            digest(file) == sum or sys.exit("NO: the file has another digest")
            program = Path(kit, f"{[*program, 'proof'][0]}.thin")
            placed(
                program,
                name,
                lambda own: shutil.copyfile(file, own) and sum,
                "klt" if loads(next(program.open()))["toy"] else "klv",
            )
            for told in map(Path.read_text, Path(kit).glob("*.facts") if name == "base" else ()):
                for x in re.findall(r'"(?:program|total)": "([0-9a-f]{64})"', told):
                    if (path := CACHE / "lean" / x / "own.json").exists() and "own" in (
                        old := json.loads(path.read_text())
                    ):
                        path.write_text(json.dumps({"base": sum} | old))
        case _:
            usage(__doc__)
