# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The verifier: it checks replies with their scores and bits. client/src/road decides; this file carries files and runs the verifier.

    python3 check.py HOME FOLDER... [--show|--brief] [--line-alarm] [--running-alarm] [--take-padded]
                                                             the provider's answers, each named as its ask (run/ask.py)
    python3 check.py HOME --once                             the commit proofs alone, by Lean too if it has kept the files of all keys, and these have no links, totals or judges
    python3 check.py VK COMMITMENTS PUBLIC --once                   the same without a HOME; PUBLIC is the provider's folder, of which keep/ and judge/keep/ are read
    python3 check.py VK COMMITMENTS FOLDER --requests REQUESTS      one batch, for requests in tokens (spec/ENDS.md)
    python3 check.py VK COMMITMENTS FOLDER --committed LINES        the bits alone, of all numbers of a batch, as commitments. They are of a text only if its holder has checked the same batch, at that number (--show)

HOME, VK, COMMITMENTS and REQUESTS are the client's own. VK is the verifier key. It says what is proved, so it comes from your own indexer (kit.py) or from someone whom you trust. It may be packed, whole or file by file.
COMMITMENTS has the model's commitment, the key's digest, and the safeguards' commitment, which keys with bits want: {"model": "64 hex digits", "vk": ..., "safeguards": ...}. The names weights, kit and safeguard do too.
"judges": {NAME: ..., NAME.prompt: ...} has the commitments to a judge's model, and to its prompt and question.
Without a HOME sampled replies pass only as run/request.py has asked for them here. --text names the folder with tokenizer and chat form, whose digest COMMITMENTS has as "text". Only with it are control tokens and padding looked for.
"vouched" names someone apart from the provider who vouches for how the weights were made. If it says "nobody", a greedy reply passes only if it is exact.
"root" is the model's commitment under all layouts. It may stand for "model", unless it is of rows alone.
An empty file "total" in a batch's folder says that the key's program of that name proved it.
client/README.md lists the files of a FOLDER. Commit proofs and links are checked once (the verifier's --once anew), and a kept yes isn't checked again by the same build.

The verifier (proved/README.md) needs programs for the key. lean.py keep makes them, and they come first only if all of a key's are there. Those that proved/programs.sums lists are, but for the stored toy's, lowered from emit's files (readable/README.md), and come with this tree, with HOME, or from the folder lean in PUBLIC or FOLDER. Without them there is no verdict, but for a toy or with --unkept for an unlisted key by the provider's tool (verifier/), which the last line tells.
Lean's verifier is asked too if lean.py has kept a file for this key or, where some are lacking, if HOME/lean has the listed files that the provider offers (run/README.md; without a HOME, run/lean.py accept VK PUBLIC). --lean needed gives no verdict without its yes on the batches, for which these files do too, --lean off leaves it out,
and --lean FOLDER names another place than the cache's folder lean (own.py takes it). A batch whose program isn't kept gets no verdict. The last line says if Lean hasn't compared those of a set, but not for a whole set of emit's files, which rests on the theorems in readable/ instead.
A key that isn't listed is shown sound only once you have made it yourself, and Lean has kept all of it. Until then the last line marks it or, if client/src/road/unkept.txt says "refused", gives no verdict but for toys and with --unkept. --kept gives none in any case.
--abreast N runs so many checks at a time (3; a plain build up to 8 if there is room, which may share a batch), each for at most --seconds (3600). What is still due --hours (24) after its ask counts as missing. --toy takes a toy. --listed gives no verdict unless the builds in Rust are in SUMS.
A check counts all asks of the open group. --close ends that group, and sets objections aside. --exact passes exact replies alone. Each line has the names of the safeguards' bits that are set. These bar no pass; a reply without its bits does. Replies with far more tokens than their texts need don't pass, but with --take-padded. Replies pass as a group of 30 or more, or if all are exact.
Exit codes: 0 passed, 1 a no, 2 not passed (which accuses nobody), 3 no verdict (a verifier gave none, or the call or own files are at
fault), 4 an alarm, 5 pending (replies or proofs are still due),
6 consistent (under 30 replies, or under 30 of one length of prompt and temperature, each within its bar; beside one with 30, a temperature with fewer isn't judged if its prompts end by 1K and are asked at it alone; or bits without texts, which count only beside their clients' checks).
"""

import os
import sys

if __name__ == "__main__" and not sys.flags.isolated:  # No module comes from the caller's folders.
    os.execv(sys.executable, [sys.executable, "-I", *sys.argv])
if __name__ == "__main__":  # Python's own code 1 would read as a no.
    sys.excepthook = lambda *why: os._exit(sys.__excepthook__(*why) or 3)
os.umask(os.umask(0o77) | 0o22)  # What is built here is closed to the group.
sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
import argparse
import fcntl
import io
import json
import lzma
import re
import resource
import shutil
import signal
import stat
import subprocess
import tarfile
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext, suppress
from hashlib import blake2b, sha256
from importlib import import_module
from operator import itemgetter
from pathlib import Path
from threading import Lock

from own import STATE, No, begun, fence, handed, loads, private, sheltered
from plan.progress import cores, free_memory
from record import digest, tagged

ROAD, VERIFIER = (Path(__file__).resolve().parent / x for x in ("client/target/release/road", "verifier/target/release/verifier"))
CACHE = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "proved-inference"
SUMS = Path(os.environ.get("KL") or "/dev/null", "lean.sums")
SUMS = SUMS if SUMS.exists() else Path(__file__).resolve().parent / "run/lean.sums"
PROVED = Path(__file__).resolve().parent / "proved"
FV = PROVED / "out/fv"
LOWERED = Path(os.environ.get("KL") or "/dev/null", "programs.sums")
LOWERED = LOWERED if LOWERED.exists() else PROVED / "programs.sums"
REFUSED = (Path(__file__).resolve().parent / "client/src/road/unkept.txt").read_text().startswith("refused")
ASKS = STATE / "asks"  # by run/request.py
fetching = Lock()
alone = Lock()  # Lean's verifier takes up to 24 GB.


def unpack(packed, folder):
    """Writes only plain files, at most 1,024 and 256 MB."""
    try:
        plain = (unpacker := lzma.LZMADecompressor(memlimit=2**28)).decompress(packed, 2**28)
        if not unpacker.eof or unpacker.unused_data:
            raise lzma.LZMAError("it is cut, too large or followed by more")
        with tarfile.open(fileobj=io.BytesIO(plain), mode="r:") as files:
            for i, x in enumerate(files):
                if i >> 10 or x.type != tarfile.REGTYPE or x.issparse() or not re.fullmatch(r"\w[\w.-]*", x.name):
                    raise No("the verifier key holds more than plain files")
                (folder / x.name).write_bytes(files.extractfile(x).read())
    except (lzma.LZMAError, tarfile.TarError) as why:
        raise No(f"the verifier key can't be unpacked ({why}); give one of over 256 MB as a folder")


def parts(content, packed):
    if not packed:
        return (yield content)
    try:
        yield (unpacker := lzma.LZMADecompressor(memlimit=2**28)).decompress(content, 2**24)
        while not (unpacker.eof or unpacker.needs_input):
            yield unpacker.decompress(b"", 2**24)
        if not unpacker.eof or unpacker.unused_data:
            raise lzma.LZMAError("it is cut or followed by more")
    except lzma.LZMAError as why:
        raise No(f"a file can't be unpacked: {why}")


def packing(kit):
    """Where the key lies unpacked, and what is packed: an archive, or by name the files of a large key."""
    if kit.is_file():
        return CACHE / blake2b(packed := kit.read_bytes()).hexdigest(), packed
    if not (kit / "facts.xz").exists():
        return kit, None
    if len(names := sorted(os.listdir(kit))) >> 10 or not all(map(re.compile(r"\w[\w.-]*\.xz").fullmatch, names)):
        raise No("a packed verifier key holds more than packed files")
    packed, room = {}, 2**30  # for all together
    for name in names:
        room -= len(packed.setdefault(name[:-3], handed(kit, name, room)))
    return CACHE / digest(*(f"{name} {blake2b(x).hexdigest()}" for name, x in packed.items())), packed


def unpacked(kit):
    folder, packed = packing(kit)
    if packed is not None and not folder.exists():
        (part := work / "unpacked").mkdir()
        if type(packed) is bytes:
            unpack(packed, part)
        else:
            room = 2**31
            for name, content in packed.items():
                with open(part / name, "xb") as file:
                    if any((room := room - file.write(x)) < 0 for x in parts(content, True)):
                        raise No("the verifier key has over 2 GiB")
        with suppress(OSError):  # Another call was first.
            part.replace(folder)
    return folder


def write_new(path, text):
    """Whole or not at all."""
    with open(
        part := path.with_name(f".{path.name}.{os.urandom(4).hex()}"), "xb", opener=lambda *x: os.open(*x, 0o600)
    ) as file:
        file.write(text.encode())
    try:
        os.link(part, path)
    finally:
        part.unlink()


def locked(home):
    lock = os.open(home, os.O_RDONLY)
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        print("Waiting for another call on this home.", file=sys.stderr, flush=True)
        fcntl.flock(lock, fcntl.LOCK_EX)
    return lock


def batch_programs(kit):
    """The digests of those that Lean takes, and of the judges'."""
    told = {x.name: loads(handed(kit, x.name, 2**20)) for x in sorted(kit.glob("*facts"))}
    # Lean takes a judge only beside the served plan, and in whole slots.
    served = [y for x, y in told.items() if not ("judge-" in x or y.get("judge") or "rooms" in y)]
    judges = [y for x, y in told.items() if "judge-" in x and y.get("spans") == 1]
    return [[y[x] for y in some for x in ("program", "total") if re.fullmatch("[0-9a-f]{64}", str(y.get(x)))] for some in (served, judges)]


def twin_of(kit):
    return tagged(x.read_bytes()) if (x := kit / "twin.thin").exists() else None


def lowered_names(kit):
    """For each plan of the verifier: the batch program beside which it is kept, its folder there, and its name."""
    programs, beside = batch_programs(kit)[0], {x.stem: tagged(x.read_bytes()) for x in (*kit.glob("twin.thin"), *kit.glob("judge-*.proof.thin"))}
    return [(x, "proved", x) for x in programs] + [(x, f"proved.{y}", f"{x}.{sum}") for x in programs for y, sum in beside.items()]


def small_twins(twin, plan=None):
    """The digests of the listed small files for the twin with this digest. Plans may share one."""
    rows = [x.split() for x in SUMS.read_text().splitlines() if x.split()[1:2] == ["twin.small"]]
    return {row[0] for row in rows if row[-1] == twin and plan in (None, row[2])}


def whole(place, programs):
    """Whether all programs have their files there, also for a further copy."""
    told = {x.parent: json.loads(x.read_text()) for x in place.glob("*/own.json")}
    bases = {own.get("base") for x, own in told.items() if (x / "base").exists()}
    return all(
        x in told and ((x / "kept").exists() or told[x].get("base") in bases) for x in map(place.joinpath, programs)
    )


def stand_in(kit):
    """Where checks without a HOME find the files that a provider offers for Lean."""
    return CACHE / "taken" / digest(*batch_programs(kit)[0], twin_of(kit))


def lean_for(kit, home):
    """The folders with Lean's kept files for the kit's batch programs, and their digests. What the home has taken from the provider serves where these are incomplete."""
    programs, judges = batch_programs(kit)
    place = o.lean if isinstance(o.lean, Path) else CACHE / "lean"
    rows = [x.split() for x in SUMS.read_text().splitlines() if x[:1] not in "#"]
    alike = {row[2] for row in rows if row[1] == "roster"}
    listed = lambda x, key: any(row[0] == x[key] and ("roster" not in x or row[2] in alike) for row in rows)
    if home and o.lean in (None, "needed") and (home / "lean").exists() and not whole(place, programs):
        files = [json.loads(x.read_text()) for x in home.glob("lean/*/own.json")]
        if all(listed(x, key) for x in files for key in x.keys() & {"own", "small"}):
            if any((place / x / "own.json").exists() for x in programs):
                print(f"{place} is incomplete, so the home's files count, unless --lean names it", file=sys.stderr)
            place = home / "lean"
        else:
            print(f"{SUMS} no longer lists {home}/lean: run/call.py HOME lean, or run/lean.py accept, renews it", file=sys.stderr)
    sealed = lambda x: (x / "own.json").exists() and not (x / "bare").exists() > any(map(os.path.exists, (x / "kept", x / "own")))
    if o.lean != "off" and any((place / x / "bare").exists() and not sealed(place / x) for x in programs + judges):
        print(f"Lean hasn't checked all index records in {place}: run/lean.py keep PK --index-records PUBLIC/keep", file=sys.stderr)
    folders = {f"lean-{x}": place / x for x in programs * (o.lean != "off") if sealed(place / x)}
    sums, builds = {}, []
    on = lambda folder: itemgetter("klv", "base")({"base": None} | json.loads((folder / "own.json").read_text()))
    for folder in [*folders.values()]:  # The base may lie with a room that this kit lacks.
        near = [x.parent for x in sorted(folder.parent.glob("*/base")) if x.with_name("own.json").exists()]
        if not {*folders.values()}.intersection(near := [x for x in near if on(x) == on(folder)]):
            folders |= {f"lean-{x.name}": x for x in near[:1]}
    for folder in [*folders.values()][:1]:
        folders |= {f"lean-{x}": folder.with_name(x) for x in judges if sealed(folder.with_name(x))}
    for name, folder in folders.items():
        (folder / "sums").touch()
        own = dict(re.findall(r"^(held\.\w{64}) (\w{64})$", (folder / "sums").read_text(), re.M)) | json.loads(
            (folder / "own.json").read_text()
        )
        for i, x in enumerate(sorted(folder.glob("held." + "?" * 64), key=os.path.getmtime, reverse=True)):
            if (
                i >= 160 // len(folders)
                or blake2b(x.read_bytes()).hexdigest()[:64] != own.get(x.name)
                and (x.name in own or x.stat().st_mtime < time.time() - 600)
            ):
                x.unlink()  # The oldest go too. It is made again. A new one may be another call's.
        if "twin.small" in own and not (
            (small := folder / "twin.small").is_file()
            and (folder / "klo").is_file()
            and own["twin.small"] in small_twins(twin_of(kit))
            and blake2b(small.read_bytes()).hexdigest()[:64] == own["twin.small"]
        ):
            del own["twin.small"]  # The last line then says "on the batches alone".
            print(f"{small} isn't as {SUMS} lists it for this key: run/call.py HOME lean renews it", file=sys.stderr)
        own |= {"take": True} if own.get("text") is False else {}
        sums |= {f"{name}/{key}": x for key, x in own.items() if (folder / key).exists()}
        sums[f"{name}/on"] = own.get("base")
        builds.append(own)
    if not folders and o.lean not in (None, "off") or len({x["klv"] for x in builds}) > 1:
        raise No(
            "Lean has kept no file for this key, or its files are by several builds: run/lean.py keep each prover key again, a judge's too, or run/call.py HOME lean"
        )
    for folder, own in [*zip(folders.values(), builds)][:1]:  # Its program runs.
        if blake2b((tool := min(folder.glob("kl[tv]"))).read_bytes()).hexdigest()[:64] != own["klv"]:
            raise No("Lean's program has changed since its files were kept")
        if tool.name == "klv":
            note = "no mark"
            with suppress(OSError, subprocess.SubprocessError):  # The checks say so.
                note = subprocess.run([tool, "note"], capture_output=True, text=True, timeout=60).stdout.strip()[:40]
            known = f"prints {note}:" in SUMS.read_text()
            print(f"klv {own['klv'][:16]}, {note},", "as in" if known else "NOT that of", SUMS, file=sys.stderr)
    kinds = {"kept", "base", "own", "small", "twin"}
    if any(not listed(x, key) for x in builds if "take" in x for key in x.keys() & kinds):
        print(f"{SUMS} doesn't list all of Lean's files in {place}, where some are taken on trust", file=sys.stderr)
    sums["made"] = [x.name for x in place.glob("made/" + "?" * 64)]  # the keys that were made here
    sums["roster"] = [
        x for x in programs if f"lean-{x}" in folders and all(x in own.get("roster", ()) and ("text" in own) == ("text" in builds[0]) for own in builds)
    ]  # what Lean has found alike, or a whole set of emit's
    taken = "".join(x.get(key, "") for x in builds if "take" in x for key in ("kept", "base", "own", "small"))
    mine = b"".join(
        (handed(folder, ".own", 16) or b"") + "".join(x.get(key, "") for key in ("kept", "own")).encode()
        for folder, x in zip(folders.values(), builds)
        if "take" not in x
    )  # A yes on another folder's files doesn't count.
    return folders, sums | {
        "klv": x["klv"]
        + "".join(sums[key] for key in sorted(sums) if key.partition("/")[2].startswith("twin"))
        + "".join(y for y in judges if f"lean-{y}" in folders)
        + " twin" * any(key.partition("/")[2].startswith("twin") for key in sums)
        + f" {blake2b(mine, digest_size=8).hexdigest()}" * bool(mine)
        + f" {blake2b(taken.encode(), digest_size=8).hexdigest()} taken" * any("take" in y for y in builds)
        for x in builds
    }


def proved_for(kit, taken, heads, rooted):
    """The folders with the verifier's programs, and its build. The road holds them to the list, but for those made here."""
    sources, build = (subprocess.run(["env", FV, x], capture_output=True, timeout=60).stdout.strip() for x in ("sources", "--version"))
    len(sources) == 64 or sys.exit(f"the verifier doesn't start; ./build.sh proved builds it. {sources.decode()}")
    heads.is_dir() and not heads.is_symlink() and heads.chmod(0o700)
    folders, made = {"programs.sums": LOWERED, "heads": private(heads)}, []
    [x.unlink() for x in sorted(heads.glob("?" * 64), key=lambda x: x.lstat().st_mtime)[:-160]]
    fit = lambda places: next((y for y in places if (handed(y, "plan") or b"").startswith(sources + b" ")), None)
    owns, others, due = {}, {}, []
    for x, kind, name in lowered_names(kit):
        home = (o.lean if isinstance(o.lean, Path) else CACHE / "lean") / x
        own = json.loads(handed(home, "own.json") or "{}")
        here = name in own.get(kind, ()) and "take" not in own
        made += (mine := [f"{own[kind][0]} {name}"] if here and own.get("text") is not False else [])  # Else it must be listed.
        owns[name] = fit([home / kind] * bool(mine or here and own[kind][0] in LOWERED.read_text()))
        others[name] = fit([PROVED / "out" / name, taken / "proved" / name])
        if "text" in own:
            owns[name], others[name] = None, owns[name] or others[name]
        due += [name] * (kind == "proved" or rooted and kind == "proved.twin")
    # No theorem joins programs from schedules with those from the text, so a key has one kind.
    if not all(map(owns.get, due)) and any(map(owns.get, due)):
        (owns if all(map(others.get, due)) else others).update(dict.fromkeys(due))
    folders |= {f"fv-{name}": x or others[name] for name, x in owns.items()}
    return folders, {"fv": f"{sources.decode()} {digest(FV)} {build.decode()}", "lowered": made}


def largest(kit):
    """The bytes of a proof, by the client's own kit."""
    told = b"".join(handed(kit, path.name, 2**20) for path in kit.glob("*facts"))
    return max([2**26, *map(int, re.findall(rb'"largest": ([0-9]{1,9})\b', told))])


def listed(given, proof=2**26):
    """Where each plain file of the provider's lies, and the names of all else."""
    files, odd = {}, []
    for name, folder in given.items():
        for at, below, plain in os.walk(folder, onerror=sys.exit):
            for path in map(Path(at).joinpath, below + plain):
                about, own = path.lstat(), str(path.relative_to(folder))
                if stat.S_ISREG(about.st_mode) and about.st_size <= (
                    most := 2**30 if own == "replies" else proof if path.name == "proof" else 2**26
                ):
                    files[f"{name}/{own}"] = folder, own, most
                elif not stat.S_ISDIR(about.st_mode):
                    odd.append(f"{name}/{own}")
            if len(files) + len(odd) > 10**6:
                raise No("the folders hold too many files")
    return files, odd


def fetch(names):
    """Own copies, so that all verifiers see the same bytes."""
    for name in far.keys() & {*names}:
        if shutil.disk_usage(work).free < 2**31 + far[name][2]:
            raise No("the disk is nearly full")
        (path := work / name).parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(handed(*far.pop(name)) or b"")


def run(key, call, beside):
    with fetching:
        fetch(word.rpartition("=")[2] for word in call["words"])
    kept = work / call["words"][1]
    total = any(x[:6] == "batch=" and (work / x[6:]).with_name("total").exists() for x in call["words"])
    heavy = not call["lanes"] and (
        call["tool"] == "klo"
        or total
        or re.search(r"packed=.* spec=kit/[^ ]+\.spec", " ".join(call["words"]))  # shared rooms take minutes
        or call["words"][0] in ("pair", "judge", "commit")
        and kept.exists()
        and kept.stat().st_size >> 28
    )  # Rooms keep gigabytes.
    room = {
        "LEAN_NUM_THREADS": str(-(-len(os.sched_getaffinity(0)) // (1 if heavy else beside))),
        "LEAN_ABORT_ON_PANIC": "1",
    }
    toy = (
        o.toy
        and call["tool"] != "fv"
        and call["words"][0] in ("pair", "visit", "join", "kept", "judge", "commit")
        and (work / "klv/klt").exists()
    )  # Lean's tool for toys marks all that it says.
    try:
        with alone if heavy else nullcontext():
            done = subprocess.run(
                [
                    {
                        "thin": VERIFIER,
                        "fv": FV,
                        "true": "true",
                        "klv": "klv/klt" if toy else "klv/klv",
                        "klo": Path(call["words"][1]).with_name("klo"),
                    }[call["tool"]],
                    *call["words"],
                ],
                cwd=work,
                timeout=o.seconds,
                capture_output=True,
                text=True,
                errors="replace",
                env=os.environ | room,
            )
            if -done.returncode in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
                o.seconds = 0  # The calls that wait came too late for this signal.
        code, said = done.returncode, (
            "nothing: it was killed, most likely for lack of memory"
            if done.returncode in (-6, -9)
            else done.stdout + done.stderr[-200:] * (not done.stdout)
        )
        if toy:
            code, said = {4: 0, 5: 2}.get(code, code), re.sub("(?m)^TOY ", "", said)
        return {"key": key, "code": code, "said": said}
    except subprocess.TimeoutExpired:
        return {"key": key, "code": -1, "said": "nothing in time"}
    except OSError as why:
        return {"key": key, "code": -1, "said": f"nothing, since {os.path.realpath(work / (why.filename or call['tool']))} doesn't start ({why.strerror})"}


def terse(why):
    """It may hold names that others chose, which must not read as further lines."""
    return re.sub("(?<=^.{300}).+", " ... (cut; no verdict)", re.sub(" +", " ", str(why).encode("unicode_escape").decode()))


def indented(line):
    """Only the road starts a line at the left edge, and a key's note is cut."""
    if re.match(r"(of \S* alone )?its maker notes: ", line):
        line = re.sub("(?s)(?<=^.{400}).+", " (cut)", re.sub(" +", " ", line))
    return "".join(c if c.isprintable() else "\n    " if c == "\n" else "\ufffd" for c in line)


def walk(home, appended):
    while True:
        road, calls = (
            subprocess.run(
                ["sh", "-c", 'ulimit -v 8000000; exec "$0" > said', ROAD], cwd=work, timeout=600
            ),
            {},
        )
        for kind, name, x in (json.loads(line) for line in (work / "said").open("rb") if line.endswith(b"\n")):
            if kind == "say":
                print(terse(x) if x.startswith("NO VERDICT: ") else indented(x))
            elif kind == "keep" and home:
                with suppress(FileExistsError):
                    write_new(home / name, x)
            elif kind == "add" and appended[name] and x not in appended[name].read_text().split("\n"):
                with appended[name].open("a") as file:
                    print(x, file=file)
            elif kind == "made":
                (work / "made" / name).write_bytes(x.encode())
            elif kind in ("call", "answer"):
                calls[name] = x
        if road.returncode != 9:
            return (
                road.returncode
                if 0 <= road.returncode <= 6
                else sys.exit(
                    f"the road ended with code {road.returncode}"
                    + ", most likely for lack of memory (it may take 8 GB): this HOME or an answer holds too many long texts"
                    * (road.returncode in (-6, -9))
                )
            )
        answers = [
            {"key": key, "said": calls.pop(key)} for key, x in [*calls.items()] if type(x) is str
        ]  # sums that the road needn't make again
        for key, call in calls.items():
            (work / "made" / key).write_bytes(call["given"].encode())
        width = min((x["lanes"] for x in calls.values() if x["lanes"]), default=0)
        with ThreadPoolExecutor(width) if width > (o.abreast or 3) else nullcontext(pool) as lanes:
            share = min(len(calls), o.abreast or 3)
            jobs = [(lanes if x[1]["lanes"] else pool).submit(run, *x, share) for x in calls.items()]
            try:
                answers += [job.result() for job in jobs]
            except KeyboardInterrupt:  # What has ended is kept.
                o.seconds = 0
                answers += [job.result() for job in jobs]
        with (work / "answers").open("a") as file:
            file.writelines(json.dumps(x) + "\n" for x in answers)


def builds(*programs):
    """Says whether the programs are those of the file SUMS."""
    sums, known = {x.name: sha256(x.read_bytes()).hexdigest() for x in programs}, Path(__file__).with_name("SUMS")
    found = known.exists() and {*sums.values()} <= {*known.read_text().split()}
    print(
        *(f"{name} {x[:16]}," for name, x in sums.items()),
        "the listed builds" if found else "not the listed builds",
        file=sys.stderr,
        flush=True,
    )
    if o.listed and not found:
        raise No("the verifier isn't the listed build")


def main():
    global far
    first, *rest = o.paths
    if home := first if (first / "pins").exists() else None:
        locked(home)
        own, given = {name: home / name for name in ("pins", "kit", "keep", "text", "asked", "checked")}, {
            f"given/{x.name}": x for x in rest
        }
    else:
        [ids, folder] = rest
        own, given = {"pins": ids, "kit": unpacked(first), "requests": o.requests, "committed": o.committed, "text": o.text}, {
            "given/own/batches/0": folder
        }
    if absent := [x for x in given.values() if not x.is_dir()] + [
        x for x in own.values() if x and not x.exists() and x.parent != home
    ]:
        raise No(f"{absent[0]} isn't there")
    if not (home or o.once or (folder / "proof").exists()) and (folder / "batches").is_dir():
        print(f"{terse(folder)} looks like an answer of a door, which takes a HOME; without one give a single batch's folder.", file=sys.stderr)
    if not (home or o.toy) and b'"toy":true' in next(next(own["kit"].glob("*ranges.thin"), own["pins"]).open("rb"), b""):
        raise No("this key is a toy's, which takes --toy")
    if o.text and b'"text"' not in own["pins"].read_bytes():
        raise No("--text wants the digest text among the commitments")
    if home and (o.requests or o.committed or o.text or len(given) < len(rest)):
        raise No("a HOME takes no --requests, --committed or --text, and no two folders of one name")
    for name in filter(own.get, ("committed", "requests")):  # It may be handed.
        (copy := work / f".{name}").write_bytes(handed(own[name].parent, own[name].name, 2**28))
        own[name] = copy
    lean, sums = lean_for(own["kit"], home or stand_in(own["kit"]))
    lowered, fv = proved_for(*(places := (own["kit"], home or stand_in(own["kit"]), (home or CACHE) / "heads", b'"root"' in own["pins"].read_bytes())))
    if not home and (folder / "lean").is_dir() and any(not x or o.once and places[1] in x.parents for x in lowered.values()):
        import_module("proved.door").accept(private(private(places[1].parent) / places[1].name), lambda name: handed(folder, name, 2**28), own["kit"])
        lowered, fv = proved_for(*places)
    print(fv["fv"][130:] + ". Its list is", LOWERED, file=sys.stderr)
    (notes := (home or CACHE) / "notes").touch(mode=0o600)
    asks = sheltered(ASKS) if o.requests and ASKS.exists() else None
    own = {
        name: path
        for name, path in (
            own | lean | lowered | {"notes": notes, "asks": asks, "klv": next(iter(lean.values()), None)}
        ).items()
        if path
    }
    builds(FV, ROAD, *[VERIFIER] * (lent := (o.toy or o.unkept) and VERIFIER.exists()))
    far, odd = listed(given, largest(own["kit"]))
    far, odd = ({x: y[x] for x in y if not re.match("given/own/batches/0/lean($|/)", x)} for y in (far, dict.fromkeys(odd)))
    if public := o.once and not home:
        far = {
            x[1].replace("judge/keep/", "keep/judge."): x
            for x in far.values()
            if re.fullmatch(r"(judge/)?keep/[\w-]+\.(proof|names|receipt)", x[1], re.A)
        }
    names = [
        *far,
        *own,
        *([] if home else [f"named/{o.named if len(o.named) == 64 else folder.name}"]),
        *(f"{name}/{x.name}" for name, path in own.items() if path.is_dir() for x in path.glob("[!.]*")),
    ]
    for name, path in own.items():
        (work / name).symlink_to(path)
    (work / "made").mkdir()
    (work / "answers").touch()
    fetch([name for name in far if not name.endswith(("proof", ".link"))])
    case = {
        "files": names,
        "odd": [*odd],
        "folders": [x.name for x in rest] if home else ["own"] * (not public),
        "road": digest(ROAD),
        "thin": digest(VERIFIER) if lent else None,
        "salt": os.urandom(16).hex() * (not home),
        "due": int(time.time() - 3600 * min(o.hours, 10**5)),
        "needed": o.lean not in (None, "off"),
        "lanes": min(o.abreast or (1 if fv["fv"].endswith("with fast/") else cores()), 8),  # A fast build takes all cores.
        "memory": 10**6 if o.abreast else max(0, free_memory() // 10**6 - 24000 * bool(lean)),  # megabytes
    }
    (work / "case").write_text(json.dumps(sums | fv | case | {key: x for key, x in vars(o).items() if x is True}))
    return walk(home, {"notes": notes, "asks": asks} | {name: x / "sums" for name, x in lean.items()})


if __name__ == "__main__":
    parser, absolute = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False), lambda path: Path(path).resolve()
    for name, count in ("paths", "+"), ("--committed", None), ("--requests", None), ("--text", None):
        parser.add_argument(name, type=lambda path: Path(os.path.abspath(path)), nargs=count)
    parser.add_argument("--lean", type=lambda word: word if word in ("needed", "off") else absolute(word))
    for flag in (
        "--once",
        "--close",
        "--exact",
        "--show",
        "--brief",
        "--line-alarm",
        "--running-alarm",
        "--take-padded",
        "--toy",
        "--listed",
        "--kept",
        "--unkept",
    ):
        parser.add_argument(flag, action="store_true")
    parser.add_argument("--abreast", type=int)
    parser.add_argument("--seconds", type=int, default=3600)
    parser.add_argument("--hours", type=float, default=24)
    parser.error = lambda why: parser.exit(3, f"{__doc__}\nNO VERDICT: {terse(why)}\n")
    o = parser.parse_args()
    sys.stdout.reconfigure(errors="replace")
    if not (o.paths[0] / "pins").exists() and (
        len(o.paths) != 3 or o.once + bool(o.requests) + bool(o.committed) != 1
    ):
        parser.error("give a HOME, or else VK COMMITMENTS FOLDER with --requests, --committed or --once")
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    try:
        keyed = not (sheltered(o.paths[0], there=True) / "pins").exists()
        [sheltered(x, there=True) for x in (keyed and o.paths[1], o.committed, o.requests, o.text) if x]  # Else another account can lay it later.
        if linked := [y for x in (keyed and o.paths[0], o.text) if x for y in x.glob("*") if y.is_symlink()]:
            raise No(f"{linked[0]} is a link, and a key or --text has plain files alone")
        if hidden := [y for x in (o.paths[0], o.text) if x for y in x.glob("*") if sheltered(y).match(".*facts") or y.match(".*.thin")]:
            raise No(f"{hidden[0]} is no file of a key")
        o.named, o.paths, o.text = o.paths[-1].name, [*map(absolute, o.paths)], o.text and absolute(o.text)
        used = [
            begun(x, new=False)
            for x in ((o.paths[0] / "pins").exists() and o.paths[0], o.lean)
            if isinstance(x, Path) and x != absolute(CACHE / "lean")
        ]
        fence(private(CACHE), *used, *[ASKS] * bool(o.requests), shared=())
        for name in signal.SIGTERM, signal.SIGHUP:
            signal.signal(name, signal.default_int_handler)
        with tempfile.TemporaryDirectory(prefix="work.", dir=CACHE) as work, ThreadPoolExecutor(o.abreast or 3) as pool:
            work = Path(work)
            code = main()
    except BaseException as why:
        code = print("NO VERDICT:", terse(str(why) or type(why).__name__)) or 3
    sys.exit(code)
