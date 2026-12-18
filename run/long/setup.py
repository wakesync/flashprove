# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A site with length keys for long requests (run/rooms.py), from released weights to a client's yes.

    python3 run/long/setup.py setup CHECKPOINT SITE [--length-keys bf16-16K,bf16-32K,bf16-64K,bf16-128K] [--table FILE] [--prover-key PK] [--open NAMES] [--seating length|booked] [--total] [--ahead | --bare | --ids] [--linked] [setup.py's --safeguards, --converted, --samples, --member, --served, --beside, --same-copy, --share, --mark, --log, --turn, --cards, --published, --unkept]
    python3 run/long/setup.py plan PK SETTINGS [--length-keys ...] [--table FILE] [--linked]

setup converts Llama 4 Maverick, or with the keys of a class any of its models, makes the keys, commits, and makes and checks the commit proofs. It prints the four digests. The same call goes on behind the last step that ended.
--converted links the folder of run/convert.py ten, or "plain" of another site. The keys are those of examples/long-bf16.par, and --table has others, for toys.
--linked is as in run/kit.py, and goes where the keys are planned. A site with other keys --beside this one then keeps both commitments. With --prover-key, linked since, a standing site gets linked: it serves again when the call has ended, under new digests.
plan does that step ahead, without cards, for setup's --prover-key, which is copied. PK has the prover and commit keys. One of kit.py without rooms.json names bf16's by their length, and takes the names of --length-keys. PK shows the model. SETTINGS is a folder with settings.json, for tables in integers.
--open names the keys that prove their first batch now and then serve. Without it these are all. A later call may open more. --ahead ends behind the audits and the fits, ahead of the commitments, and --bare ahead of these and the writer. --ids ends behind the commit proofs and the verifier key, and prints both commitments and the key's digest; it lays no writer. With --published anyone can so make the first commitment again. A file SITE/STOP ends the call behind a step. If it holds keep, index, unchecked, first, ROOM.first, walked or checked, the call ends ahead of that step, with all fits made.
--total has a site in bf16 serve all batches by the total program. That is fixed with the site, and SITE/public/total shows it.
"""

import argparse
import fcntl
import filecmp
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from functools import cache, partial
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))
from batches import Shape
from faults import pad
from own import begun, fence, marked, set_aside, private as closed, sheltered
from plan.master import follows
from record import APART, chunked, folder_sum
from run import board, guard, keeps, published, rooms, seeds
from run.long import fit
from run import setup as steps
from run.ask import text_sum
from run.lean import vouched

USUAL = "--searchers 8"
ENDS = "", "-link", ".setup", ".master"
NAMED = "keep", "index", "unchecked", "first", "walked", "checked"
GIB = {
    "plain": 770,
    "packed": 430,
    "served": 730,
    "keep": 420,
    "far keep": 830,
    "index": 70,  # for each room, total program and commit program
    "apart": 500,
    "far apart": 910,
    "walked": 220,
    "far walked": 680,
    "spare": 160,
}  # of disk, as in run/ROOMS.md; "spare" is for plans and kits
of_class, listed = False, cache(published.listed)


def enter(**places):
    """setup.py's steps read where they work from their module."""
    vars(steps).update(places)


def named():
    """The step that STOP names, if it names one."""
    word = path.read_text().strip() if (path := o.site / "STOP").exists() else ""
    return word * (word in (*NAMED, *(f"{name}.first" for name in opened)))


def step(make, place):
    due = named() in (name := make.__name__, name.split(".")[-1]) and not (private / "done" / name).exists()
    if due or not named() and (o.site / "STOP").exists():
        sys.exit(f"{o.site}/STOP is there. Remove it, and call again.")
    steps.step(make, place)


def built(*parts):
    if subprocess.run(["sh", ROOT / "build.sh", *parts]).returncode:
        sys.exit("build.sh failed, as its lines above say. A machine runs ./build.sh fetch once first.")


def alone():
    """The locks pass to the programs, which may outlive this call. The second is the service's."""
    enter(held=[os.open(path, os.O_RDONLY) for path in (private, *private.glob("keep"))])
    try:
        [fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB) for lock in steps.held]
    except BlockingIOError:
        sys.exit(f"Another call, a program that it started, or the service still works in {o.site}.")
    if any(os.path.lexists(private / x) for x in ("taken", "lent")) and steps.origin(private) != private.resolve():
        steps.hold_group(steps.origin(private))


def ahead(inner):
    """What would stop the call hours later."""
    due = {
        "plain": not (o.converted or bare or (private / "done/converted").exists()),
        "served": not (o.served or o.ids or o.bare),
        "packed": spread
        and not (o.beside and any(steps.earlier.glob("model/*/*.packed")))
        and not (o.converted and any(o.converted.glob("*/*.packed"))),
        "keep": True,
        "index": not (o.plan and all(steps.indexed().values())),
        "apart": linked and not (o.beside and any(steps.earlier.glob("apart/root"))),
        "walked": not o.ids,
        "spare": True,
    }
    wanted = sum(
        GIB.get("far " * bare + name, GIB[name]) * (len(site["rooms"]) * (1 + far) + 2 if name == "index" else 1)
        for name, x in due.items()
        if x and not (private / "done" / name).exists() and not (o.ahead and name in ("keep", "index", "apart", "walked"))
    )  # --ahead ends before these
    o.converted and function != "hybrid" or of_class or o.drawn or steps.member.admitted("long" if far or paired else function.replace("ints", "ten"), o.checkpoint, fixes, *o.plan.glob("record/model") if bare and o.plan else ())
    wanted -= (
        sum(x.stat().st_size for x in private.glob("keep/master/*")) >> 30
        if not (private / "done/keep").exists()
        else 0
    )
    if not (ROOT / "build/prove").exists():
        sys.exit("Build the prover first (run/README.md).")
    if Path("/proc/swaps").read_text().splitlines()[1:]:
        sys.exit("This machine has swap, where secrets would stay.")
    if (
        not o.turn
        and subprocess.getoutput("nvidia-smi --query-gpu=ecc.mode.current --format=csv,noheader")
        .split()
        .count("Enabled")
        < 8
    ):
        sys.exit("This takes eight GPUs with ECC on.")
    if (free := shutil.disk_usage(private).free >> 30) < wanted:
        sys.exit(f"The steps ahead need about {wanted:,} GiB in {o.site}, and {free:,} are free.")
    if o.guard and not o.plan:
        guard.read(o.guard, inner["num_hidden_layers"], inner["hidden_size"])


def plain(out):
    if o.converted or toy or bare:
        return out.symlink_to(o.converted or o.checkpoint / ("converted" if toy and function not in steps.FLOATS else "."))
    steps.run(sys.executable, "run/convert.py", "ten", o.checkpoint, out, cards=True)


def own_files():
    """Whether this call or run/all.py converted them. Other sites may read handed ones."""
    return not o.beside and o.converted in (None, o.site.with_name("converted"))


def converted(out):
    """Long bf16 has its frame's small files here."""
    if toy or not far:
        out.symlink_to(steps.earlier / out.name if o.beside and not bare else private / "plain")
    else:
        steps.run(sys.executable, "-m", "functions.far.frame", private / "plain", out, *(f"{key}={json.dumps(x)}" for key, x in (shape | {"fixes": fixes}).items()))


def renamed():
    """A plan of kit.py names bf16 rooms by their length: their folders, by the names of --length-keys. Also a function that renames a path."""
    named = (
        {}
        if (o.plan / rooms.TABLE).exists()
        else {
            f"{row['record']['length']}{kind}": f"{name}{kind}"
            for name, row in site["rooms"].items()
            if "length" in row["record"]
            for kind in ("", "-total")
        }
    )
    return named, lambda path: Path(*(named.get(part, part) for part in Path(path).parts))


def plans(out):
    """A copy, since later steps write beside the programs."""
    if not (bare or of_class or all(steps.alike_settings(o.plan, json.loads(x.read_text())) for x in private.glob("converted/settings.json"))):
        sys.exit(f"{o.plan} was planned with other settings.")
    named, moved = renamed()
    if missing := [
        name
        for name in site["rooms"]
        if not (o.plan / ({v: k for k, v in named.items()}.get(name, name)) / "proof.jsonl").exists()
    ]:
        sys.exit(f"{o.plan} has no key {missing[0]}.")
    if others := {path.parent.name for path in o.plan.glob("*/proof.jsonl")} - {
        *named,
        *site["rooms"],
        *(f"{name}-total" for name in site["rooms"]),
    }:
        sys.exit(f"{o.plan} also has {', '.join(sorted(others))}. A site takes all keys of its set.")
    listed(o.plan) or trusted()
    paths = handed()
    out.mkdir()
    for path in paths:  # Links stay relative.
        new = out / moved(path.relative_to(o.plan))
        (
            new.symlink_to(moved(os.path.relpath(path.resolve(), path.parent)))
            if path.is_symlink()
            else new.mkdir() if path.is_dir() else shutil.copyfile(path, new)
        )
    trusted(out)
    of_class or (out / rooms.TABLE).exists() or (out / rooms.TABLE).write_text(json.dumps(site["rooms"], indent=0) + "\n")


def trusted(copy=None):
    """No audit reads setups, so a plan must be one's own, or its copy a listed one."""
    if steps.mine(o.plan, False):  # A listed class is spared its audits, so it must give the listed key.
        return copy and of_class and (row := listed(copy)) and copy.with_name("listed").write_text(row[2])
    if not (row := copy and published.copied(copy)):
        sys.exit(f"{o.plan} wasn't planned here, and no audit reads its setups. If you trust it, own.py takes it.")
    copy.with_name("listed").write_text(row[2])


def handed():
    """What is taken of a plan. The prover must find only what the audits read."""
    pairs = (f"{x}{end}" for twin, x in APART.values() for x, end in ((twin, ""), *((x, y) for y in ENDS)))
    once = "setup", "master", "guard.setup", "guard.master", "guard", "link", "guard-link"
    known = {"setup", "ranges", *(f"0/{x}" for x in (*once, *pairs))}
    for room in {x.parent.name for x in o.plan.glob("*/proof.jsonl")} - {"0"}:
        known |= {f"{room}/{x}" for x in ("proof", "setup", "index.setup", "index", *["total"] * far)}
    below = lambda x, *names: bool(of_class) and x.relative_to(o.plan).parts[:1] in [(name,) for name in names]
    left = "samples", *"123456789"[steps.mine(o.plan, False) :]  # The own plan may hold the model's programs.
    known |= {f"1/{x.removeprefix('0/')}" for x in known if of_class and not x.endswith("/setup")}
    found = {*o.plan.rglob("*.jsonl"), *o.plan.glob("[1-9]" * (not of_class) or "none")}
    found |= {x for x in o.plan.rglob("*.own") if x.stem not in ("", ".own", "proof.jsonl", "total.jsonl")}
    if odd := [
        *{x for x in found if not below(x, *left)} - {o.plan / f"{x}.jsonl" for x in known},
        *(x for x in o.plan.rglob("own") if not x.is_symlink()),
    ]:
        sys.exit(f"{ascii(str(odd[0]))} would be proved, and no audit reads it.")
    moves = ["*.moves*"] * (not of_class or bool(listed(o.plan)))  # Else the kit asks Lean for the pins.
    paths = sorted(
        {x for x in o.plan.rglob("*") if not below(x, *left)}
        - {x for name in (*moves, "*.fit*", "examined", ".own", "own") for x in o.plan.rglob(name)}
    )
    if odd := [
        x
        for x in paths
        if not (x.resolve().is_relative_to(o.plan) and (x.is_file() or x.is_dir()))
        or below(x.resolve(), "1", *left) > below(x, "1")
    ]:
        sys.exit(f"{ascii(str(odd[0]))} is no plain file of this prover key.")
    if odd := [x for x in paths if x.match("*master.jsonl") and not follows(x)] + steps.unsplit(o.plan):
        sys.exit(f"{ascii(str(odd[0]))} doesn't follow from the setup, or has other salts.")
    return steps.listed_only(o.plan, paths)


def lasts(*programs):
    """Whether the first copy, which setup opens, can take four more proofs by the dearest of these. Lean counts all at that price."""
    keep, found = private / "keep", [*map(keeps.opens, private.glob("plans/*/proof.jsonl"))]
    t = max(*(t for *_, t in found), *(int(x.read_text()) for x in steps.maker(keep).glob("dearest")), 1)
    dearest = max(keeps.opens(x)[2] for x in programs)
    tails = min(tails for _, counts, _ in found for _, tails in counts[1:])
    most = (tails - pad(tails) - 2) // max(t, dearest * (not toy))
    fresh = most - max(2, most // 32) - sum(x.stat().st_size for x in steps.maker(keep).glob("served"))
    return (
        (keep / "key").exists()
        and (site["plain"] or any(keep.glob("*.tree.*")))
        and fresh * t >= 4 * dearest
    )


def link_later():
    """The site's plan, linked since, brings the programs for links. They open the first copy."""
    plans = private / "plans"
    if not (public / "ids.json").exists():
        sys.exit(f"End the setup of {o.site} first, without --linked.")
    if not ((private / "done/apart").exists() or lasts(*(o.plan / f"0/{name}.jsonl" for name, _ in APART.values()))):
        sys.exit("Links need the first copy of the weights, which is used up or nearly so.")
    trusted()
    for path in (taken := handed()):
        if (
            path.suffix == ".jsonl"
            and (to := plans / renamed()[1](path.relative_to(o.plan))).exists()
            and not filecmp.cmp(path, to, shallow=False)
        ):
            sys.exit(f"{path} isn't of this site's keys.")
    for path in sorted(
        (x for names in APART.values() for name in names for x in o.plan.glob(f"0/{name}[.-]*") if x in taken),
        key=lambda x: x.name == "twin.jsonl",
    ):
        shutil.copyfile(path, part := plans / "0/.part")
        part.rename(plans / "0" / path.name)  # The twin shows that the plan is linked, so it comes last.
    of_class and steps.run(sys.executable, "-m", "plan.twin", plans, "1")


def model(out):
    if not far:
        return steps.unconverted(out) if bare else steps.model(out)
    if json.loads((o.site / "text/chat.json").read_text())["moved"]:
        sys.exit("bf16's length keys need the tokenizer's own number for No as the all-clear word.")
    shutil.copytree(
        (private / "converted").resolve(), out, copy_function=os.symlink, ignore=shutil.ignore_patterns("safeguard")
    )
    lines = steps.header(steps.setup)["config"]["ends"]["lines"]
    steps.guarded(out, steps.inner["num_hidden_layers"], steps.inner["hidden_size"], lines)


def packed(out):
    for path in steps.earlier.glob("model/*/*.packed") if o.beside and spread else ():
        os.path.lexists(own := private / path.relative_to(steps.earlier)) or own.symlink_to(path)
    toy or not spread or any(private.glob("model/*/*.packed")) or steps.run(
        sys.executable, "pack.py", o.plan / "proof.jsonl", private / "model"
    )
    out.touch()


def programs(out):
    if of_class:
        (private / "record").exists() and set_aside(private, o.plan / "own", o.plan / "1")  # of a join that broke off
        steps.joined(o.plan)
    os.path.lexists(o.plan / "own") or (o.plan / "own").symlink_to("1" if of_class else "0")
    out.symlink_to(o.plan)


def weights(out):
    """The model's files and the tapes of the plan, which the one-time programs read."""
    if of_class:
        o.member and steps.held_to(o.plan)
        steps.run(sys.executable, "-m", "functions.menu.member", of_class, private / "model", out, "fill")
    else:
        out.mkdir()
        [(out / path.name).symlink_to(path) for path in (private / "model").iterdir()]
    for name in *(path.name for path in o.plan.glob("0/tape*")), *["words"] * bool(of_class):
        (out / name).symlink_to(f"../programs/own/{name}")


def fitting(names):
    """Fits need no cards, so they run beside them, in a fifth of the host's free memory."""
    global fitter
    abreast = max(1, min(4, (share := fit.free_on_host() // 5 // fit.GB) // 90))
    fitter, found = ThreadPoolExecutor(abreast), {}
    site["plain"] or fit.dry_prover()
    for name in names:
        (make := partial(fitted, rooms.Room(name, o.site), max(1, share // abreast))).__name__ = f"{name}.fitted"
        found[name] = fitter.submit(steps.step, make, private / make.__name__)
    return found


def fitted(room, memory, out):
    """The prover's words on memory, for this machine."""
    for path in filter(Path.exists, {room.path, room.path.with_name("total.jsonl")} if not site["plain"] else ()):
        for slow in [], ["--slow"]:
            words = "nice", "-n19", sys.executable, "run/long/fit.py", path, private / "weights", "--out", f"{path}.fit"
            words = *words, "--memory", memory, *slow
            fast = ["--binary-runs", 3]  # vLLM ends ahead of the slow route, and of keys in bf16 (rooms.beside).
            beside = "--beside", 0 if bare else rooms.ASLEEP
            for more in [] if room.long or slow else [[*fast, "--no-rest"], ["--no-rest"], fast]:
                if not steps.run(*words, "--first", *beside, *more, spare=3):
                    break
            else:
                room.long or slow or bare or print(
                    f"Length key {room.name} has no fit beside a sleeping vLLM (see the log).", flush=True
                )
                steps.run(*words)
    Path(f"{room.path}.fit").exists() or (private / f"{room.ahead}words").write_text(
        "--check --defer --pin --padding skip --room 80"
    )
    out.touch()


def score():
    """It reads the checkpoint, of which vLLM has its own copy in Maverick."""
    due = not (toy or o.ahead or (private / "done/scored").exists())
    for make in steps.bounded, *[steps.scored] * due:
        step(make, private / make.__name__)
    due and steps.kind == "twelve" and steps.uncache(o.checkpoint)


def commit(names):
    """The rooms share both stacks, so they are set up like one plan."""
    o.plan = private / "plans"
    global fits
    step(weights, private / "weights")
    steps.dealt(private / "weights")
    planning = ThreadPoolExecutor(1).submit(step, programs, private / "programs")
    of_class and score()
    planning.result()
    o.bare and sys.exit()
    fits = fitting(filter(opened.__contains__, names * (not o.ids)))
    try:
        return committed(names)
    finally:
        fitter.shutdown(cancel_futures=not named())
        for name in [name for name, job in fits.items() if not job.cancelled() and job.exception()]:
            print(f"Length key {name} has no fit, and {private}/log may say why.", flush=True)


@contextmanager
def halting():
    """What fails under the PRF keys of a site that serves stops its service too."""
    try:
        yield
    except BaseException as why:
        if (public / "ids.json").exists() and "/STOP is there" not in str(why):
            steps.mark_halt(f"Setup failed under the PRF keys of {o.site}: {why}")
        raise


def close_spools():
    """The doors of this site's spools shut, since new IDs end them. A service that starts there opens its door again."""
    watched = json.loads(path.read_text()) if (path := private / "watched").exists() else ()
    read = lambda path: path.read_bytes() if path.is_file() else b""
    mark = [json.loads((public / "ids.json").read_text()), read(private / "name").decode()]
    same = [Path(x).parent for _, x, _, number in watched if os.path.isdir(x) and os.lstat(x).st_ino == number]
    spools = [x for x in same if board.parsed(read(x / ".stage/site")) == mark]
    [*map(Path.touch, laid := [x / "HALTED" for x in spools if not (x / "HALTED").exists()])]
    for ask in (ask for spool in spools for ask in spool.glob("in/[!.]*")):
        replies = ask.parent.with_name("out") / "replies" / ask.name
        if not replies.exists() or any(map(board.waits, map(board.parsed, replies.read_bytes().splitlines()))):
            [*map(Path.unlink, laid)]
            sys.exit(
                f"{ascii(str(ask))} has open lines, which links would end. Run service.py on its spool with --drain, or erase it if it is no ask."
            )


def relink():
    """Kit and public proofs are made aside, and go in behind the verifier's yes."""
    steps.together()
    close_spools()
    work = set_aside(private, private / "linking")
    work.mkdir()
    if subprocess.run(
        [sys.executable, "-m", "run.rooms", private / "programs", private / "unchecked", work / "kits"],
        cwd=ROOT,
        stdin=subprocess.DEVNULL,
        stdout=open(private / "log", "a"),
        pass_fds=steps.held,
    ).returncode:
        sys.exit(f"No verifier keys were made, and {private}/log may say why. A start of the service opens the door again.")
    (work / "kit").mkdir()
    rooms.join(work / "kits", work / "kit", o.seating)
    enter(room=(room := rooms.Room(opened[0], o.site)))
    room.verifier = lambda name: rooms.verifier(work / "kit", name, room.ahead)
    with halting():
        steps.tested()
        step(steps.apart, private / "apart")
        steps.checked(work / "keep")
    work.rename(private / "linked")


def swap():
    """Without its IDs the site doesn't serve, so they go first. The old files wait in private/unlinked."""
    (old := private / "unlinked").mkdir(exist_ok=True)
    for path in public / "ids.json", private / "kits", private / "kit", public / "keep":
        (old / path.name).exists() or path.rename(old / path.name)
        (new := private / "linked" / path.name).exists() and new.rename(path)
    (private / "linked").rmdir()
    print(
        "The model's commitment is new. Asks that wait, clients' homes and spools of the old ones have ended, and the doors of these spools are shut.",
        flush=True,
    )


def committed(names):
    global making
    if later and not (o.ahead or (private / "linked").exists()):
        relink()
    (private / "linked").exists() and swap()
    if making := not (private / "done/kits").exists():  # Its audits need no cards, so they run beside them.
        part = set_aside(private, private / "kits.part")
        making = subprocess.Popen(
            ["nice", "-n19", sys.executable, "-m", "run.rooms", private / "programs", private / "unchecked", part],
            cwd=ROOT,
            stdin=subprocess.PIPE,
            stdout=open(private / "log", "a"),
        )
    if o.ahead:
        making and making.communicate(b"end")
        [job.result() for job in (*fits.values(), aside)]
        sys.exit(making and making.returncode and f"The keys fail, and {private}/log may say why.")
    try:
        for make in steps.keep, steps.index, steps.unchecked, *[steps.apart] * bool(steps.linked()), kits, kit:
            step(make, private / make.__name__)
    finally:
        making and making.terminate()
    if o.ids:
        sys.exit(
            print(
                "Commitments and verifier key, ahead of the verifier's yes:",
                next(private.glob("apart/root/public/*.id"), private / "keep/public/weights.id").read_bytes().hex(),
                (private / "keep/public/safeguard.id").read_bytes().hex(),
                folder_sum(private / "kit"),
            )
        )
    aside.result()
    if own_files():  # Batches read the packed files.
        steps.uncache(*(x.with_suffix("") for x in private.glob("model/*/*.packed")))
    for name, job in fits.items():
        job.result()
        enter(room=rooms.Room(name, o.site))
        (make := partial(steps.first)).__name__ = f"{name}.first"
        with halting():
            step(make, private / make.__name__)
    totals = [x for name in names if (x := rooms.Room(name, o.site).total) and (private / f"done/{name}.first").exists()]
    for room in {steps.index_of(private, x.path): x for x in totals[::-1]}.values():  # Only a batch shows that a tree fits its seal.
        enter(room=room)
        (make := partial(steps.first)).__name__ = f"{room.name}.total"
        with halting():
            step(make, private / make.__name__)
    enter(room=rooms.Room(next(filter(opened.__contains__, names)), o.site))
    site["plain"] or step(
        steps.walked, private / "walked"
    )  # In the shortest room alone. The plain prover has one route.
    (private / "done/checked").exists() or set_aside(private, public / "keep")
    step(steps.checked, public / "keep")
    rooms.show_kit(private / "kit", public)
    [shutil.copyfile(x, public / x.name) for x in public.glob("record/settings.json")]
    (public / "rooms").write_text(" ".join(names))
    o.total and (public / "total").touch()
    o.seating and (public / "seats").write_text(o.seating)
    (public / "shut").write_text(" ".join(name for name in names if not (private / f"{name}.first/filler").exists()))
    return steps.pinned(public)


def kits(out):
    making.stdin.close()
    if making.wait():
        sys.exit(f"No verifier keys were made, and {private}/log may say why.")
    (private / "kits.part").rename(out)


def kit(out):
    out.mkdir()
    for path in private.glob("listed"):  # The list has the kit without a word on seats.
        rooms.join(private / "kits", out) == path.read_text() or sys.exit("run/plans.sums has another verifier key for these programs.")
        (out / "facts").unlink()
    rooms.join(private / "kits", out, o.seating)


def setup():
    global public, private, toy, function, far, paired, fixes, shape, bare, spread, site, opened, linked, later, aside, of_class
    if told := o.plan and (  # It names its rooms.
        json.loads(path.read_text()) if (path := o.plan / "rooms.json").exists() else rooms.recorded(o.plan)
    ):
        o.rooms = ",".join(told)
    rows = told or rooms.listed(o.rooms.split(","), o.table)
    if {*(opened := (o.open or o.rooms).split(","))} - {*rows}:
        sys.exit(f"--open takes names among {o.rooms}.")
    if not all(re.fullmatch(r"[A-Za-z0-9-]+", name) and not name.isdigit() for name in rows):
        sys.exit("A length key's name has letters, digits and - alone, and isn't a number.")
    guards = {key for row in rows.values() for key in row["record"].get("safeguard") or {}}
    if "classifier" in guards and any(x["function"] == "far" or x.get("spread") or chunked(x) for x in (row["record"] for row in rows.values())):
        sys.exit("Keys past 8K take no classifier.")
    o.ahead |= o.bare
    public, private = o.site / "public", o.site / "private"
    if o.plan not in (None, private / "plans") and o.plan.exists():  # Later calls read it too.
        steps.mine(o.plan, False) or listed(o.plan) or trusted()
    (why := not o.plan and rooms.unready(rows)) and sys.exit(why)
    config = json.loads((o.checkpoint / "config.json").read_text())
    if config.get("model_type") != "llama4" and not config.get("drawn") and any(x["record"]["function"] in ("ints", "far") for x in rows.values()):
        sys.exit("These keys are for Llama 4 Maverick.")
    toy = all(row.get("toy") for row in rows.values())
    if {bool(row.get("toy")) for row in rows.values()} != {"toy" in config} or toy and o.converted:
        sys.exit("A toy's keys hide nothing, so they go only with a made-up checkpoint (run/tests/rooms.py).")
    steps.invented(o, config)
    spread = any(row["record"].get("spread") for row in rows.values())
    far = (function := rows[o.rooms.split(",")[0]]["record"]["function"]) == "far"
    paired = any(row["record"].get("long") for row in rows.values())
    fixes, shape = (rows[o.rooms.split(",")[0]]["record"].get(key, {}) for key in ("fixes", "shape"))
    bare = function in ("far", *steps.FLOATS)  # The prover reads the checkpoint's own files.
    kind, wide = "long", None
    if of_class := function == "menu" and rows[o.rooms.split(",")[0]]["record"]["frame"]:
        told or sys.exit("A class takes --prover-key, by run/kit.py.")
        of_class = steps.read_model(o.plan / "record/record.json", toy)["frame"]
        kind, wide = ("twelve", None) if toy else steps.looked(of_class, o.checkpoint, config, o.converted)
        if kind == "other" and any(chunked(row["record"]) for row in rows.values()):
            sys.exit("Keys past 8K don't serve this model.")
        GIB.update(plain=steps.GIB["converted"][kind], served=steps.GIB["served"].get(kind, 10), keep=450, walked=240)
        toy or listed(o.plan) or o.ahead or vouched(o.plan)
        toy or steps.sampled(o.plan)
    elif o.samples or o.member:
        sys.exit("Only a class's length keys take --samples and --member.")
    site = {
        "function": function,
        "checkpoint": str(o.checkpoint),
        "rooms": rows,
        "toy": toy,
        "plain": toy and not o.cards,
        "prover": USUAL,
        "packed": spread,
    } | {key: x for key in ("published", "total", "seating", "bare") if (x := getattr(o, key))}
    if o.total and not far:
        sys.exit("--total is for long bf16.")
    made = (
        private / "plans"
        if (private / "done/programs").exists() or (private / "done/plans").exists()
        else o.plan or private / "programs"
    )
    linked = (made / "0/twin.jsonl").exists() if made.exists() else o.linked
    standing = (public / "ids.json").exists() and "root" not in json.loads((public / "ids.json").read_text())
    if standing and linked > o.linked:
        sys.exit(
            f"Links were begun. Call again with --prover-key and --linked, or move the files of twin and root out of {made}/0, and apart, done/apart and linked out of {private}."
        )
    if later := o.linked and (standing or not linked):
        if o.published or not (o.plan and (linked := (o.plan / "0/twin.jsonl").exists())):
            sys.exit(
                f"{made} isn't linked. Plan with --linked (run/kit.py plan, for long bf16 run/long/setup.py plan), and give that as --prover-key. A published site can't be linked later."
            )
        if (private / "keep/master/key").is_symlink() or steps.shared(private):
            sys.exit(f"{o.site} shares its first table with another site (--beside), so it can't be linked later.")
        if o.ids or not all((private / f"done/{name}.first").exists() for name in opened):
            sys.exit("Links join without --ids, and with --open naming only keys that are open.")
    o.share = steps.fixed_share(o, linked)
    if o.beside:
        enter(earlier=(earlier := begun(o.beside, new=False) / "private"))
        if any((x / "HALTED").exists() for x in (earlier, steps.origin(earlier))):
            sys.exit(f"{o.beside} has halted, or the first site that shares its PRF keys.")
        if not (o.guard or (private / "done/weights").exists()):
            sys.exit("--beside takes --safeguards. An empty folder (mkdir -m 700) gives the stand-in.")
        o.converted = next(filter(Path.exists, (earlier / "plain", earlier / "converted") * (not bare)), None)
        o.served = o.served or next((x.parent for x in earlier.glob("served/venv")), None)
    if o.beside and (o.published or json.loads((earlier / "site.json").read_text()).get("published")):
        sys.exit("A published site stands beside no other.")
    (begun(o.site) / "public").mkdir(exist_ok=True)
    steps.unlinked(o.site)
    (closed(private) / "done").mkdir(exist_ok=True)
    o.share and board.lay(private / "share", o.share.encode())
    told = json.loads(path.read_text()) if (path := private / "site.json").exists() else site
    theirs = json.loads((steps.earlier / path.name).read_text()) if o.beside else {}
    known = not (keyed := any(private.glob("keep/**/key"))) or o.mark or "mark" in told  # Older sites name none.
    o.mark = o.mark or Path(told.get("mark") or theirs.get("mark") or steps.MARK)
    for usual in (Path(x["mark"]) for x in (theirs, *[told] * keyed) if "mark" in x):
        if usual != o.mark and usual.exists():
            sys.exit(f"The marks of this site's PRF keys lie in {usual}. Leave out --mark, or move that folder.")
    if o.served and (o.served / "cache").exists() and not marked((o.served / "cache").resolve()):
        sys.exit(f"The writer couldn't write in {o.served}. If it is your own folder, own.py takes it.")
    if any(x.is_relative_to(o.mark) for x in (o.checkpoint, o.site, *filter(None, [o.served]))):
        sys.exit(f"The writer is shut out of {o.mark}, so give the marks a folder of their own.")
    toy or steps.local(private, o.mark)
    steps.logs(private, o.log, o.mark, *([steps.earlier] if o.beside else []))
    alone()
    proves = later or not all(
        (private / "done" / x).exists() for x in ("checked", *(f"{name}.first" for name in opened))
    )
    if (private / "HALTED").exists() or proves and (public / "ids.json").exists() and any(private.glob("PROVING.*")):
        sys.exit(
            f"{private} has HALTED or PROVING.*. Mend the cause, remove HALTED, and let the service prove a batch first."
        )
    if told | {"mark": 0} != site | {"mark": 0}:
        sys.exit(f"{o.site} was begun with another checkpoint, other length keys or another word on --published, --total, --seating or --bare.")
    if known and told != (now := site | {"mark": str(o.mark)}):
        board.lay(path, json.dumps(now).encode())
    if (
        (public / "ids.json").exists()
        and (shut := [name for name in opened if not (private / f"done/{name}.first").exists()])
        and not lasts(*(private / f"plans/{name}/proof.jsonl" for name in shut))
    ):
        sys.exit(
            f"{', '.join(shut)} can't be opened any more: first batches need the first copy of the weights, which is used up or nearly so."
        )
    inner = config.get("text_config", config)
    enter(
        o=o,
        public=public,
        private=private,
        toy=toy,
        plain=site["plain"],
        function=function,
        kind=kind,
        wide=wide,
        of_class=of_class,
        inner=inner,
        config=config,
    )
    toy or (public / "ids.json").exists() and not later or ahead(inner)
    built("verifier", "road")
    later and link_later()
    aside = ThreadPoolExecutor().submit(*(int,) if o.ids or o.bare else (steps.step, steps.served, private / "served"))
    for make in (plain, converted) * (not of_class):
        step(make, private / make.__name__)
    o.plan and not (private / "done/programs").exists() and step(plans, private / "plans")
    o.plan or rooms.plan(private / "plans", private / "converted", rows, rooms.specs(rows, o.table))
    o.linked and not made.exists() and rooms.link(private / "plans")
    order = sorted(rows, key=lambda name: Shape(rooms.planned(private / "plans" / name)).most)
    if any(steps.header(path)["toy"] != toy for path in private.glob("plans/*/*.jsonl")):
        sys.exit("A toy's PK doesn't go with these lengths.")
    enter(setup=private / "plans/0/setup.jsonl")
    whole, o.plan = o.plan or private / "plans", private / "plans"  # The copy has no schedules.
    o.ahead or (private / "done/kit").exists() or steps.required(whole)
    enter(whole=whole)
    o.beside and enter(theirs=steps.beside())
    o.plan /= order[-1]
    step(steps.text, o.site / "text")
    for make in *[steps.converted] * bool(of_class), model, packed:  # A class's converter reads texts.
        step(make, private / make.__name__)
    far or aside.result()
    moments = private / ("converted" if of_class else "plain") / "moments"
    steps.uncache(*[moments] * own_files(), *[o.checkpoint] * (own_files() and kind in ("long", "twelve") and not bare))
    ids = commit(order)
    steps.uncache(private / "keep/master")
    steps.offered(whole)
    if not (public / "ids.json").exists():
        for _ in range(steps.SHEETS):
            seeds.hand(o.site, steps.SHARES)
        (public / "ids.json").write_text(json.dumps(ids) + "\n")
    for path in public, *public.rglob("*"), o.site / "text", *o.site.glob("text/*"):
        path.is_symlink() or path.chmod(
            (0o755 if path.is_dir() else 0o644) & ~(7 * path.is_relative_to(o.site / "text"))
        )
        os.utime(path, follow_symlinks=False)  # Dates would tell how long each step took.
    o.published and steps.say_published()
    print(
        "Clients pin:",
        *steps.typed(json.loads((public / "ids.json").read_text())),
        folder_sum(private / "kit"),
        text_sum(o.site / "text"),
    )


def plan():
    (why := rooms.unready(rows := rooms.listed(o.rooms.split(","), o.table))) and sys.exit(why)
    closed(begun(o.plan))
    built("verifier")
    fence(o.plan)
    rooms.plan(o.plan, o.settings, rows, rooms.specs(rows, o.table))
    o.linked and rooms.link(o.plan)


if __name__ == "__main__":
    sys.excepthook = steps.ended
    parser, absolute = argparse.ArgumentParser(usage=__doc__), lambda path: Path(path).resolve()
    commands = parser.add_subparsers(required=True)
    for run, names in (
        setup,
        "checkpoint site --table --plan --guard --converted --samples --member --served --beside --log".split(),
    ), (plan, ["plan", "settings", "--table"]):
        command = commands.add_parser(run.__name__, usage=__doc__)
        command.set_defaults(run=run, judge=None)
        for name in names:
            command.add_argument(name, type=(lambda path: sheltered(path).resolve()) if name in ("site", "plan") else absolute)
        command.add_argument("--linked", action="store_true")
        command.add_argument("--mark", type=lambda path: sheltered(path).resolve())
        command.add_argument("--turn", type=shlex.split, default=[])
        command.add_argument("--rooms", default="bf16-16K,bf16-32K,bf16-64K,bf16-128K")
    commands.choices["setup"].add_argument("--open")
    commands.choices["setup"].add_argument("--seating", choices=rooms.SEATS)
    commands.choices["setup"].add_argument("--share")
    for flag in "--ahead", "--bare", "--ids", "--cards", "--published", "--same-copy", "--total", "--unkept", "--drawn":
        commands.choices["setup"].add_argument(flag, action="store_true")
    keeps.words(commands.choices["setup"])
    o, _ = parser.parse_args(), os.umask(0o77)
    [sheltered(x) for name in ("plan", "served", "converted", "guard") if (x := getattr(o, name, None))]
    wanted = {
        "checkpoint": "config.json",
        "settings": "settings.json" * ("bf16" not in o.rooms),
        "converted": "settings.json" * (not o.plan),
        "samples": "",
        "member": "",
        "served": "weights",
        "table": "",
        "guard": "",
        "plan": "",
        "beside": "public/ids.json",
    }
    for name, file in wanted.items():
        if (given := getattr(o, name, None)) and not (
            name == "plan" and o.run == plan or name == "served" and given == o.checkpoint or (given / file).exists()
        ):
            parser.exit(3, f"{given / file} is missing.\n")
    o.run()
