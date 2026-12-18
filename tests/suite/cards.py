# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The GPU prover with --strict, on batches in a row under the service's options.

    python3 tests/suite/cards.py toy NAME[/ROOM,...]          all programs of a toy of toys.py must write the CPU's bytes
    python3 tests/suite/cards.py site SITE OUT [ROOM [REQUESTS REQUESTS]]   batches on a site of run/setup.py, of any size
    python3 tests/suite/cards.py small DIR OUT                batches behind small_prove.sh DIR, which klv.py can take

One start proves unlike batches in turn, with a sleep between. A seed must give the same bytes wherever it stands, and alone by the plain route; on toys also while buffers wait on the host,
and, without --strict, on dirty memory.
check.py must take the proofs, which are laid out as in toys.py: in cards beside cpu, or in OUT. The prover draws the seed of drawn.
SITE is one to throw away: it spends two proofs outside the service's counts, so never serve from it again. OUT is as secret as the weights.
run.sh lets the call write the site's keys and marks. Without REQUESTS it takes a full batch of this tree's texts, and one of fillers.
"""

import fcntl
import json
import os
import shutil
import signal
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import gpus
import toys
from toys import anew, link, run
from erase import erase
from own import private
from record import tagged
from run import rooms

KINDS = "receipts", "openings", "layout"
SERVED = [*rooms.USUAL.split(), "--binary-runs", "3"]
PLAIN = "--no-fuse --one-track --plain-rounds --no-wait --shift 1".split()
SMALL = "--host-heap 1 --tries 2".split()
ROW = "other trial", "given", "given trial", "sleep", "other trial", "drawn", "given trial"


def written(proof, files, trial=False):
    return proof.read_text() if trial else tagged(proof.read_bytes()), *(x.exists() and tagged(x.read_bytes()) for x in files)


def start(out, work, command, orders, *route):
    """One start of command(proof). OUT has the batches' requests and seeds, and gets their folders. Returns what each wrote."""
    lines, batches = [], [x.split() for x in orders if x != "sleep"]
    for order in orders:
        name, *trial = order.split()
        seed = out / f"{name}.seed".removeprefix("given.")
        lines.append(" ".join([seed.read_text(), *trial]) if seed.exists() else name.replace("drawn", ""))
    for i, (name, *_) in enumerate(batches):
        (work / str(i)).mkdir(parents=True)
        shutil.copy(out / f"{name}.requests".removeprefix("given."), work / f"{i}/requests")
    words = *command(work / "%/proof"), *toys.outputs(f"{work}/%/*", "requests", *KINDS), *["--strict"] * ("--soil" not in route), "--verbose", "--batches", "-"
    words = [f"{x}.slow" if "--no-fuse" in route and str(x).endswith(".fit") else x for x in words]
    (work / "log").write_text(said := run(*words, *route, input="".join(x + "\n" for x in lines)))
    counts = {"wiped in": len(batches) * ("--soil" not in route), "drawn again": len(batches), "asleep after": orders.count("sleep"), "go to the host": "--park" in route}
    assert all(said.count(x) >= n for x, n in counts.items()), f"{work}/log lacks some of {counts}"
    found = []
    for i, (name, *trial) in enumerate(batches):
        found.append((name, at := work / str(i), written(at / "proof", map(at.joinpath, KINDS), trial)))
        trial or shutil.copytree(at, out / name, ignore=lambda *_: ["requests"])
    return found


def row(out, command, words, abreast, total=False):
    """The total program proves one batch a start."""
    rest = [x for x in words if x not in ("--defer", *["--pin"] * (abreast > 1))]  # Starts that pin hold one another up.
    starts = [([x], *words) for x in ("given", "other trial", "drawn")] if total else [(ROW, *words, "--late", "--sleeps")]
    starts += (([f"{x} trial"], *rest, *PLAIN) for x in ("given", "other"))
    with ThreadPoolExecutor(abreast) as pool:
        return sum(pool.map(lambda x: start(out, out / f"work/{x[0]}", command, *x[1]), enumerate(starts)), [])


def alike(found):
    for name in sorted({x[0] for x in found}):
        runs = [x[1:] for x in found if x[0] == name]
        if len({x[1] for x in runs}) > 1:
            sys.exit("\n".join(["DIFFERENT (proof, receipts, openings, layout):", *map(str, runs)]))
        print(f"{name}: {len(runs)} alike")
    assert len({x[2][0] for x in found}) == len({x[0] for x in found}), "two batches have one proof"


def on_cards(program, proof, seed, keep, second, requests, *more):
    more += ("--second", second, "--requests", requests) * bool(second)
    run(gpus.__file__, program, proof, "--keep", keep, *more, *SMALL, "--strict", "--batches", "-", input=seed + "\n")


def toy(name):
    def batches(room, cpu):
        out = anew(cpu.with_name("cards"))
        own, total = shutil.copytree(top / "site", out / "site", True), "total" in room
        for x in cpu / "kit", cpu / "cache", *cpu.glob("*requests"), *cpu.glob("*seed"):
            link(out / x.name, x)
        link(out / "drawn.requests", cpu / "linked.requests")

        def on(copy):
            program, keep, second, index = toys.words(key, own, copy, room)
            more = "--keep", keep, "--second", second, "--index", top / "index" / index, "--weights", cpu / "weights", *SMALL
            return lambda proof: (gpus.__file__, program, proof, *more)

        words = [x for x in SERVED if not total or x not in ("--pin", "--defer")] + ["--patience", "30"] * total
        unskipped, ahead = [x for x in words if x not in ("--padding", "skip", "--pin")], ["other trial"] * (not total)
        parked = pool.submit(start, out, out / "work/park", on("keep"), [*ahead, "given trial"], *unskipped, "--park", "0.0001")
        soiled = pool.submit(start, out, out / "work/soil", on("keep"), [*ahead, "given trial"], *unskipped, "--soil", "--wipe", "0")
        rested = pool.submit(start, out, out / "work/rest", on("later"), [*ahead, "linked"], *unskipped, "--rest", "0.0001")
        found = row(out, on("keep"), words, 3, total) + parked.result() + soiled.result() + rested.result()[-1:]
        for x in toys.BATCHES:
            files = (cpu / f"{x}.{kind}".removeprefix("given.") for kind in KINDS[:2])
            found.append((x, cpu / x, written(cpu / x / "proof", [*files, cpu / x / "layout"])))
        alike(found)
        for x, copy in dict(given="keep", drawn="keep", linked="later").items():
            toys.hand(out, x, own, copy, "total" if total else "proof")
        key.asks and toys.judge(out, "drawn", *key.asks)
        shutil.rmtree(own)
        print(out)

    name, _, some = name.partition("/")
    key = toys.Key(name)
    made = {room: toys.cpu(key, room) for room in (some.split(",") if some else key.rooms[:1])}
    gpus.present()
    fcntl.flock(os.open(once := key.top / "once", os.O_RDONLY), fcntl.LOCK_EX)
    top = anew(key.top / "once.cards")
    toys.indexed(key, gpus.__file__, top / "index")
    toys.commit(key, shutil.copytree(once / "drawn", top / "site", True), once / "weights", top / "index", on_cards)
    files = lambda at: {x.relative_to(at): x.read_bytes() for x in at.rglob("*") if x.is_file() and ".tree" not in x.suffixes}
    for cpu in key.shared / "index", once / "site":
        if odd := sorted({str(x) for x, _ in files(cpu).items() ^ files(top / cpu.name).items()}):
            sys.exit(f"DIFFERENT in {cpu} and {top}: {odd}")
        print(f"{cpu.name}: {len(files(cpu))} files alike")
    with ThreadPoolExecutor(16) as pool:
        [*pool.map(batches, made, made.values())]
    shutil.rmtree(top)


def site(site, out, name="", *asked):
    from run.setup import head, links_of, proving
    from run.shift import known

    site, out = Path(site).resolve(), Path(out).resolve()
    room, keep, told = rooms.Room(name, site), site / "private/keep", json.loads((site / "private/site.json").read_text())
    fcntl.flock(os.open(keep, os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
    odd = [x for at in ("HALTED", "PROVING.*", "logs", "beside", "judge", "keep.*/served") for x in room.private.glob(at)]
    odd += (x for x in (keep / "master", keep / "master/plans") if x.is_symlink() or x.is_file() and x.read_text().count("\n") > 1)
    odd and sys.exit(f"This takes a site that stands alone, is well, has no log and serves its first copy: {odd[0]}")
    private(out)
    link(out / "kit", site / "private/kit")
    fillers, room.first = room.first / "requests", out
    asked = [Path(x).read_bytes() for x in asked] or [known(room), fillers.read_bytes()]
    for ahead, x in zip(("", "other.", "drawn."), [*asked, asked[1]], strict=True):
        (out / f"{ahead}requests").write_bytes(x)
        (out / f"{ahead}ids").write_text(json.dumps(json.loads((site / "public/ids.json").read_text()) | {"vk": rooms.kit_sum(out / "kit")}))
        ahead == "drawn." or (out / f"{ahead}seed").write_text(os.urandom(32).hex())
    command = lambda proof: (gpus.__file__, *proving(room.private, room.path, proof, keep, told["mark"])[1:])
    gpus.present()
    run(sys.executable, "run/cache.py", room.private / "weights")
    alike(row(out, command, room.words, 1))
    erase(out / "work")
    subprocess.run([sys.executable, "run/lean.py", "accept", room.private / "kit", site / "public"])  # The verdicts say who was asked.
    for x in "given", "drawn":
        shutil.copytree(site / "public/keep", out / x / "keep")
        [shutil.copy(y, out / x / "keep") for y in links_of(keep)]
        name and (out / x / "room").write_text(name)
        toys.tell(out, x, room.verifier("proof")[1], {y: out / x / "keep" / head(keep, y, keep).name for y in toys.STACKS})
        toys.judge(out, x, *["--toy"] * told["toy"])


def small(top, out):
    top, out = Path(top).resolve(), Path(out).resolve()
    out.mkdir(), link(out / "kit", top / "kit"), shutil.copy(top / "plan/proof.jsonl.thin.late", top / "kit/proof.thin.late")
    asked = [*map(json.loads, open(top / "batches/0"))]
    for i, ahead in enumerate(("", "other.", "drawn.")):
        (out / f"{ahead}requests").write_text("".join(json.dumps(r | {"reply": r["reply"][:: 1 - 2 * i]}) + "\n" for r in asked))
        i == 2 or (out / f"{ahead}seed").write_text(os.urandom(32).hex())
    more = "--keep", top / "keep", "--second", top / "keep/guard", "--index", top / "proof", "--weights", top / "weights", *SMALL
    alike(row(out, lambda proof: (gpus.__file__, top / "plan/proof.jsonl", proof, *more), SERVED, 3))
    for x in "given", "drawn":
        keep = shutil.copytree(top / "small/keep", out / x / "keep")
        toys.tell(out, x, out / "kit/proof.thin", {y: keep / f"{y}.link" for y in toys.STACKS})


if __name__ == "__main__":
    if len(sys.argv) < 3 or sys.argv[1] not in ("toy", "site", "small"):
        sys.exit(__doc__)
    "AHEAD" in os.environ or gpus.present()
    signal.signal(signal.SIGIO, signal.SIG_IGN)
    globals()[sys.argv[1]](*sys.argv[2:])
