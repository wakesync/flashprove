# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Proves batches of requests, and lets a proof out only once it is checked.

    python3 serve.py PROGRAM OUT REQUESTS... --keep DIR [--index DIR] [--renew SETUP... LINK...] [--known FILE] [--hold 2] [--twice N] [--hours 1] [--committed DIR] [--toy] [the prover's other options]

batches.py makes the files of requests. With - in their place, their paths come on the standard input, as they are ready.
With NAME that of one, OUT/NAME gets the proof, its layout, the program's name and its length key's, which anyone may see.
OUT.private/NAME gets receipts/I, for the client of request I alone, with its bits and their opening (functions/ends/revealed.py).
--committed DIR, closed to others, gets DIR/NAME with all numbers' commitments and bits, for check.py --committed. It tells of all texts in the batch, and is yours to erase.
erase.py erases that folder after --hours. The files of requests are the operator's to erase. What this program prints is for the operator alone.

A proof that fails is not zero knowledge. So the verifier checks each proof whole, for every number, on the prover's spare CPUs,
by PROGRAM.thin if that exists. That is the unproved tool alone; a site's service asks the clients' verifier too (run/README.md). Only a plain YES counts, but with --toy. With --verifiers N, so many proofs are checked at a time.
A proof also waits for the next --hold proofs or a trial, one in --twice is proved twice, and faults are met as spec/MACHINE.md, section 9, says.
--known names a batch of harmless texts for the trials. Without it the latest batch serves.
The requests of a batch that is given up go to OUT.private/NAME/held, a file for batches.py.
No total program stands behind a long one in bf16. With --known a batch whose proof is dropped (code 5) is given up, and other refusals of a row halt.
--halt halts at any fault, and keeps its files in OUT.private till the next start, to look for the cause. They can show weights and texts.
The safeguard's folder is DIR/guard. With --renew, a setup and a link program for each of the two commitments (plan/link.py), a copy whose randomness is used up gives way to one in DIR.1, DIR.2, ...
OUT/NAME/keep then gets its names and links.
There is no log as in run/setup.py, so an image of DIR and its marks can be put back unseen.
"""

import argparse
import json
import os
import re
import shlex
import shutil
import signal
import sys
import tempfile
import time
from functools import cache
from pathlib import Path
from queue import Queue
from threading import Thread

import erase
from faults import GUARD, ROOT, STATE, Halt, Shift, asked, homes
from functions.ends.revealed import every, told
from functions.ends.shape import Shape
from own import outlast, begun, sheltered, private as closed
from run.keeps import Drops


@cache
def stacks(program):
    return {*re.findall(r'"stack":"(?:master/)?(\w+)"', Path(program).read_text())} - {"index"}


def index_of(program):
    """A link's lies beside the batch's, as kit.py index lays them."""
    if not (args.index and "index" in (header := json.loads(next(open(program))))):
        return None
    return args.index.with_name("guard.index" if stacks(program) == {"safeguard"} else "ranges.index") if header.get("link") else args.index


class Server(Drops, Shift):
    files, spare, released = ("requests", "receipts", "openings", "layout"), [], 0

    def command(self, name, proof, keep):
        program, guard = {"proof": args.program, **setups}.get(name, name), homes(keep)[-1]
        return [
            *self.prover,
            program,
            proof,
            "--keep",
            guard if stacks(program) == {"safeguard"} else keep,
            *["--second", guard] * (guard != keep and stacks(program) > {"safeguard"}),
            *["--index", index_of(program)] * bool(index_of(program)),
            *["--mark", args.mark] * (args.mark != STATE),
            *["--strict"] * (not args.toy),
            *options * (name != "proof"),
        ]

    def halted(self):
        shutil.copyfile(private / "HALTED", args.keep / "HALTED")

    def requests(self, path):
        return path.read_bytes()

    def heard(self, line):
        print(line, end="", flush=True)
        if line.startswith("spare CPUs: "):
            self.spare = sorted(line.split()[-1].split(","), key=int)
        super().heard(line)

    def verdict(self, program, proof, keep, *more):
        thin, i, n = Path(f"{program}.thin"), seats.get(), args.verifiers or 1
        cpus = self.spare[len(self.spare) * i // n : len(self.spare) * (i + 1) // n] or self.spare
        command = [
            *["taskset", "-c", ",".join(cpus)] * bool(cpus),
            "nice",
            "-n19",
            *shlex.split(args.verifier),
            thin if thin.exists() else program,
            proof,
            "--keep",
            keep,
            *more,
            *["--toy"] * args.toy,
        ]
        try:
            done = asked(command)
        finally:
            seats.put(i)
        said = done.stdout.strip().split("\n")[-1]
        return said.startswith("YES" + ":" * (not args.toy)) and not done.returncode, said, done.stdout

    def linked(self, program, proof, keep):
        return self.verdict(program, proof, keep, *["--seal", f"{index_of(program)}/index.seal"] * bool(index_of(program)))[0]

    def judge(self, folder, path, keep):
        good, said, all = self.verdict(
            args.program,
            folder / "proof",
            keep,
            *["--seal", f"{args.index}/index.seal"] * bool(args.index),
            *(
                word
                for x in homes(keep)[1:]
                for word in ("--head", f"safeguard={x}/safeguard.index", "--names", f"safeguard={x}/public/safeguard.names")
            ),
            *(word for kind in self.files[1:] if (folder / kind).exists() for word in (f"--{kind}", folder / kind)),
        )
        if good and (folder / "openings").exists() and (own := folder / "receipts").exists():
            lines = told([*map(json.loads, open(own))], (folder / "openings").read_text(), all)
            own.write_text("".join(json.dumps(r) + "\n" for r in lines))
            args.committed and (folder / "committed").write_text(every((folder / "openings").read_text(), all))
        return good, said

    def release(self, folder, path, keep, said):
        ((own := private / path.name) / "receipts").mkdir(parents=True, exist_ok=True)
        erase.later(private, args.hours, own)
        for r in map(json.loads, open(folder / "receipts") if (folder / "receipts").exists() else ()):
            (own / "receipts" / str(r["number"])).write_text(json.dumps(r) + "\n")
        if (folder / "committed").exists():
            [os.utime(x, (0, 0)) for x in (shutil.copyfile(folder / "committed", args.committed / path.name), args.committed)]
        (public := folder / "public").mkdir()
        (public / "program").write_text(args.program.name + "\n")
        json.loads(next(open(args.program))).get("config", {}).get("total") and (public / "total").touch()
        record = (at := args.program.resolve().parent).with_name("record") / "record.json"
        own = [x[0] for x in json.loads(record.read_text()).get("rooms", ()) if type(x) is list] if record.exists() else ()
        if record.exists() and at.name in own:
            (public / "room").write_text(at.name)
        for file in filter(Path.exists, (folder / "proof", folder / "layout")):
            file.rename(public / file.name)
        if keep != args.keep:
            shutil.copytree(keep / "public", public / "keep", copy_function=shutil.copyfile)
        for file in public, *public.rglob("*"):
            file.chmod(0o755 if file.is_dir() else 0o644)
        public.rename(args.out / path.name)
        self.released += 1
        print(f"{args.out / path.name} is released: {said}", flush=True)


def hold_back(path, reason):
    if held := [*map(json.loads, open(path))]:
        shape = Shape(args.program)  # The second half repeats the first behind a classifier's prompt.
        held = [r for i, r in enumerate(held) if shape.real(r) and (not shape.ahead or 2 * r.get("number", i) < shape.slots)]
    (private / path.name).mkdir(exist_ok=True)
    erase.later(private, args.hours, private / path.name)
    with open(private / path.name / "held", "a") as file:
        file.writelines(
            json.dumps({key: r[key] for key in r if key not in ("number", "shared", "extra")}) + "\n" for r in held
        )
    print(f"{len(held)} requests of {path.name} are HELD BACK: {reason}", flush=True)


def listen():
    for path in map(Path, map(str.strip, sys.stdin) if args.requests == ["-"] else args.requests):
        if path.name in names or (args.out / path.name).exists():
            print(f"{ascii(str(path))} is REFUSED: each batch needs a new name", flush=True)
        else:
            server.add(path)
        names.append(path.name)


def more():
    if time.time() > looked[-1] + 60:
        looked[0] = erase.due(private) or time.time()
    for lost in server.settle():
        hold_back(*lost)
    while server.refused:
        hold_back(server.refused.pop()[0], "the program refuses a row")
    return listener.is_alive()


parser, absolute = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False), lambda path: sheltered(path).resolve()
parser.add_argument("program", type=Path)
parser.add_argument("out", type=absolute)
parser.add_argument("requests", nargs="+")
parser.add_argument("--keep", type=absolute, required=True)
parser.add_argument("--index", type=absolute)
parser.add_argument("--mark", type=absolute, default=STATE)
parser.add_argument("--renew", type=Path, nargs="+")
parser.add_argument("--known", type=Path)
parser.add_argument("--committed", type=absolute)
for name, usual in ("--hold", 2), ("--twice", 0), ("--verifiers", 0), ("--hours", 1.0):
    parser.add_argument(name, type=type(usual), default=usual)
for flag in "--toy", "--plain", "--halt":
    parser.add_argument(flag, action="store_true")
parser.add_argument("--prover", type=shlex.split, default=shlex.quote(str(ROOT / "build/prove")))
parser.add_argument("--verifier", default=shlex.quote(str(ROOT / "verifier/target/release/verifier")))
args, options = parser.parse_known_args()
if "listed" in json.loads(next(open(args.program))) and Shape(args.program).narrow():
    sys.exit("serve.py takes keys that list all scores. These take run/prove.py.")
if not args.toy and any(
    json.loads(next(open(path))).get(mark)
    for path in (args.program, *(args.renew or ()))
    for mark in ("toy", "uncertified")
):
    sys.exit("A toy, or a program that failed its audit, may hide nothing. It takes --toy.")
if args.committed and (
    any(map(args.committed.is_relative_to, (args.out, f"{args.out}.private")))
    or re.match(re.escape(str(args.keep)) + r"(\.\d+)?(/|$)", str(args.committed))
):
    sys.exit("--committed takes a folder apart from OUT, OUT.private, DIR and its copies DIR.1, DIR.2.")
if args.committed and (", judge " in json.loads(next(open(args.program))).get("guards", "") or any("= Judge(" in x.read_text() for x in args.program.resolve().parent.glob("*.spec"))):
    sys.exit("Keys with a judge take no --committed.")
if args.plain and not args.toy:
    sys.exit("--plain, for the CPU prover, takes --toy.")
if (args.keep / "HALTED").exists():
    sys.exit(f"{args.keep / 'HALTED'} says why this halted. Mend that, and then remove it.")
private = begun(Path(f"{args.out}.private"))
sheltered(args.keep), sheltered(args.program), args.committed and closed(args.committed)
sheltered(args.out).mkdir(parents=True, exist_ok=True)
os.umask(0o77), sheltered(shutil.which(args.prover[0]) or ROOT)

print("The clients' verifier ISN'T ASKED here, only the unproved tool.", flush=True)
names, seats, looked = [], Queue(), [0]
[*map(seats.put, range(args.verifiers) or [0] * 3)]
Server.prover, Server.plain, Server.known = args.prover, args.plain, args.known and args.known.read_bytes()
Server.refused = [] if Server.known else None  # A refused batch can't serve for trials.
links = [path for path in args.renew or () if '{"op":"once"' in path.read_text()]
Server.links = {min(stacks(link)): link for link in links}
setups = {f"{GUARD}." * (stacks(x) == {"safeguard"}) + "setup": x for x in args.renew or () if x not in links}
[signal.signal(x, signal.default_int_handler) for x in outlast()[1:]]
try:
    server = Server(
        private,
        Path(tempfile.mkdtemp(dir=private)),
        args.keep,
        args.program,
        options,
        args.mark,
        args.hold,
        args.twice,
        abreast=seats.qsize(),
        strict=args.halt,
    )
    (listener := Thread(target=listen, daemon=True)).start()
    try:
        server.prove(more=more)
    finally:
        server.stop()
        server.marked or erase.later(private, args.hours, server.work)
        more()
except Halt as why:
    sys.exit(str(why))
sys.exit(server.released < len(names))
