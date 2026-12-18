# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The whole road on one machine: converts, makes keys, commits, serves through the door, and verifies as a client.

    python3 start.py all CHECKPOINT FOLDER --spec fastest|hidden|bf16|hidden-bf16|long [--packed] [--alone] [--linked] [--exact] [--lean | --unkept] [--prover-key PK] [--texts FILE | --about FILE QUESTION] [--serve WORDS] [--longer 256K [--longer-prover-key PK] [--longer-open NAMES] [--longer-serve WORDS] [--longer-log FILE]] [options of setup.py and further.py]

--spec names a model in examples/, whose safeguards and parameters follow from the options, and PK holds prover and commit keys made ahead (run/kit.py). CHECKPOINT may be toy, in hidden-bf16 also toy:nemotron. With --cards it takes two GPUs, and else the plain prover. FILE is as for run/ask.py, and files that it names lie beside it.
--lean builds Lean's programs if one is missing (run/lean.py), and plans meanwhile, but listed circuits wait for the build's end. It then lets Lean check keys that run/lean.sums lists, and emit write their listed files (run/setup.py has the cost), so that the checks ask Lean too, and ends if that fails. Where klv has kept them here, these checks run on its files, not the listed ones. With built programs that is done in any case if neither this tree nor a folder lean beside PK has the verifier's programs. Other keys it keeps on their own digests (lean.py keep --own), ahead of the commitments and again with the index records. --unkept goes on with keys that Lean hasn't kept, which aren't shown sound. --linked is as for run/kit.py, and goes without --prover-key. --exact is as for run/service.py, and needs no vLLM. WORDS are further options of the service.
With --judges it ends behind the commitments, and a further call takes --judge FOLDER/site.
The spec long is bf16 past 8K tokens (run/ROOMS.md). bf16 shares its commitment, but with --alone, which other models than Maverick get unasked. The others have length keys up to 8K with --length-keys all, fastest longer ones with --length-keys 256K, and hidden with --length-keys 128K (--open names some). Long takes run/long/setup.py's options, but for --ids. --about asks one question about a long text, adds a wish for 80 to 300 words, and shows reply and score. --no-cache is as for run/service.py.
With --longer, fastest gets a second site for its longer length keys, FOLDER/longer, under the same commitment to the weights and behind the same door. It takes about 1,720 GiB more, which its setup looks for only when it begins. It serves only if --texts or --about has a long text, and --ahead leaves it out. --linked holds for both sites, and --log for the first, and --longer-log names the other's.
The same call goes on behind the last step that ended, and asks anew in a further folder trial.*. FOLDER/spec notes --spec, --alone, --packed and the options of further.py, with their paths; once keys lie there, a change of these is refused. It halts at the first fault, once steps beside it have ended. The exit code is check.py's, or 3 if another step breaks off.
"""

import argparse
import fcntl
import json
import os
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from contextlib import suppress
from pathlib import Path
from time import sleep
from traceback import format_exc

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from own import begun, outlast, set_aside, sheltered
from record import chunked
from run import board, further, keeps, prompts, published, rooms, seeds
from run.kit import VERSIONS, offered
from run.examples import common
from run.lean import BUILT, EARLY, LACKS, REFUSED, by_text, door, drop_early, emits, fits, unkept
from statement.derive import named_keys, rows

steps, stopped = set(), []
WISH = "Answer in 80 to 300 words."  # The rule judges replies of 64 to 1,024 tokens.
ALONE = {
    0: "By this check, every token is the committed model's own choice.",
    6: "That is the most that one inexact reply gets. A pass takes 30 or more replies to different prompts, at one temperature: give them by --texts.",
    2: "This accuses nobody, and line 1 says why there is no pass. An inexact reply on a long text is judged only if it has 64 tokens or more. Under a length key without bars only exact replies pass (--exact).",
}


def stop(number, _):
    """As Ctrl-C would, so that provers wipe. A lost terminal is no second stop."""
    if stopped and number == signal.SIGHUP:
        return
    stopped.append(steps or sys.exit("Stopped."))
    for step in [*steps]:
        with suppress(ProcessLookupError):
            os.killpg(step.pid, signal.SIGINT), os.killpg(step.pid, signal.SIGCONT)
    print("The steps end first. Their lines on KeyboardInterrupt are no fault.", flush=True)


def run(*words, turn=(), env=None, spare=None):
    """Shows what it says, and returns that, or nothing if it ends with the code spare."""
    stopped and sys.exit("Stopped. The same call goes on behind the last step that ended.")
    print("==", shlex.join(map(str, words)), flush=True)
    with subprocess.Popen(
        [*turn, sys.executable, *words],
        cwd=ROOT,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        text=True,
        env=env,
        process_group=0,
    ) as step:
        steps.add(step)
        said = [print(line, end="", flush=True) or line for line in step.stdout]
    steps.remove(step)
    if stopped:
        sys.exit("Stopped. The same call goes on behind the last step that ended.")
    if step.returncode == spare:
        return None
    if step.returncode:
        sys.exit(step.returncode if words[:3:2] == ("run/call.py", "check") else 3)
    return said


def once(place, end, *words, **more):
    if not (place / end).exists():
        toy and set_aside(place.parent, place)
        if place.exists() and not {"run/kit.py", "--rooms"} <= {*words}:  # That goes on room by room.
            sys.exit(f"{place} is left of a step that broke off. A person must move it away. It can hold PRF keys.")
        run(*words, **more)
    return place


def planning(folder=EARLY):
    """The environment of a step that plans."""
    if building and not o.plan:
        while not (building.done() or (folder / "klt").exists()):
            sleep(1)
        return building.result() and None if building.done() else os.environ | {"KL": str(folder)}


def site(place="site", planned="plan"):
    """The line with its pins."""
    checkpoint, plan, words, converting, packed = (
        Path(o.checkpoint).resolve(),
        o.plan,
        [],
        [],
        ["--packed"] * o.packed + ["--linked"] * o.linked + further.passed(o),
    )
    if o.version == "long" or toy and o.longer:
        if toy:
            made = once(
                o.folder / "toy",
                "rooms.json",
                "run/tests/rooms.py",
                o.folder / "toy",
                o.checkpoint[4:] or ("far" if rooms.offered() and not o.longer else "whole"),
            )
            checkpoint, words = made / "maverick", [
                "--guard",
                made / "guard",
                "--table",
                made / ("short.json" if o.longer else "rooms.json"),
                "--rooms",
                "s1,s2" if o.longer else "1k,2k",
            ]
            o.more = [x for before, x in zip(["", *o.more], o.more) if not o.longer or "--rooms" not in (before, x)]
        words += [
            *["--plan", plan] * bool(plan),
            *["--converted", o.converted] * bool(o.converted),
            *["--served", checkpoint] * (o.exact and "--served" not in o.more),
        ]
        words += ["--turn", o.turn, *marked, *o.more, *["--linked"] * o.linked]
        o.planned = plan or o.folder / "site/private/plans"
        return run("run/long/setup.py", "setup", checkpoint, o.folder / "site", *words, env=planning())[-1:]
    named = []
    if "--rooms" in o.more:  # These go to the plan.
        named = ["--class", "hidden-128K" if spread else "hidden-8K"] if o.version == "hidden" else []
        packed += o.more.pop(at := o.more.index("--rooms")), o.more.pop(at)
    end = "0/root-link.jsonl.bound" if o.linked else "record"
    if toy:
        made = once(o.folder / "toy", f"plan/{end}", "run/toy.py", "make", o.folder / "toy", f"--{o.version}", *packed, *{"--cards"} & {*o.more})
        checkpoint, plan, words = made / (o.checkpoint[4:] or "maverick"), made / "plan", ["--guard", made / "guard"]
    elif o.version == "hidden" and not plan:
        run("run/member.py", checkpoint, *named)  # ahead of the long steps
        if not (o.converted or o.record or "--beside" in o.more or (o.folder / "site/private/converted").exists()):
            own = [word for x, y in zip(o.more, o.more[1:]) if x in ("--samples", "--guard") for word in (x, y)]
            converting = "run/member.py", checkpoint, o.folder / "member", "--ahead", "--turn", o.turn, *own, *named
            o.converted = o.folder / "member/converted"
    elif o.version == "fastest":
        if "--beside" in o.more:
            o.converted = Path(o.more[o.more.index("--beside") + 1], "private/converted").resolve()
        if not o.converted and not (o.folder / "converted/done").exists():
            run("run/convert.py", "ten", checkpoint, o.folder / "converted", turn=turn)
        o.converted = o.converted or o.folder / "converted"
        packed += "--settings", o.converted
    elif o.version == "bf16" and not plan:
        from run.member import admitted, pairs

        packed += ["--alone"] * (own := o.alone or not pairs(checkpoint))
        o.record or admitted("exact", checkpoint, common("bf16-alone" if own else "bf16")["fixes"])  # ahead of the long steps
    elif o.version == "hidden-bf16" and not plan:
        run("run/member.py", checkpoint, "--class", o.version)
    aside = converting and pool.submit(run, *converting)  # on the GPUs, beside the plan
    if not plan:
        plan = o.folder / planned
        once(plan, end, "run/kit.py", "plan", plan, "--spec", o.version, *packed, env=planning(EARLY / "ahead"))
    o.planned, hides = plan, {"hidden": "menu", "hidden-bf16": "hybrid"}.get(o.version)
    if hides and json.loads((plan / "record/record.json").read_text())["function"] != hides:
        sys.exit(f"{plan} isn't for a class of {o.version}, and would show the model.")
    [job.result() for job in (aside, building and not published.listed(plan) and building) if job]
    if REFUSED and not (toy or "--unkept" in o.more or published.listed(plan)):
        by_text(plan) and not unkept(plan, "bare") or run("run/lean.py", "keep", plan, "--own")
    words += (
        ["--judge", o.judge] * bool(o.judge)
        + ["--converted", o.converted] * bool(o.converted)
        + ["--served", checkpoint] * (o.exact and "--served" not in o.more)
    )
    return run("run/setup.py", checkpoint, plan, o.folder / place, *words, "--turn", o.turn, *marked, *o.more)[-1:]


def longer():
    """The digests of a second site, with the longer length keys, under the same commitment to the weights."""
    first, second = o.folder / "site", o.folder / "longer"
    kept = [word for x, y in zip(o.more, o.more[1:]) if x == "--guard" for word in (x, y)]
    kept += [*{*o.more} & {"--cards", "--published", "--unkept"}, *["--open", o.longer_open] * bool(o.longer_open)]
    kept += ["--log", Path(o.longer_log).resolve()] * bool(o.longer_log)
    kept += ["--beside", first] * ("--published" not in kept)  # A published site stands beside no other.
    if toy:
        made, o.planned = o.folder / "toy", second / "private/plans"
        words = ["--guard", made / "guard", "--table", made / "rooms.json", "--turn", o.turn, *marked]
        words += "--rooms", "1k,2k" if "--cards" in kept else "1k"
        words += ["--linked"] * o.linked
        return run("run/long/setup.py", "setup", made / "maverick", second, *words, *kept, env=planning())[-1:]
    if "--published" in kept:
        kept += "--served", (first / "private/served").resolve()
    elif "--guard" not in kept:
        (empty := o.folder / "stand-in").mkdir(mode=0o700, exist_ok=True)
        kept += "--guard", empty
    o.more, o.plan, o.packed = [*kept, "--rooms", o.longer], o.longer_plan, False
    return site(second.name, "longer.plan")


def trial(sites, kept):
    work = Path(tempfile.mkdtemp(prefix="trial.", dir=o.folder))
    texts, how = o.texts or work / "texts", [*["--toy"] * toy, *["--lean", "needed"] * kept]
    how += [*{"--unkept"} & {*o.more}]
    spools = {site: work / name for (site, *_), name in zip(sites, ("spool", "spool.longer"))}
    places = [x for pair in spools.items() for x in pair]
    pins = [x for _, said, *_ in sites for x in ("--next", *said[0].split()[2:6])][1:]
    o.texts or texts.write_text(
        json.dumps({"text": f"{Path(o.about[0]).read_text().strip()}\n\n{o.about[1]} {WISH}"}) + "\n"
        if o.about
        else "Hello\n" if toy else "\n".join(prompts.ASKS) + "\n"
    )
    run("run/door.py", *places, "--add", "client", "client", work / "client.token")
    for site, spool in spools.items():
        shutil.copy(seeds.hand(site, len(texts.read_bytes().splitlines())), spool / "hands")
    with subprocess.Popen(
        [sys.executable, "run/door.py", *places, "--port", "0"], cwd=ROOT, stdout=subprocess.PIPE, text=True
    ) as door:
        try:
            address = door.stdout.readline().strip()
            words = address, work / "client.token", *pins, "--vouched", "this machine"
            run("run/call.py", work / "client", "open", *words)
            run(
                "run/call.py",
                work / "client",
                "ask",
                texts,
                "--temperature",
                "0",
                *["--exact"] * o.exact,
                *["--limit", "8"] * toy,
                *(["--files", Path(o.texts).resolve().parent] if o.texts else []),
            )  # Files that lines name lie beside --texts.
            for site, *_, more in sites:
                if any(spools[site].glob("in/[!.]*")):
                    words = "--drain", "--halt", *["--exact"] * o.exact, *shlex.split(more), *marked
                    run("run/service.py", site, spools[site], *words, turn=turn)
                else:
                    print(f"No text went to {site}, so this trial checks nothing of it.", flush=True)
            if BUILT.exists():
                told = 'If the last line says "without Lean", call run/lean.py keep PK --index-records SITE/public/keep, and then'
                print(told, "these two side by side:" if sites[1:] else "check.py:")
                for x in work.glob("client/inbox/*"):
                    print(home := x.parents[1], home / "got/clients" / x.name, flush=True)
                if sites[1:]:  # check.py on one site's home would miss what the other finds.
                    print("python3 run/door.py", *places, "--port", address.rpartition(":")[2])
                    print("python3 run/call.py", work / "client", "check", *how, flush=True)
            run("run/call.py", work / "client", "fetch")  # A fetch that is out of order ends the trial.
            words = "run/call.py", work / "client", "check", *how
            alone(*words, "--show") if o.about else run(*words)
        finally:
            door.terminate()


def alone(*words):
    """The check of one request, with what it comes to ahead of the last line."""
    done = subprocess.Popen([sys.executable, *words], cwd=ROOT, stdout=subprocess.PIPE, text=True, process_group=0)
    steps.add(done)
    told = done.communicate()[0]
    steps.remove(done)
    if done.returncode < 0 or not told:
        sys.exit(print(told + "NO VERDICT: check.py was ended") or 3)
    *said, last = told.splitlines()
    for r in map(
        json.loads, b"".join(x.read_bytes() for x in sorted(words[1].glob("**/checked/*"))[-1:]).splitlines()
    ):
        if r["state"] == "yes" and r["score"]:
            gaps, far, _ = r["score"]
            said.append(
                f"By this check, the proof holds: behind {len(r['prompt']):,} tokens the reply's {len(r['reply']):,} lie at most {gaps / 1024:.2f} nats in all from the model's choices, and at most {far} lie far (guide/scores.md)."
            )
    print(*said, *filter(None, [ALONE.get(done.returncode)]), last, sep="\n")
    sys.exit(done.returncode)


if __name__ == "__main__":
    parser, absolute = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False), lambda path: Path(path).resolve()
    parser.add_argument("checkpoint")
    for name in "folder", "--plan", "--texts", "--converted", "--mark":
        parser.add_argument(name, type=absolute if name == "--texts" else lambda path: sheltered(path).resolve())
    for name in "--guard", "--samples", "--member", "--served", "--beside", "--table", "--log":
        parser.add_argument(
            name, type=lambda path, name=name: [name, absolute(path)], action="extend", dest="more", default=[]
        )
    for flag in "--ahead", "--cards", "--published", "--same-copy", "--total", "--unkept":
        parser.add_argument(flag, action="append_const", const=flag, dest="more")
    parser.add_argument("--spec", "--version", dest="version", choices=[*VERSIONS, *["long"] * (ROOT / "run/long").is_dir()], required=True)
    for name in "--rooms", "--open", "--seating", "--share":
        parser.add_argument(name, type=lambda names, name=name: [name, names], action="extend", dest="more")
    parser.add_argument("--longer-prover-key", "--longer-plan", dest="longer_plan", type=lambda path: sheltered(path).resolve())
    parser.add_argument("--about", nargs=2)
    for flag in "--packed", "--alone", "--linked", "--exact", "--lean":
        parser.add_argument(flag, action="store_true")
    keeps.words(parser), further.words(parser)
    for name in "--turn", "--serve", "--longer", "--longer-open", "--longer-serve", "--longer-log":
        parser.add_argument(name, default="")
    parser.error = lambda why: parser.exit(3, f"{why}; -h has the options.\n")
    o = parser.parse_args()
    toy, turn, marked = o.checkpoint.split(":")[0] == "toy", shlex.split(o.turn), ["--mark", o.mark] * bool(o.mark)
    if missing := [
        path
        for path in (o.texts, *(o.about or [])[:1], *[Path(o.checkpoint, "config.json")] * (not toy))
        if path and not os.path.exists(path)
    ]:
        parser.exit(3, f"{missing[0]} is missing.\n")
    other = f"{BUILT} isn't the build of run/lean.sums. Move it away, or name it in KL."
    if o.lean and "KL" not in os.environ and (BUILT / "klv").exists() and not fits(BUILT / "klv"):
        parser.exit(3, other + "\n")
    handed = o.plan and (o.longer_plan or not o.longer)
    if REFUSED and not (toy or handed or o.lean or BUILT.exists() or "--unkept" in o.more):
        parser.exit(3, "Keys must pass Lean's check, so give --lean.\n")
    if "--published" in o.more and not (toy or handed or o.lean or BUILT.exists()):
        parser.exit(3, "The listed commitments are under keys made with Lean's programs, so give --lean.\n")
    builds = o.lean and not (BUILT.exists() and (toy or emits() or "KL" in os.environ))
    if BUILT.exists() and not (toy or handed or builds or emits()):
        parser.exit(3, LACKS + ", or --lean without KL\n")
    if not o.longer and (o.longer_plan or o.longer_open or o.longer_serve or o.longer_log):
        parser.exit(3, "The options for the longer site take --longer.\n")
    if o.linked and (o.plan or o.longer_plan):
        parser.exit(3, "A given PK is linked or not, so leave out --linked.\n")
    if o.version == "long" and further.passed(o):
        parser.exit(3, "Length keys take their safeguard from the records of --table.\n")
    if o.exact and (toy and "--cards" not in o.more or not (ROOT / "build/write").exists()):
        parser.exit(
            3, "The exact writer needs GPUs (for a toy, --cards) and its build (python3 start.py build writer).\n"
        )
    given = dict(zip(o.more, o.more[1:]))
    spreads = lambda s, par: rows([*named_keys(par).values()][0]) > 8192
    spread = "--rooms" in given and o.version in ("fastest", "hidden") and spreads(*offered(o.version, o.packed, given["--rooms"]))
    spread = spread or o.plan and any(x["record"].get("spread") or chunked(x["record"]) for x in rooms.recorded(o.plan).values())
    if o.longer and (
        o.version != "fastest"
        or spread
        or further.passed(o)
        or o.plan and board.guarded(o.plan)
        or {"--beside", "--member", "--same-copy"} & {*o.more}
        or given.get("--share") == "alone"
        or not ("--rooms" in given or o.plan and rooms.recorded(o.plan))
        or not spreads(*offered(o.version, False, o.longer))
    ):
        parser.exit(3, "--longer 256K is for fastest with --length-keys all, without --beside, --same-copy, --member, --share alone and further safeguards.\n")
    if "--beside" in given and not (toy or "--guard" in given or (o.folder / "site/private/done/weights").exists()):
        parser.exit(3, "--beside takes --safeguards. An empty folder (mkdir -m 700) gives the stand-in.\n")
    if "--beside" in given and (given["--beside"] / "private/HALTED").exists():
        parser.exit(3, f"{given['--beside']} has halted.\n")
    if spread and (o.classifier or o.judges or o.judge):
        parser.exit(3, "Keys past 8K take no classifier or judge.\n")
    if o.exact and (spread or o.longer) and not (ROOT / "writer/whole.cu").exists():
        parser.exit(3, "The exact writer doesn't serve these lengths.\n")
    if o.version == "long" and not (toy or "--table" in o.more):
        o.exact and parser.exit(3, "The exact writer doesn't serve long bf16.\n")
        rooms.offered() or parser.exit(3, "Long requests take --spec fastest --length-keys 256K.\n")
    [signal.signal(x, stop) for x in outlast()]
    try:
        fcntl.flock(os.open(begun(o.folder), os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
        toy and not any(o.folder.glob("[!.]*")) and (o.folder / ".scratch").touch()
        spec, note = shlex.join([o.version, *["--alone"] * o.alone, *["--packed"] * o.packed, *further.passed(o)]), o.folder / "spec"
        if not any((o.folder / x).exists() for x in ("plan", "toy", "site")):
            note.write_text(spec)
        elif note.exists() and note.read_text().strip() != spec:
            parser.exit(3, f"{o.folder} was begun with --spec {note.read_text().strip()}, and keeps its keys.\n")
        empty, laid = o.folder / "stand-in", lambda x: (o.folder / x / "private/done/model").exists()
        if "--guard" in given:
            empty.exists() and empty.resolve() != Path(given["--guard"]).resolve() and empty.rmdir()
        elif o.longer and not (toy or laid("longer")):  # No site records its safeguard.
            if laid("site") and not empty.exists():
                parser.exit(3, "--longer takes --safeguards, as for the first site. An empty folder (mkdir -m 700) gives the stand-in.\n")
            empty.mkdir(mode=0o700, exist_ok=True)
        pool, building = ThreadPoolExecutor(), None
        if builds:
            building = drop_early() or pool.submit(run, "run/lean.py", "build")
        sites = [(o.folder / "site", site(), o.planned, o.serve)]
        if o.longer and "--ahead" not in o.more:
            sites.append((o.folder / "longer", longer(), o.planned, o.longer_serve))
        if building and building.result() and not fits(BUILT / "klv"):
            sys.exit(other)
        for at, _, plan, _ in sites:
            if "--ahead" not in o.more and ("KL" in os.environ if toy else REFUSED and not ("--unkept" in o.more or published.listed(plan))):
                run("run/lean.py", "keep", plan, *["--own"] * (not toy), *by_text(plan), "--seals", at / "public/keep")
        offers = (("run/lean.py", "offer", plan, at / "public", "--keep") for at, _, plan, _ in sites)
        lacks = lambda: "--unkept" not in o.more and any(published.listed(plan) and not door.relay(at / "private/kit", at / "public", at / "public") for at, _, plan, _ in sites)
        kept = "--ahead" not in o.more and (o.lean or BUILT.exists() and lacks()) and None not in [run(*x, spare=2) for x in offers]
        if "--ahead" not in o.more and lacks():
            sys.exit("The verifier's programs are lacking. Lay a folder lean with them beside PK, or give --lean.")
        if o.lean and o.longer and not kept and "--ahead" not in o.more:
            print("A site has no files for Lean's verifier, so the checks of both may go without Lean.", flush=True)
        "--ahead" in o.more or rooms.of_site(o.folder / "site")[0].shape.judge or trial(sites, kept)
    except BlockingIOError:
        parser.exit(3, f"Another call is at work in {o.folder}.\n")
    except SystemExit as end:
        parser.exit(*([3, f"{end.code}\n"] if type(end.code) is str else [end.code]))
    except Exception:
        parser.exit(3, format_exc())
