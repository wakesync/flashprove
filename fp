#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""The seven steps (ARCHITECTURE.md). Each command builds what it needs, and -h behind it has the options.

  inputs    ./fp check [MODEL] [CONSTRAINTS] [PAR] [--key VK] [--unkept]
                                                 says if this tree takes the texts, and if VK names them
            ./fp digest FILE ...                 prints for each block the hash of its canonical form
            ./fp full MODEL [DIR]                prints the model with its constants put in; DIR gets long arrays as files
            ./fp fits MEMBER CLASS               says if CLASS covers the one model in MEMBER
            ./fp eval MODEL CONSTRAINTS [PAR] SITE/private/weights REQUESTS [--words PATH]
                                                 computes scores and bits by the reference, without proofs or GPUs
            ./fp spec VK                         prints the texts of a verifier key
            ./fp lower FILE ... OUT [--numerics NAME] [--context N] [--like CLASS] [--settings DIR] [--variant 1|2]
                                                 writes spec and files for a source in real numbers (spec/LANGUAGES.md, 3)
                                                 These look for named files beside the texts, and in --files DIR.
  indexer   ./fp index MODEL CONSTRAINTS PAR KEYS
                                                 plans all programs, has Lean check them, and writes three keys
            ./fp key VK                          prints the verifier key's short form: the hashes of its files
  provider  ./fp commit KEYS WEIGHTS SITE [--member MEMBER] [--safeguards DIR] [--beside SITE [--same-copy]]
                                                 binds the provider to model and safeguards, with the commit proofs
            ./fp commit [MEMBER] CLASS WEIGHTS [SITE]
                                                 the same, under the keys that index has made here for CLASS
            ./fp draw MODEL CONSTRAINTS PAR WEIGHTS
                                                 writes a made-up member, which commit takes with --drawn
            ./fp run [MEMBER] MODEL WEIGHTS TEXT shows the proved function's reply and the safeguards' bits, and proves nothing
            ./fp run SITE TEXT                   the same on a site
            ./fp run SITE ASKED REPLIES          the same for a verifier's requests
            ./fp hands SITE COUNT                writes a sheet for one verifier, who then can ask for sampled replies
            ./fp prove SITE REPLIES OUT          one proof for these
  verifier  ./fp verify-commitment VK COMMITMENTS PUBLIC
            ./fp request ask|take ...            writes ASKED from texts, and REQUESTS from ASKED and REPLIES
            ./fp verify VK COMMITMENTS FOLDER --requests REQUESTS --text TEXT

VK is KEYS/verifier. COMMITMENTS is a file such as {"model": ..., "safeguards": ..., "vk": the digest of VK, "text": that of tokenizer and chat form}. "judges": {NAME: ..., NAME.prompt: ...} has both of a judge (commit KEYS/judge first, then KEYS with --judge). Take both from someone whom you trust, and not from the provider, and so too the texts if you make VK yourself. A provider makes its own KEYS, since a handed prover key could bare its weights. commit prints its line last. PUBLIC is SITE/public. verify-commitment takes the verifier's listed programs from there, on trust, which verify needs, and so the files for klv, if it is built, but with --lean off. REQUESTS must be your own, since its tokens, seeds and limits are taken as given. TEXT is the folder with the digest "text". Behind run, verify with --exact. If VK is long bf16, leave it out, since vLLM writes there, on a site alone. A batch there has under 30 replies, which end CONSISTENT at best unless all are exact; serve has groups that pass.
In fastest the model names a file of fitted numbers: ./fp convert WEIGHTS DIR comes first and writes DIR/spec/model with it, and DIR goes to index as --settings and to commit as --converted (else commit converts again). With a class's MODEL behind DIR it converts for that class.
Where a model stands for KEYS, CONSTRAINTS and PAR may follow it, or --keys names them. SITE is then KEYS.site, or KEYS.MEMBER. run needs neither: it plans and converts once, in --work DIR or the cache, which is as secret as the weights.
--beside keeps an earlier site's commitment to the model under further keys, where run/README.md allows it. With --same-copy a new safeguard takes no new copy of the weights.
With batches of many clients (run/README.md): ./fp serve SITE SPOOL writes replies and proves them, ./fp door SITE SPOOL hands them out, ./fp call HOME ... asks and fetches, and both checks take a HOME in place of VK and COMMITMENTS.
A HOME of several sites behind one door (call's --next, run/ROOMS.md) takes no FOLDER: ./fp verify HOME fetches and checks each site.
./fp lean ... builds and runs Lean's verifier, ./fp toy DIR makes weights for examples/toy.model with toy-served.constraints and .par (tests/steps.sh has all steps on them), and all other commands go to start.py (example, browser, demo, all, member, test, build).
The verifiers' exit codes are check.py's. Else 0 is a yes, 1 a no or a failure, and 3 a wrong call or a missing part; prove gives 2 if a reply gets no receipt.
"""

import os
import sys

if os.environ.pop("PYTHONPATH", None) is not None:  # No module comes from the caller's folders.
    os.execv(sys.executable, sys.orig_argv)
os.umask(os.umask(0o77) | 0o22)  # What is built here is closed to the group.
import json
import re
import runpy
import shlex
import subprocess
from pathlib import Path

import start
from own import STATE, begun, private, sheltered, usage

ROOT = start.ROOT
PROGRAMS = dict(
    index="run/index.py",
    key="run/key.py",
    commit="run/setup.py",
    run="run/reply.py",
    prove="run/prove.py",
    request="run/request.py",
    hands="run/seeds.py",
    serve="run/service.py",
    door="run/door.py",
    call="run/call.py",
    lean="run/lean.py",
    convert="run/convert.py",
    toy="run/toy.py",
    draw="run/drawn.py",
)


def become(program, *words):
    os.execv(sys.executable, [sys.executable, ROOT / program, *words])


def run(*words, cwd=ROOT):
    if code := subprocess.run(words, cwd=cwd).returncode:
        sys.exit(code)


def taken(words, name):
    """Removes an option with its value."""
    return name in words[:-1] and words.pop(at := words.index(name)) and words.pop(at)


def ready(plain, *more):
    start.need(start.ROUTES["demo" if plain else "demo --gpus 1"].removesuffix(" memory") + " tokenizers jinja2")
    start.build("client", "verifier", *["cpu"] if plain else ["gpu", *more])


def texts(words):
    """Removes the leading files. Returns a member, if two are models, the other files, and their texts by their names in a key."""
    start.need("machine numpy")
    from statement import spec, specified

    paths = []
    while words and Path(words[0]).is_file():
        paths.append(Path(words.pop(0)).resolve())
    try:
        *member, _ = [i for i, x in enumerate(paths) if specified.blocks(x, True)[0][1].name == "model"] or usage(__doc__)
        len(member) < 2 and words or usage(__doc__)
        member = [*map(paths.pop, member)]
        named = specified.texts(*specified.given(*paths, whole=False))
        return [x for x in member if spec.canonical(specified.load(x, member=True)) != named["model"]], paths, named
    except specified.FAULTS as why:
        sys.exit(f"NO: {specified.spec.said(why)}")


def indexed(named, words):
    """The keys that were made here for these texts."""
    known = [given] if (given := taken(words, "--keys")) else path.read_text().split("\n") if (path := STATE / "keys").exists() else []
    known = [x for x in map(Path, dict.fromkeys(known)) if all((x / name).is_file() for name in (".own", *named, "prover/record/record.json"))]
    found = [x.resolve() for x in known if all((x / name).read_text() == own for name, own in named.items())]
    given and not found and usage(f"{given} has no keys for these texts.")
    return found


def commit_by(words):
    member, _, named = texts(words)
    if len(found := indexed(named, words)) != 1:
        usage("\n".join(["Name one by --keys:", *map(str, found)]) if found else "No keys were made here for these texts: ./fp index")
    (keys,), weights = found, words.pop(0)
    site = words.pop(0) if words and words[0][:2] != "--" else f"{keys}.{member[0].stem if member else 'site'}"
    print("KEYS:", keys, "SITE:", site, flush=True)
    commit(keys, weights, site, *words, *(x for own in member for x in ("--member", str(own))))


def exact(told):
    """Whether the exact writer serves this function, if it is long bf16."""
    start.need("machine numpy")
    from run.step import SERVED

    return told["function"] != "far" or "far" in SERVED


def laid(words):
    """A site without commitments, for the function alone. Leaves the words for run/reply.py."""
    from check import CACHE
    from record import folder_sum, tagged
    from run import examples
    from statement import derive, limits, specified

    member, paths, named = texts(words)
    weights, found = Path(words.pop(0)).resolve(), indexed(named, words)[-1:]
    (weights / "config.json").exists() or usage(f"{weights} must have a config.json.")
    more = {name: taken(words, name) for name in ("--guard", "--converted", "--samples", "--settings", "--host", "--work")}
    more |= {name: os.path.abspath(x) for name, x in more.items() if x and name != "--host"}
    work, settings, host = (more.pop(name) for name in ("--work", "--settings", "--host"))
    toy, cards = "toy" in json.loads((weights / "config.json").read_text()), ["--cards"] * ("--cards" in words)
    [*map(words.remove, cards)]
    if not found:
        try:
            if "par" not in named:
                own = {x: named[x] for x in named.keys() & {"model", "prove"}}.items()
                known = [x for x in examples.plans() if own <= specified.texts(examples.listed(x)[0]).items()]
                paths += examples.files_of(min(known or usage("Give constraints and parameters behind this model."), key=len))[1 + (len(named) > 1) :]
            s, _ = specified.given(*paths)
        except specified.FAULTS as why:
            sys.exit(f"NO: {specified.spec.said(why)}")
    if not exact(json.loads((found[0] / "prover/record/record.json").read_text()) if found else {"function": limits.road(s)}):
        usage("In long bf16 vLLM writes, which takes a site: ./fp index, ./fp commit, and then ./fp run SITE TEXT.")
    guard = more["--guard"] and folder_sum(Path(more["--guard"]))
    name = tagged(repr([weights, found, more, guard, host, cards, *(x.read_bytes() for x in (*member, *paths))]).encode())
    work = begun(sheltered(work).resolve() if work else private(private(CACHE) / "run") / name[:16])
    (told := work / "name").exists() or told.write_text(name)
    told.read_text() == name or usage(f"{work} was begun for other texts, weights or options.")
    if not (work / "site/private/done/programs").exists():
        print(f"The first call plans and converts in {work}, which is as secret as the weights.", file=sys.stderr, flush=True)
        turn, said = taken([*words], "--turn"), os.dup(1)
        os.dup2(2, 1)
        if not (found or toy or more["--converted"]) and derive.folds(s) and not (weights / "converted").exists():
            ready(False)
            more["--converted"] = work / "converted"
            (work / "converted/done").exists() or run(*shlex.split(turn or ""), sys.executable, PROGRAMS["convert"], "ten", weights, work / "converted")
        if not found:
            start.build("client", "verifier")
            given = {"--settings": settings or more["--converted"], "--host": host}
            call = *paths, work / "keys", "--unkept", "--prover", *["--toy"] * toy, *flat(given)
            run("env", f"KL={work}/none", sys.executable, PROGRAMS["index"], *call)
        more |= {"--member": member and member[0], "--turn": turn, "--mark": work / "mark"}
        commit((found or [work / "keys"])[0], weights, work / "site", "--bare", "--unkept", *cards, *map(str, flat(more)))
        sys.stdout.flush(), os.dup2(said, 1)
    words.insert(0, work / "site")


def flat(options):
    return [y for name, x in options.items() if x for y in (name, x)]


def commit(keys, weights, site, *words):
    keys, weights, site = (Path(x).resolve() for x in (sheltered(keys), weights, sheltered(site)))
    if joined := [x for x in words if re.match("--[^=]+=", x)]:
        usage(f"Write {joined[0]} as two words.")
    words, plan = [*words], keys / "prover"
    if not ((plan / "record").exists() and (weights / "config.json").exists()):
        usage(f"{keys} must come from ./fp index, and {weights} must have a config.json.")
    if (keys / "refused").exists() and "--unkept" not in words:
        usage(f"Lean has said no to {keys}. --unkept goes on without shown soundness.")
    record, toy = (json.loads(x.read_text()) for x in (plan / "record/record.json", weights / "config.json"))
    brought = "--drawn" in words and (weights / "converted").exists()
    ready((toy := "toy" in toy) and "--cards" not in words or {"--ahead", "--bare"} & {*words} and {"--drawn", "--converted"} & {*words} and "rooms" not in record)
    from run.ask import text_sum
    from run.rooms import kit_sum
    from statement.keys import holds, names
    from statement.limits import notes
    from statement.members import admitted
    from statement.specified import named_files

    [*map(print, notes(*holds(plan, *(texts := [*map(keys.joinpath, names(keys))]))))], sys.stdout.flush()
    if member := taken(words, "--member"):
        "rooms" in record and record["function"] != "menu" and usage("Only a class in int takes --member with length keys.")
        text = admitted(Path(member), plan / "record/model")
        (program := private(begun(site) / "private") / "member").exists() or program.write_text(text)
        program.read_text() == text or usage(f"{site} was begun with another member.")
        [(private(program.with_name("files")) / name).write_bytes(x) for name, x in named_files([member]).items()]
        words += "--member", program
    if record["function"] == "ints" and not (toy or brought or "rooms" in record or {"--converted", "--beside"} & {*words}):
        words += "--converted", (converted := Path(f"{site}.converted"))
        print(f"The converted weights lie in {converted}, which is as secret as they are.", flush=True)
        turn = shlex.split(taken([*words], "--turn") or "")
        (converted / "done").exists() or run(*turn, sys.executable, "run/convert.py", "ten", weights, converted)
    long = [ROOT / "run/long/setup.py", "setup", weights, site, "--plan", plan] * (plan / "rooms.json").exists()
    if code := subprocess.run([sys.executable, *(long or [ROOT / "run/setup.py", weights, plan, site]), *words]).returncode:
        sys.exit(code)
    if (site / "public/ids.json").exists():
        holds(site / "private/kit", *texts)
        if (keys / "verifier").exists() and kit_sum(keys / "verifier") != kit_sum(site / "private/kit"):
            print(f"The site's verifier key isn't {keys}/verifier, so clients need the site's.")
        pins = {"vk": kit_sum(site / "private/kit"), "text": text_sum(site / "text")}
        print(f"{site}/public has the commit proofs (keep) and the verifier key (kit.txz, or a folder kit of packed files). COMMITMENTS:")
        print(json.dumps({dict(weights="model", safeguard="safeguards").get(key, key): x for key, x in json.loads((site / "public/ids.json").read_text()).items()} | pins))


if __name__ == "__main__":
    command, *words = sys.argv[1:] or ["-h"]
    sys.excepthook = lambda *why: os._exit(sys.__excepthook__(*why) or 3)  # Python's own code 1 would read as a no.
    sheltered(ROOT, stop=start.WARN)
    helps = {"-h", "--help"} & {*words}
    if command in ("check", "digest", "fits", "spec", "lower", "full"):
        start.need("machine numpy")
        sys.argv[1:] = ["-h"] if helps else sys.argv[1:]
        sys.exit(runpy.run_module("statement.specified", run_name="__main__") and 0)
    if command == "eval":
        start.need("machine numpy")
        sys.argv[1:] = words
        sys.exit(runpy.run_module("reference", run_name="__main__") and 0)
    if command in ("verify", "verify-commitment") and words and Path(words[0], "sites").is_file():
        start.build("client", *["verifier"] * bool({"--toy", "--unkept"} & {*words}))  # a HOME of several sites behind one door
        become("run/call.py", words[0], "check", *words[1:], *["--once"] * (command != "verify"))
    if command == "verify":
        become("start.py", "check", *words)
    if command == "verify-commitment":
        done = subprocess.run([sys.executable, ROOT / "start.py", "check", *words, "--once"], stdout=subprocess.PIPE, text=True)
        said, _, last = done.stdout.rstrip("\n").rpartition("\n")
        print(said, flush=True)
        if not done.returncode and "off" not in words and words[2:] and Path(words[2], "lean").is_dir():
            subprocess.run([sys.executable, ROOT / PROGRAMS["lean"], "accept", words[0], words[2]])
        sys.exit(print(last) or done.returncode)
    if command not in PROGRAMS:
        own = command in "example browser demo all member test build machine".split()
        become("start.py", command, *words) if own else usage(__doc__)
    if helps or not words:
        print(*(x[12:] for x in __doc__.splitlines() if x[12:].startswith(f"./fp {command} ")), "", sep="\n", flush=True)
        subprocess.run([sys.executable, ROOT / PROGRAMS[command], "-h"])
        sys.exit(3 * (not helps))
    if command == "commit":
        sys.exit(commit_by(words) if Path(words[0]).is_file() else commit(*words) if len(words) > 2 else usage(__doc__))
    if command == "run" and Path(words[0]).is_file():
        laid(words)
    if command in ("run", "prove", "serve") and (site := Path(words[0], "private/site.json")).exists():
        told = json.loads(site.read_text())
        ready(told["plain"], *["writer"] * (command == "run" and exact(told) or "--exact" in words))
    if command == "toy":
        start.need("machine numpy tokenizers jinja2")
        run(sys.executable, PROGRAMS["toy"], "make", sheltered(words[0]).resolve(), "--fastest", "--unplanned")
        sys.exit(print(f"WEIGHTS is {words[0]}/maverick, --safeguards {words[0]}/guard, and --settings {words[0]}/work."))
    if command == "index":
        start.need("machine numpy")
        start.build("client", "verifier", *["cpu"] * ("--toy" in words), *["gpu"] * ("--cards" in words))
    become(PROGRAMS[command], *["for"] * (command == "convert"), *words)
