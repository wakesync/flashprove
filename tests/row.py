#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Whole runs of this tree, and the same road on toys. TAPE has the tape's sizes, auto, or again
for new tapes of the plans in OUT.
The one-time proofs are thin too. TAPE and THIN are auto unless set; empty, they turn these off. With KL, a folder of the kernel's programs,
all get schedules and plans. WORDS go to the planners.

    tests/row.py plan OUT MODEL SET WEIGHTS REQUESTS ...   MODEL is as in record.py, SET has the engine's other settings;
                                                           then weights and requests for each model that will prove
    tests/row.py lay OUT WEIGHTS REQUESTS ...              these again, for programs from another machine
    tests/row.py commit OUT OWN KEEP [options]             what KEEP lacks of masters, copies, index and their proofs
    tests/row.py serve OUT OWN KEEP FIRST COUNT [options]  these batches, and their rate from the second on
    tests/row.py verify OUT OWN KEEP BATCH                 the batch for all its clients, and the one-time proofs
    tests/row.py lean OUT [OWN KEEP BATCH words]           asks the kernel's programs about the texts, or the proofs
    tests/row.py toys DIR [KIND ...]                       plans toys, with the settings in the variable SET
    tests/row.py cpu|cards DIR [KIND ...]                  proves them
    tests/row.py judged DIR cpu|cards [KIND ...]           verifies those proofs; both provers must give the same lines
"""

import json
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import kit
import record
from functions.ends.shape import Shape
from plan import common, first_visit, members
from plan.moves import kernel
from plan.named import name_after
from plan.taped import taped
from plan.moves.kernel import tools

if KL := os.environ.get("KL"):
    os.environ |= {"KLB": f"{KL}/klb", "KLT": f"{tools(KL)} tape", "LEAN_STACK_SIZE_KB": "4000000"} | os.environ
GUARD = {"question": 3, "clear": 9}
STATED = dict(
    pools=["any", "last", "mean", "question"],
    windows=[2, 40, 1, 3],
    comparisons=["mean_at_least", "mean_at_most", "sum_at_least", "sum_at_least"],
    bias=[False, True, True, False],
    logits=[["at_least", 6000], ["at_most", -4000]],
    classifier=7,
    policy=["or", ["and", 0, ["not", 3]], 12],
    shown=[1, 2, 10, 11, 12],
)
JUDGE = dict(patterns=0, judge=7, names=[["answer", 1], ["cut", 3]], shown=[1])
NONE = dict(pools=["last"], question=1, clear=0, patterns=0, names=[["piece", 3]], shown=[])
BARE = dict(safeguard=dict(pools=["last"], question=1, clear=0, shown=[2], unasked=True))
SMALL = dict(
    byte_price=2_000,
    weight_rate_bits=1,
    weight_tails=2**12,
    largest_code=2**14,
    weight_shape=2**12,
    weight_running=245_760,
    running_width=32,
    room=0,
)
FIXES = {"rotary": [{"base": 500000}], "strict": ["groups", "routers", "width"]}
EXACT = dict(function="exact", slots=1, positions=64, safeguard=GUARD)
QUICK = dict(weight_rate_bits=1, weight_cosets=1 if KL else 2)
PAIRED = QUICK | {"weight_cosets": 1, "weight_tails": 2**10}  # short and long bf16
TOYS = {
    "ten": (dict(function="ints", cards=2, slots=2, positions=64, safeguard=GUARD), SMALL | {"slopes": 2**12}, "ints"),
    "chats": (dict(function="ints", cards=2, slots=2, positions=64, packed=True, safeguard=GUARD), SMALL, "ints"),
    "stated": (dict(function="ints", cards=2, slots=2, positions=64, safeguard=GUARD | STATED), SMALL, "ints"),
    "judge": (
        dict(function="ints", cards=2, slots=2, positions=64, packed=True, safeguard=GUARD | JUDGE),
        SMALL,
        "ints",
    ),
    "none": (dict(function="ints", cards=2, slots=2, positions=64, safeguard=NONE), SMALL, "ints"),
    "bare": (dict(function="ints", cards=2, slots=2, positions=64, packed=True) | BARE, SMALL, "ints"),
    "class": (dict(function="menu"), {}, "menu", "menu"),
    "exact": (EXACT, QUICK, "exact"),
    "turns": (EXACT | dict(slots=4, packed=True, turns=128), QUICK, "exact"),
    "whole": (EXACT | dict(function="hybrid", fixes=FIXES), QUICK, "hybrid", "hybrid"),
}


def run(*words, log=None, env=None):
    done = subprocess.run(
        list(map(str, words)), cwd=ROOT, env=env, stdout=log and open(log, "w"), stderr=log and subprocess.STDOUT
    )
    if done.returncode:
        sys.exit(
            f"exit {done.returncode}: {' '.join(map(str, words[:4]))}" + (f"\n{log.read_text()[-400:]}" if log else "")
        )


def planner(model, program, out, more, toy):
    words = record.planner(model, program, out, toy)
    if "--set" in words:
        at = words.index("--set") + 1
        more = {"engine": json.loads(words[at])["engine"] | more} if model["function"] == "menu" else more
        return [*words[:at], json.dumps(json.loads(words[at]) | more), *words[at + 1 :]]
    more = {
        key: x for word in map(str, words) if word.startswith("engine=") for key, x in json.loads(word[7:]).items()
    } | more
    return [*words, *[f"engine={json.dumps(more)}"] * bool(more), *os.environ.get("WORDS", "").split()]


def link_to(target, link):
    """Replaces a link, and nothing else."""
    if link.is_symlink():
        link.unlink()
    link.symlink_to(target)


def with_tape(weights, home):
    """Links to both. Padded weights may name files by relative paths, so theirs lie beside them."""
    relative = any('"../' in path.read_text() for path in weights.glob("private.json"))
    (both := weights.with_name(f"{weights.name}.{record.digest(str(home))[:8]}") if relative else home / "both").mkdir(
        exist_ok=True
    )
    for path in *weights.iterdir(), home / "tape", home / "tapes", *home.glob("words"):
        link_to(path, both / path.name)
    return both


def plan(out, model, more, *provers, toy=False):
    model, more = {"safeguard": {}, "settings": Path(provers[0]).resolve()} | json.loads(model), json.loads(more)
    out.mkdir(parents=True, exist_ok=True)
    model, moves = model | dict.fromkeys(["moves", "plans"] * bool(KL), True), ["--moves", "--plans"] * bool(KL)
    again = (sizes := more.pop("tape", os.environ.get("TAPE"))) == "again"

    def write(name, env=None):
        again or run(sys.executable, "-m", *planner(model, name, out, more, toy), log=out / f"{name}.log", env=env)

    def kept(program):
        return " ".join(map(str, [(tape := first_visit.header_of(program)["tape"])["unit"], *tape["blocks"]]))

    def once(program, tapes, write):
        (
            print(
                f"{program.name}:",
                first_visit.fitted(program, tapes, write, again and program.exists() and kept(program)),
            )
            if os.environ.get("THIN")
            else write(None)
        )

    with ThreadPoolExecutor() as pool:
        ranges = partial(pool.submit, once, out / "ranges.jsonl", out / "tapes", partial(write, "ranges"))
        ranges = (
            ranges if (is_class := model["function"] == "menu") else ranges().result
        )  # A class's starts from the batch's words.
        (
            print(
                "tape:",
                taped(out, partial(write, "proof"), kept(out / "proof.jsonl") if again else sizes != "auto" and sizes),
            )
            if sizes
            else write("proof")
        )
        ranges().result() if is_class else ranges()
    members.lay(out)
    print(
        *(
            line
            for name in ("proof", "ranges")
            for line in open(out / f"{name}.log")
            if re.match("size|audit|security|instr|.*FAIL", line)
        ),
        sep="",
        end="",
    )
    (out / "0/tapes").mkdir(parents=True, exist_ok=True)
    sizes or common.seal_whole(out / "proof.jsonl", out / "setup.jsonl")
    kit.plan_indexes(out)
    for own in range(len(provers) // 2):
        if own and not is_class:  # a further model in the same frame
            (out / str(own)).exists() or shutil.copytree(out / "0", out / str(own), symlinks=True)
            continue
        (home := out / str(own)).mkdir(exist_ok=True)
        (home / "setup.jsonl").unlink(missing_ok=True)
        if is_class and own:
            other = model | {"settings": Path(provers[2 * own]).resolve()}
            members.join(
                out,
                home,
                lambda name, follows, env: run(
                    sys.executable,
                    "-m",
                    *planner(other, name, home, more | follows, toy),
                    log=home / f"{name}.log",
                    env=env,
                ),
            )
        is_class and members.keep_words(out, home)
        setups = common.split((home if own else out) / "setup.jsonl", home)
        once(
            guard := home / "guard.jsonl",
            home / "tapes",
            lambda env: run(
                sys.executable,
                "-m",
                "functions.ends.once",
                setups["safeguard"],
                guard,
                *moves,
                log=home / "guard.log",
                env=env,
            ),
        )
        os.environ.get("THIN") or name_after(guard, out / "0/guard.jsonl")
        for stack, program in one_time(out, str(own)).items() if os.environ.get("THIN") else ():
            run(
                sys.executable,
                "-m",
                "plan.link",
                setups[stack],
                link := home / f"{record.STACKS[stack][1]}.jsonl",
                stack,
                "--thin",
                *moves,
            )
            first_visit.pair(program, link)
        for path in out.glob("tapes/*"):
            (link := home / "tapes" / path.name).is_symlink() or link.symlink_to(f"../../tapes/{path.name}")
    lay(out, *provers)


def lay(out, *provers):
    for own, (weights, requests) in enumerate(zip(provers[::2], provers[1::2])):
        home, weights = out / str(own), Path(weights).resolve()
        link_to(with_tape(weights, home) if (home / "tape").exists() else weights, home / "weights")
        more = [out / "proof.jsonl"] * bool(
            (shape := Shape(out / "proof.jsonl")).judge
        )  # It judges texts as if it had served them.
        if shape.ahead:
            more = [home / "prompt"]
            more[0].write_text(str(memoryview((weights / "safeguard/prompt").read_bytes()).cast("I").tolist()))
        [*map(Path.unlink, (home / "batches").glob("[0-9]*"))]
        run(
            sys.executable,
            "batches.py",
            out / "proof.jsonl",
            Path(requests).resolve(),
            home / "batches",
            *more,
            log=home / "batches.log",
        )


def branch(out, own, keep):
    return ["--weights", out / own / "weights", "--keep", keep]


def both(out, own, keep):
    """For a batch. A toy has both secret stacks in one folder."""
    toy = first_visit.header_of(out / "proof.jsonl")["toy"]
    return [*branch(out, own, keep), "--index", keep / "index", *["--second", keep / "guard"] * (not toy)]


def folders(out, keep):
    toy = first_visit.header_of(out / "0/setup.jsonl")["toy"]
    return {"weights": keep, "safeguard": keep if toy else keep / "guard"}


def setups(out, keep):
    """Each one's name, folder and last file."""
    for (stack, at), start in zip(folders(out, keep).items(), ("", "guard.")):
        for name, folder in ("master", at / "master"), ("setup", at):
            folder.mkdir(parents=True, exist_ok=True)
            yield start + name, folder, folder / f"{stack}.head"


def one_time(out, own):
    return {"safeguard": out / own / "guard.jsonl", "weights": members.own(out, out / own, "ranges")}


def commit(out, own, keep, *options, prover="build/prove"):
    keep = Path(keep).resolve()
    for name, folder, last in setups(out, keep):
        if not last.exists():
            run(prover, out / own / f"{name}.jsonl", folder / f"{name}.unused", *branch(out, own, folder), *options)
    kit.indexed(out, keep, ROOT / prover)
    for stack, program in one_time(out, own).items():
        if not (proof := out / own / f"{stack}.{keep.name}.proof").exists():
            index = ["--index", keep / f"{program.stem}.index"] * Path(f"{program}.index").exists()
            run(prover, program, proof, *branch(out, own, folders(out, keep)[stack]), *index, "--check", *options)


def serve(out, own, keep, first, count, *options):
    batches, times = [out / own / f"batches/{int(first) + i}" for i in range(int(count))], []
    words = [
        sys.executable,
        "serve.py",
        members.own(out, out / own, "proof"),
        out / own / "served",
        *batches,
        *both(out, own, Path(keep).resolve()),
        *options,
    ]
    with subprocess.Popen(words, cwd=ROOT, stdout=subprocess.PIPE, text=True) as server:
        for line in server.stdout:
            print(line, end="", flush=True)
            times += map(float, re.findall(r"^batch \d+: ([\d.]+) ms", line))
    tokens = [sum(len(r["prompt"] + r["reply"]) for r in map(json.loads, open(path))) for path in batches]
    if len(times := times[: len(tokens)]) == len(tokens) > 2:  # The last batch may open its own weights.
        print(
            f"RATE {1000 * sum(tokens[1:-1]) / sum(times[1:-1]) / json.loads(next(open(out / 'proof.jsonl')))['cards']:.0f} tokens a second and card"
        )
    sys.exit(server.returncode)


def judge(name, *words):
    start, done = time.time(), subprocess.run([first_visit.VERIFIER, *words, "--toy"], stdout=subprocess.PIPE, text=True)
    print(
        "/".join(name.parts[-3:]),
        record.digest(name)[:8],
        *done.stdout.splitlines()[-1:],
        f"({time.time() - start:.1f} s)",
    )
    return done.returncode == 0


def check(out, own, keep, proof, *files):
    once, files = one_time(out, own), (*files, "--seal", keep / "index.seal")
    good = judge(keep / "index.seal", out / "index.jsonl", os.devnull, *files[-2:], "--tapes", out / "0/tapes")
    for stack in once:
        head = out / own / f"{stack}.{keep.name}.proof"
        if Path(f"{(program := one_time(out, '0')[stack])}.index").exists():
            first_visit.checked(f"{program}.index", out / "0/tapes", seal := keep / f"{program.stem}.index.seal")
            good &= judge(head, f"{program}.thin", head, "--seal", seal)
        else:
            good &= judge(head, program, head, *["--tapes", out / "0/tapes"] * (out / "0/tapes").exists())
        files += "--head", f"{stack}={head}", "--names", f"{stack}={folders(out, keep)[stack]}/public/{stack}.names"
    if (short := out / "proof.jsonl.thin").exists():
        return judge(proof, short, proof, *files) and good
    return judge(proof, out / "proof.jsonl", proof, *files) and good


def verify(out, own, keep, batch):
    public, private = out / own / "served" / batch, out / own / "served.private" / batch
    files = {name: private / f"all.{name}" for name in ["receipts"]}
    files["receipts"].write_text(
        "".join(path.read_text() for path in sorted((private / "receipts").iterdir(), key=lambda path: int(path.name)))
    )
    files |= {"layout": public / "layout"} if (public / "layout").exists() else {}
    sys.exit(
        not check(
            out,
            own,
            Path(keep).resolve(),
            public / "proof",
            *(word for name in files for word in (f"--{name}", files[name])),
        )
    )


def lean(out, *proved):
    batch, *words = kernel.words(out)
    pin = "pin=" + subprocess.check_output([tools(KL), "pin", batch, *words], text=True).split()[-1]
    words += [f"proofs={KL}/certificates"]
    asks = [
        [tools(KL).name, "ahead", batch],
        ["klp", batch, "whole", "parts"],
        ["klq", batch, pin],
        ["klv", "keep", batch, out / "kept", pin],
    ]
    if proved:
        own, keep, proof, *more = proved
        heads = {stack: f"{out}/{own}/{stack}.{Path(keep).name}.proof" for stack in record.STACKS}
        names = {stack: f"{at}/public/{stack}.names" for stack, at in folders(out, Path(keep)).items()}
        link_to(Path(keep, "index.seal").resolve(), Path(f"{batch}.seal"))
        asks = [
            [
                tools(KL).name,
                how,
                batch,
                heads["weights"],
                names["weights"],
                proof,
                f"gweights={heads['safeguard']}",
                f"gnames={names['safeguard']}",
                *more,
            ]
            for how in ("verify", "run")
        ]
    for program, *ask in asks:
        start, done = time.time(), subprocess.run([f"{KL}/{program}", *ask, *words])
        print(program, ask[0], "exit", done.returncode, f"({time.time() - start:.0f} s)", flush=True)


def toy_weights(kind, folder, *words):
    if kind == "class":
        folder.with_suffix(".json").exists() or run(
            sys.executable, "tests/menu.py", "made", "llama", "uneven", json.dumps({"layers": 2, "folder": str(folder)})
        )
        return [folder / path for name in ("llama", "uneven") for path in (name, f"{name}/requests")]
    if kind == "whole":
        from functions.hybrid.rules import TOY, WIDE, with_kinds

        frame = with_kinds(WIDE | TOY | dict(slots=1, positions=64, safeguard=GUARD, fixes=FIXES))
        for own, blocks in enumerate(("*G*G", "MEM*E")):
            run(
                sys.executable,
                "tests/hybrid.py",
                folder / str(own),
                "pass",
                "model=" + json.dumps({"vocabulary": 300, "blocks": blocks}),
                *(f"{key}={json.dumps(x)}" for key, x in frame.items()),
            )
        (folder / "requests").write_text("".join((folder / own / "requests").read_text() for own in "01"))
        return folder / "0", folder / "requests", folder / "1", folder / "requests"
    if TOYS[kind][0]["function"] == "exact":
        run(
            sys.executable,
            "tests/exact.py",
            folder,
            "everywhere=true",
            "pass",
            'ends={"lines": 2048, "at_once": 1}',
            f"safeguard={json.dumps(GUARD)}",
            'model={"heads": 2, "sources": 1, "vocabulary": 300}',
            *words,
        )
        return folder, folder / "requests"
    sys.path.insert(0, str(ROOT / "tests"))
    import ints

    settings = ints.made_up_settings(shape := ints.SIZES["small"][0], 2)
    ints.write_weights(folder, settings | {"layers": settings["layers"] * 2}, 4, 60 - 35 * (kind != "ten"))
    n = len((guard := TOYS[kind][0]["safeguard"]).get("pools", "1"))
    ints.safeguard.write(
        folder,
        ints.random.integers(-99, 99, (5, n, shape["width"])),
        [0] * n,
        [1] * n,
        [3, 1, 4][: guard["question"]],
        ints.safeguard.made_up(1280),
        [*range(n), 5, *range(6)] * (kind in ("stated", "judge")),
    )
    return folder, folder / "requests"


def prove_toy(out, kind, own, by):
    home, prover = out / own, "cpu/prove" if by == "cpu" else "build/prove"
    (home / "replay").mkdir(exist_ok=True)
    options = [
        "--test-keys",
        *["--model", f"functions/{TOYS[kind][2 + int(own)]}/model.py", "--replay", home / "replay"] * (by == "cpu"),
    ]
    commit(out, own, home / by, *options, prover=prover)
    files = [word for name in ("receipts", "openings", "layout") for word in (f"--{name}", home / f"{name}.{by}")]
    run(
        prover,
        members.own(out, out / own, "proof"),
        home / f"batch.{by}.proof",
        *both(out, own, home / by),
        "--requests",
        home / "batches/0",
        *files,
        "--check",
        *options,
    )


def plan_toy(out, kind):
    (weights := out / "made").mkdir(exist_ok=True)
    plan(
        out,
        json.dumps(TOYS[kind][0] | {"frame" if kind == "class" else "settings": str(weights)}),
        json.dumps(TOYS[kind][1] | json.loads(os.environ.get("SET", "{}"))),
        *toy_weights(kind, weights, *(f"turns={x}" for key, x in TOYS[kind][0].items() if key == "turns")),
        toy=True,
    )


def provers(folder, kinds):
    return [(kind, own) for kind in kinds or TOYS for own in "01" if (folder / kind / own / "batches").exists()]


def side_by_side(task, folder, jobs):
    def start(job):
        (folder / job[0]).mkdir(parents=True, exist_ok=True)
        try:
            run(sys.executable, __file__, task, folder / job[0], *job, log=folder / f"{task}.{'.'.join(job)}.log")
        except SystemExit as why:
            return print(*job, "FAILS", why, file=sys.stderr)
        return True

    with ThreadPoolExecutor() as pool:
        sys.exit(not all(list(pool.map(start, jobs))))


def toys(folder, *kinds):
    side_by_side("plan_toy", folder, [[kind] for kind in kinds or TOYS])


def cpu(folder, *kinds):
    side_by_side("prove_toy", folder, [[*job, "cpu"] for job in provers(folder, kinds)])


def cards(folder, *kinds):
    for kind, own in provers(folder, kinds):
        prove_toy(folder / kind, kind, own, "cards")


def judged(folder, by, *kinds):
    good = True
    for kind, own in provers(folder, kinds):
        home = folder / kind / own
        files = [
            word
            for name in ("receipts", "openings", "layout")
            if (home / f"{name}.{by}").exists()
            for word in (f"--{name}", home / f"{name}.{by}")
        ]
        good &= (home / f"batch.{by}.proof").exists() and check(
            folder / kind, own, home / by, home / f"batch.{by}.proof", *files
        )
    sys.exit(not good)


if __name__ == "__main__":
    os.environ.update({key: os.environ.get(key, "auto") for key in ("TAPE", "THIN")})
    tasks = {
        f.__name__: f for f in (plan, lay, commit, serve, verify, lean, plan_toy, prove_toy, toys, cpu, cards, judged)
    }
    if len(sys.argv) < 3 or sys.argv[1] not in tasks:
        sys.exit(__doc__)
    tasks[sys.argv[1]](Path(sys.argv[2]).resolve(), *sys.argv[3:])
