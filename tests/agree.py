# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""All verifiers give the same verdict on the same files, honest or changed.

    python3 tests/agree.py DIR [make] [compare] [time] [options]      all three steps unless some are named
    python3 tests/agree.py DIR add PROGRAM.thin PROOF [the verifier's options] [--tapes FOLDER] [--lean CALL]
        one more case, for proofs made elsewhere. CALL is a call of klv that names the files proof, receipts, requests, committed and layout so.
        A case may also have a call of fv under the key "proved".

make runs the toys in a copy of the tree, and keeps the files of each call of a verifier or of check.py. --only and --skip pick jobs by a pattern,
and --jobs NAME takes those of tests/NAME.sh. --built takes the programs as they are.
compare gives each case to verifier, under each form of the program (PROGRAM.thin in turn on one core, and side by side on four), or to check.py and the page,
and then does so again with one file changed at a place that --seed fixes: --changes for a proof, and fewer for another file.
--files and --ways pick files and changes by a pattern. It writes DIR/record.tsv. What the same programs have said of the same files is taken from DIR/trials.
The exit code is 4 if one said yes and another didn't, or all took a changed proof, seal, request, receipt or opening, and 1 if they differ otherwise than the last line allows.
time prints the seconds of whole calls on 1, 4 and 8 cores.
"""

import argparse
import json
import os
import random
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tarfile
import tempfile
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from functools import cache, partial
from hashlib import blake2b, sha256
from lzma import LZMAError
from multiprocessing import get_context
from pathlib import Path
from queue import Queue

ROOT = Path(__file__).resolve().parent.parent
TOOLS = {"thick": "verifier/target/release/verifier", "prove": "cpu/prove"}
PLAIN = "out/sums/x86_64/verifier"  # For older processors. It joins once ./build.sh sums has made it.
BESIDE = ".thin", ".thin.late", ".bound"
STACKS, GIVEN = ("weights", "safeguard"), ("--layout", "--receipts", "--requests", "--openings", "--committed")
NO_VERDICT = "--inputs --blind --tape --values --without-equation --trace --bill -".split()
SKIP = r"forced|unique|_entries|_convert|drawn|gained|float64|exact_codes|masks|row\.py toys \$D;|instructions|cells\.py|curves|mended|far_serve|far_record|long_rooms|listed|build\.sh|look|unable|lowered|ref\.py"
SKIP += "|unrun|leaned" * (not os.environ.get("KL"))
MORE = [
    f"python3 tests/row.py toys $D {x}; python3 tests/row.py cpu $D {x}; python3 tests/row.py judged $D cpu {x}"
    for x in "ten class exact chats stated judge".split()
]
LONG = ["tests/long/kits.sh $D planes", "tests/long/kits.sh $D bf16", "tests/long/far_thin.sh $D"]
LONG += [
    f"export PYTHONPATH=.:tests:tests/long; python3 tests/long/long_row.py toys $D {x}; python3 tests/long/long_row.py cpu $D {x}; python3 tests/long/long_row.py judged $D cpu {x}"
    for x in ["whole"]
]
MORE += LONG
ON_PAGE = set(
    "--requests --committed --abreast --exact --show --brief --toy --once --kept --unkept --text".split()
)


# Keeping files


class Store:
    def __init__(self, folder):
        self.folder = folder
        for name in "files", "seen", "calls":
            (folder / name).mkdir(parents=True, exist_ok=True)

    def keep(self, path):
        about = os.stat(path)
        seen = self.folder / f"seen/{about.st_dev}.{about.st_ino}.{about.st_size}.{about.st_ctime_ns}"
        if not seen.exists():
            name = blake2b(whole := Path(path).read_bytes(), digest_size=16).hexdigest()
            for place, x in (self.folder / "files" / name, whole), (seen, name.encode()):
                if not place.exists():
                    (part := place.with_suffix(f".{os.getpid()}")).write_bytes(x)
                    part.replace(place)
        return seen.read_text()

    def all(self, files):
        return {
            name: self.keep(path)
            for name, path in files.items()
            if path == os.devnull or os.path.isfile(path) and os.path.getsize(path) < 2**31
        }

    def below(self, name, folder):
        return self.all(
            {f"{name}/{x.relative_to(folder)}": x for x in Path(folder).rglob("*")}
            if os.path.isdir(folder)
            else {name: folder}
        )


def parsed(words):
    """The plain words, and the options with their values."""
    plain, options, words = [], {}, iter(words)
    for word in words:
        name, is_joined, value = word.partition("=")
        if not word.startswith("--"):
            plain.append(word)
        elif word in (
            "--toy",
            "--time",
            "--check",
            "--test-keys",
            "--once",
            "--close",
            "--exact",
            "--show",
            "--brief",
            "--line-alarm",
            "--running-alarm",
            "--take-padded",
            "--listed",
            "--kept",
            "--unkept",
        ):
            options[word] = None
        else:
            value = value if is_joined else next(words, "")
            options |= dict([f"{name} {value}".split("=", 1)]) if name in ("--head", "--names") else {name: value}
    return plain, options


def note(store, tool, words):
    if set(words) & set(NO_VERDICT):
        return
    plain, options = parsed(words)
    call = {"tool": tool, "at": time.time_ns(), "job": os.environ.get("JOB_FOLDER", "added")}
    if tool == "check":
        first, *rest = plain
        odd = any(
            x.is_symlink() or not (x.is_file() or x.is_dir())
            for folder in rest
            for x in [Path(folder), *Path(folder).rglob("*")]
        )
        home = os.path.exists(f"{first}/pins")
        if odd or options.keys() - ON_PAGE or len(rest) != 2 - home * (1 + ("--once" in options)):
            return
        names = ["home", *(f"given/{Path(x).name}" for x in rest)] if home else ["kit", "ids", "given"]
        files = {
            key: x
            for name, path in zip(names, plain)
            for key, x in store.below(name, path).items()
            if key not in ("home/notes", "home/.own")
        }
        files |= store.all({name[2:]: options[name] for name in ("--requests", "--committed") if name in options})
        files |= store.below("text", options["--text"]) if "--text" in options else {}
        call["words"] = names + [
            word
            for name, x in options.items()
            if name != "--abreast"
            for word in ([name] if x is None else [name, name[2:]])
        ]
    else:
        program, proof = plain[:2]
        stem, keep = program.removesuffix(".thin"), options.get("--keep", ".")
        stem += ".class" * (tool == "prove" and os.path.exists(f"{stem}.class"))
        thick = {
            "thick": stem,
            "words": options.get("--words", f"{stem.removesuffix('.class')}.words"),
        }
        files = store.all({f"p{end}": stem + end for end in BESIDE} | thick | {"proof": proof})
        for key, kept in ("head", "{}.index"), ("names", "public/{}.names"):
            files |= store.all({f"{key}.{x}": options.get(f"--{key} {x}", f"{keep}/{kept.format(x)}") for x in STACKS})
        files |= store.all({name[2:]: options[name] for name in GIVEN if name in options})
        seals = options.get("--seal"), f"{stem}.seal", f"{options.get('--index', keep)}/index.seal"
        files |= store.all({"seal": next((x for x in seals if x and os.path.exists(x)), seals[1])})
        tapes = options.get("--tapes") or f"{options.get('--weights')}/tapes"
        call["lean"] = options.get("--lean")
        call["tapes"] = store.all({x.name: x for x in Path(tapes).glob("*")})
        if tool == "prove" and ("p.thin" not in files or "--second" in options):
            call["tool"] = "known"  # It only tells which programs and tapes belong together.
    (store.folder / f"calls/{call['at']}.{os.getpid()}").write_text(json.dumps(call | {"files": files}))


# Making toys


def copy_of_tree(tree):
    """The programs are as built, under other names."""
    subprocess.run(
        ["rsync", "-a", *"--delete --exclude=.git --exclude=/out --exclude=/build --exclude=target ./".split(), tree],
        cwd=ROOT,
        check=True,
    )
    noted = f"{sys.executable} -SE {tree}/tests/agree.py note"
    for tool, path in TOOLS.items():
        (tree / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / path, tree / f"{path}.real")
        (tree / path).unlink(missing_ok=True)
        steps = (
            f'"$0.real" "$@" || exit\n{noted} {tool} "$@"'
            if tool == "prove"
            else f'{noted} {tool} "$@"\nexec "$0.real" "$@"'
        )
        (tree / path).write_text(f"#!/bin/sh\n{steps}\n")
        (tree / path).chmod(0o755)
    shutil.copytree(ROOT / "client/target/release", tree / "client/target/release", dirs_exist_ok=True)
    start = 'if __name__ == "__main__":\n'
    (check := tree / "check.py").write_text(
        check.read_text().replace(start, start + f"    subprocess.run([*{noted.split()}, 'check', *sys.argv[1:]])\n")
    )
    (tree / "build.sh").write_text("#!/bin/sh\n")
    (first := tree / "start.py").write_text(
        first.read_text()
        .replace('case "rust":\n', 'case "rust":\n            return None\n')
        .replace('u", MAKE', 'u", ":"')
    )
    (jobs := tree / "tests/jobs.sh").write_text(re.sub(r"(?m)^printf .*build.sh.*\n", "", jobs.read_text()))


def make():
    (o.dir / "tmp").mkdir(exist_ok=True)
    copy_of_tree(tree := o.dir / (name := o.jobs or "toys"))
    parts = [
        (tree / f"tests/{x}.sh").read_text().split("# jobs\n")
        for x in (
            [o.jobs]
            if o.jobs
            else ["slow", "long/quick", "quick"] if (tree / "tests/long").exists() else ["slow", "quick"]
        )
    ]
    jobs = [
        x
        for x in [x for x in MORE if not o.jobs and (len(parts) > 2 or "long" not in x)]
        + [
            re.sub(r"; (\S+ )?python3 tests/masks\.py \S+$", "", x).replace("harm.py $D | says ok", "harm.py $D || :")
            for _, jobs in parts
            for x in jobs.splitlines()
        ]
        if re.search(o.only, x) and not re.search(o.skip, x)
    ]
    (script := tree / f"tests/{name}.sh").write_text(
        "".join(re.sub(r"(?m)^\. .*\n", "", x) for x, _ in parts[1:])
        + parts[0][0]
        + "# jobs\n"
        + "".join(x + "\n" for x in jobs)
    )
    return subprocess.run(["bash", script, o.dir / "jobs"], env=os.environ | {"TMPDIR": str(o.dir / "tmp")}).returncode


# Cases


def header_of(program):
    try:
        with open(FILES / program) as file:
            return dict(json.loads(file.readline()))
    except (ValueError, TypeError, IsADirectoryError):
        return {}


def label(call):
    folder, files = Path(call["job"]), call["files"]
    jobs = dict(x.split(" ", 1) for x in open(folder.with_name("jobs"))) if folder.name.isdigit() else {}
    job = re.sub(
        r"export \S+ |python3 |tests/|\.py|\$D\S* ?|--\w+ verifier\S+|[;|].*", "", jobs.get(folder.name, folder.name)
    ).strip()[:40]
    if call["tool"] == "check":
        return f"{folder.parent.name[:4]} {job}: check {call['words'][0]}{' committed' * ('--committed' in call['words'])}"
    header = header_of(files.get("p.thin") or files["thick"])
    return f"{folder.parent.name[:4]} {job}: {header.get('name')}{' link' * ('link' in header)}{' late' * ('late' in header)}{' once' * ("thin" in header and "tape" in header)}"


def gathered():
    """Each case once. A kit's thin program is found again by its bytes."""
    calls, known, cases = [], {}, {}
    for folder in Store(o.dir / "store").folder, *(o.dir / "tmp").rglob("agree"):
        for x in (folder / "files").iterdir():
            x.suffix or (FILES / x.name).exists() or os.link(x, FILES / x.name)
        calls += [json.loads(x.read_text()) for x in (folder / "calls").iterdir()]
    calls.sort(key=lambda x: x["at"])
    (o.dir / "tapes").mkdir(exist_ok=True)
    for last_round in False, True:
        for call in calls:
            files = call["files"]
            for name, x in call.get("tapes", {}).items():
                (path := o.dir / "tapes" / name).exists() or os.link(FILES / x, path)
            if call["tool"] != "check" and "p.thin" in files:
                if "thick" in files:
                    known[files["p.thin"], files.get("p.bound")] = {
                        key: x for key, x in files.items() if key.startswith(("thick", "words"))
                    }
                files = known.get((files["p.thin"], files.get("p.bound")), {}) | files
                if "thick" in files and "p.bound" not in files and not belong(files["p.thin"], files["thick"]):
                    files = {key: x for key, x in files.items() if not key.startswith("thick")}
            if call["tool"] == "check" and not any(x.endswith("/total") for x in files):
                files = {key: x for key, x in files.items() if not key.endswith("total.jsonl")}  # Nothing reads them.
            if call["tool"] != "check" and "index" not in header_of(files.get("p.thin") or files.get("thick", "")):
                files = {key: x for key, x in files.items() if key != "seal"}
            if (
                last_round
                and call["tool"] != "known"
                and (call["tool"] == "check" or "proof" in files and files.keys() & {"p.thin", "thick"})
            ):
                words = {key: call.get(key) for key in ("words", "lean", "proved")}
                cases.setdefault(
                    json.dumps([files, words], sort_keys=True), {"files": files, "label": label(call)} | words
                )
    return [x | {"number": i} for i, x in enumerate(cases.values()) if re.search(o.only, x["label"]) and on_page(x)]


@cache
def belong(thin, thick):
    return "plan" in header_of(thin) or header_of(thick).get("plan", "").startswith(header_of(thin).get("written") or tagged((FILES / thin).read_bytes()))


def on_page(case):
    """The page takes only unpacked kits, of thin programs."""
    if (
        any(re.search(r"kit/.*\.(jsonl|xz)$", x) for x in case["files"])
        or {x for x in case["words"] or () if x[0] == "-"} - ON_PAGE
    ):
        return False
    try:
        with tarfile.open(FILES / kit) if (kit := case["files"].get("kit")) else nullcontext(()) as packed:
            return all(x.isreg() and x.size < 2**24 and re.fullmatch(r"\w[\w.-]*(?<!\.jsonl)", x.name) for x in packed)
    except (tarfile.TarError, EOFError, LZMAError):
        return False


def kind_of(name):
    return re.sub(
        r"^(home/|given/[^/]*/(?=replies|batches)|given/)?(batches/[^/]*/)?",
        "",
        re.sub(r"[0-9a-f]{16,}|\b\d+\b", "N", name),
    )


def changed(name, whole, others, coin):
    """A change that looks at nothing but the file's length. Gives its name and the new bytes."""
    n, is_text = len(whole), b"\0" not in whole[:4096] and whole[:4096].isascii()
    near = coin.choice(
        [200, 8192] if name.startswith("head") else [64, n, n] if name.endswith("seal") else [400, -400, n, n, n, n]
    )
    at = coin.randrange(max(min(abs(near), n), 1))
    at = n - 1 - at if near < 0 else at
    char = bytes([coin.choice(b' 0123456789abcdef-+.eE,:[]{}"\\\n\tntu\xc3' if is_text else b"\0\xff")])
    lines = whole.split(b"\n") if is_text else [whole]
    line = coin.randrange(len(lines))
    ways = {
        "bit": lambda: whole[:at] + bytes([whole[at] ^ 1 << coin.randrange(8)]) + whole[at + 1 :],
        "byte": lambda: whole[:at] + char + whole[at + 1 :],
        "more": lambda: whole[:at] + char + whole[at:],
        "less": lambda: whole[:at] + whole[at + 1 :],
        "cut": lambda: whole[:at],
        "last": lambda: whole[:-1],
        "pad": lambda: whole + char * coin.choice([1, 16]),
        "other": lambda: (FILES / coin.choice(others)).read_bytes(),
        "twice": lambda: b"\n".join(lines[: line + 1] + lines[line:]),
        "drop": lambda: b"\n".join(lines[:line] + lines[line + 1 :]),
    }
    weights = [8, 8 if is_text else 3, 1 + 2 * is_text, 1 + is_text, 1, 1, 1, 2 * bool(others), is_text, is_text]
    way = coin.choices([*ways], [x * bool(re.search(o.ways, way)) for way, x in zip(ways, weights)])[0] if n else "pad"
    return f"{way} {at} {whole[at:at + 1].hex()}>{(new := ways[way]())[at:at + 1].hex()}", new


def laid(case, folder, name=None, new=None):
    for own, x in case["files"].items():
        (folder / own).parent.mkdir(parents=True, exist_ok=True)
        if own == name:
            new is None or (folder / own).write_bytes(new)
        else:
            (shutil.copy if own == "list" else os.link)(FILES / x, folder / own)
    if "home" in (case["words"] or ()):
        for own in "home/keep", "home/asked", "home/checked", *(x for x in case["words"] if x[:6] == "given/"):
            (folder / own).mkdir(parents=True, exist_ok=True)
        subprocess.run([sys.executable, ROOT / "own.py", "home"], cwd=folder, env=closed(folder), check=True)
    if (folder / "kit").is_file():
        shutil.unpack_archive(folder / "kit", folder / "unpacked", "xztar", filter="data")


def closed(folder):
    return os.environ | {"XDG_CACHE_HOME": f"{folder}/cache", "XDG_STATE_HOME": f"{folder}/state"}


# Verifiers


def ran(folder, cores, *words, errors=False):
    try:
        done = subprocess.run(
            ["taskset", "-c", ",".join(map(str, cores)), *map(str, words)],
            cwd=folder,
            env=closed(folder),
            capture_output=True,
            timeout=o.seconds,
        )
    except subprocess.TimeoutExpired:
        return "late", []
    said, more = (
        [
            "".join(c if c.isprintable() else "\ufffd" for c in line)
            for line in x.decode(errors="replace").split("\n")
            if line
        ]
        for x in (done.stdout, done.stderr)
    )
    return done.returncode, said + more[-3:] * (errors and done.returncode in (1, errors) or not said)


def verdict(code, lines):
    """With the lines that a yes vouches for."""
    last = "".join(lines[-1:])
    word = (
        "yes"
        if (code, last[:3]) in ((0, "YES"), (4, "OWE"))
        else "no" if code == 1 and last.startswith("NO: ") else f"none {code}"
    )
    return word, sorted(x for x in lines[:-1] if not x.startswith("program ")) if word == "yes" else [], last


def readers(case, name=""):
    """By name: whether it gets one core, and the call. Left out are those that don't read the changed file."""
    files, small = case["files"], ("prlimit", "--as=24000000000")
    if words := case["words"]:

        def check(folder, cores, program, *words):
            code, lines = ran(folder, cores, *program, *words)
            lines = [re.sub(", (with(out)? the proved|its) [^,)]*", "", x) for x in lines]  # Builds and engines differ.
            last = "".join(lines[-1:])
            return (
                "yes" if code == 0 else "no" if code == 1 and last.startswith("NO: ") else f"code {code}",
                lines * (code in (0, 2, 4, 5, 6)),
                last,
            )

        unpacked = ["unpacked" if x == "kit" and "kit" in files else x for x in words]
        return {
            "page": (0, lambda *x: check(*x, ["node", ROOT / "tests/page.mjs"], *unpacked)),
            "check.py": (0, lambda *x: check(*x, [sys.executable, ROOT / "check.py"], *words)),
        }
    given = ["--toy", *(x for key in (*GIVEN, "--seal") if key[2:] in files for x in (key, key[2:]))]
    given += (
        x
        for key in ("head", "names")
        for stack in STACKS
        if f"{key}.{stack}" in files
        for x in (f"--{key}", f"{stack}={key}.{stack}")
    )
    found = {}
    if "p.thin" in files:
        for one in 1, 0:
            found[f"thin.{'one' if one else 'many'}"] = one, lambda *x, one=one: verdict(
                *ran(*x, *small, ROOT / TOOLS["thick"], "p.thin", "proof", *given, *["--ahead", 0] * one)
            )
    if case["lean"] and name in ("", *re.split("[ =]", case["lean"])):

        def lean(*x):
            code, lines = ran(*x, *shlex.split(case["lean"]), errors=True)
            code, lines = {4: 0, 5: 2}.get(code, code), [
                x.removeprefix("TOY ") for x in lines
            ]  # Its tool for toys marks all that it says.
            last = "".join(lines[-1:])
            return (
                (
                    "yes"
                    if code in (0, 2) and re.search(r" YES, 0 NO|^YES, |^\w{64}$", last)
                    else (
                        "no"
                        if code in (1, 2) and re.search(r"^NO:|: NO\b|[1-9]\d* NO|: no$", "\n".join(lines), re.M)
                        else f"none {code}"
                    )
                ),
                None,
                " ".join(x for x in lines if "NO" in x or "index " in x) or last,
            )

        found["klv"] = 0, lean
    if case["proved"] and name in ("", *re.split("[ =]", case["proved"])):
        first, *call = shlex.split(case["proved"])

        def proved(tool, *x):
            code, lines = ran(*x, tool, *call, errors=3)
            last = (lines or [""])[-1]
            word = (
                "yes" if code in (0, 2, 4, 5) and last[:3] in ("YES", "HEL") else "no" if code == 1 else f"none {code}"
            )
            return word, None, " | ".join(x for x in lines[::-1] if " is trusted" not in x)

        for tool in sorted(Path(first).parent.glob("fv*")):  # all builds
            found[tool.name] = 0, partial(proved, tool)
    if "thick" in files and not name.startswith("p."):

        def thick(folder, cores, *more, tool=ROOT / TOOLS["thick"]):
            more += "--tapes", o.dir / "tapes"
            said = verdict(
                *ran(
                    folder,
                    cores,
                    *small,
                    tool,
                    "thick",
                    "proof",
                    *given,
                    *more,
                    *["--words", "words"] * ("words" in files),
                )
            )
            return said

        header = header_of(files["thick"])
        if "tape" in header and "words" in files:  # Then it serves only provers.
            return found
        found["thick.many"] = 0, thick
        if (ROOT / PLAIN).exists():
            found["thick.plain"] = 0, lambda *x: thick(*x, tool=ROOT / PLAIN)
        if not name or "p.thin" not in files:
            found["thick.one"] = 1, lambda *x: thick(*x, "--ahead", 0, "--factored", 2**6)
    return found


def heard(case, name, new, calls):
    cores = LANES.get()
    try:
        with tempfile.TemporaryDirectory(dir=o.dir / "work") as folder, ThreadPoolExecutor(4) as pool:
            laid(case, Path(folder), name, new)
            free = Queue()
            [*map(free.put, cores)]

            def alone(call):
                said = call(folder, [core := free.get()])
                return free.put(core) or said

            said = dict(zip(ones := [x for x in calls if calls[x][0]], pool.map(alone, [calls[x][1] for x in ones])))
            return said | {x: call(folder, cores) for x, (one, call) in calls.items() if not one}
    finally:
        LANES.put(cores)


def trial(case, name="", number=0, others=()):
    whole, coin = (FILES / case["files"][name]).read_bytes() if name else b"", random.Random(
        f"{o.seed} {case['files'].get(name)} {name} {number}"
    )
    how, new = changed(name, whole, others, coin) if name and number >= 0 else ("gone" * bool(name), None)
    if name and new == whole or not (calls := readers(case, name)):
        return None
    used = [x for x in PROGRAMS if case["words"] or not re.search(r"road|check\.|page", x)]
    about = [
        used,
        case["files"],
        case["words"],
        case["lean"],
        name,
        new is None,
        [*calls],
        *filter(None, [case["proved"]]),
    ]
    key = sha256(json.dumps(about, sort_keys=True).encode() + (new or b"")).hexdigest()
    if not (said := HEARD.get(key)):
        said = heard(case, name, new, calls)
        with open(o.dir / "trials", "ab", buffering=0) as file:
            file.write(json.dumps([key, case["label"], name, how, said]).encode() + b"\n")
    words = {x[0] for x in said.values()}
    own = said.get("thick.many", "-")[0] == "yes" and re.search(
        THINS_OWN, said.get("thin.one", "---")[2]
    )
    words -= {"yes"} if own and all_but_thick_refuse(said) else set()
    indexes = set(re.findall(r"\bindex (\w{64})", str([x[1] for x in said.values() if x[0] == "yes"])))
    unnamed = any(said.get(y, "-")[0] == "yes" and x not in said[y][2] for x in indexes for y in ("klv", "fv"))
    if {said.get(x, "-")[0] for x in ("fv", "thin.one")} == {"yes"}:
        unnamed |= len({str(sorted(re.findall(r"G \d+, K \d+, E \d+", str(said[x])))) for x in ("fv", "thin.one")}) > 1
    state = (
        "APART"
        if "yes" in words and len(words) > 1
        else (
            "differ"
            if len(words) > 1 or unnamed or len({str(x[1]) for x in said.values() if x[1] is not None}) > 1 + bool(own)
            else "agree"
        )
    )
    same = new and set() < meant(case, name, new) <= meant(case, name, whole)
    if (
        state == "APART"
        and f"--{name}" in GIVEN
        and all(
            {*(x[1] or ())} <= {*(case["said"] or ())} if x[0] == "yes" else same or re.search(FORM, x[2])
            for x in said.values()
        )
    ):
        state = "form"
    if (
        words <= {"no", "none 3", said.get("klv", "-")[0], said.get("fv", "-")[0]} - {"yes"}
        and len(words) > 1
        and (
            name[:2] == "p."
            or len({x[0] for reader, x in said.items() if reader[:4] == "thin"}) < 2
        )
    ):
        state = "short"
    if (
        "yes" in words
        and not how.startswith(("other", "gone"))
        and (name in ("proof", "given/proof") or meant(case, name, new) - meant(case, name, whole))
    ):
        state = "form" if words == {"yes"} and case["label"].endswith(SPARE) else "APART"
    if "yes" in words and name == "seal":
        state = "APART"
    if (
        len({str(re.findall(r"^[^|]*|slot[^|]*", x[2])) for reader, x in said.items() if reader[:2] == "fv"}) > 1
        and state != "APART"
    ):
        state = "differ"
    if how.startswith("other") and name == "proof" and said.get("klv", "-")[0] == "no":  # Only its call pins the IDs.
        rest = {str([*x[:2]]) for reader, x in said.items() if reader[:2] not in ("kl", "fv")}
        state = (
            "form" if len(rest) == 1 and state == "APART" and next(iter(said.values()))[1] != case["said"] else state
        )
    if state != "agree":
        print(
            " ".join(
                [
                    state,
                    str(case["number"]),
                    case["label"],
                    name,
                    how,
                    "\n",
                    *(f"   {x}: {y[0]}: {y[2][:200]}\n" for x, y in said.items()),
                ]
            ),
            end="",
            flush=True,
        )
    return name, state, said


FORM = r"unknown key|bad JSON|is wanted|are wanted|was expected|out of range|has an escape|given twice|: offset \d|that can be read|can't be read|each request needs a receipt|has no request|has no layout|cannot read layout"  # Of a file that another reads as before, or needs not.
SPARE = ": binary", ": folded", ": padding", ": seals"  # These toys send values that nothing weighs.
THINS_OWN = r"bound digests|has another circuit|cannot read p\."  # The other forms read no such file.


def meant(case, name, whole):
    """What the lines of the file say."""
    asked = "prompt reply seed temperature"
    keys = (
        {
            "receipts": "number score receipt bits opening " + asked * ("requests" not in case["files"]),
            "requests": asked,
            "openings": "number opening",
            "committed": "number commitment bits opening",
        }
        .get(name, "")
        .split()
    )
    try:
        return (
            {str([x.get(key) for key in keys]).lower() for x in map(json.loads, whole.splitlines())}
            if keys and not case["words"]
            else set()
        )
    except (ValueError, AttributeError, RecursionError):
        return set()


def all_but_thick_refuse(said):
    return all(x[0] != "yes" for name, x in said.items() if not name.startswith("thick"))


def start():
    global FILES, LANES, PROGRAMS, HEARD
    FILES, LANES, cores = o.dir / "store/files", get_context("fork").Queue(), sorted(os.sched_getaffinity(0))
    for at in range(0, len(cores) - 1, 2):
        LANES.put((cores * 2)[at : at + 4])
    (o.dir / "work").mkdir(exist_ok=True)
    programs = [
        TOOLS["thick"],
        *[PLAIN] * (ROOT / PLAIN).exists(),
        "client/target/release/road",
        "client/road.wasm",
        "client/road.mjs",
        "client/check.mjs",
        "check.py",
        "tests/page.mjs",
        "tests/agree.py",
    ]
    sums, cases = [f"# sha256 {sha256((ROOT / x).read_bytes()).hexdigest()} {x}" for x in programs], gathered()
    sums[:0] = (
        f"# sha256 {sha256(Path(x).read_bytes()).hexdigest()} {Path(x).name}"
        for x in sorted({x[key].split()[0] for x in cases for key in ("lean", "proved") if x[key]})
    )
    (o.dir / "trials").touch()
    PROGRAMS, HEARD = sums[:-1], {
        x[0]: x[-1]
        for x in (json.loads(x) for x in open(o.dir / "trials") if x.endswith("]\n"))
        if "late" not in str([y[0] for y in x[-1].values()])
    }
    return sums, cases


def accepted(results):
    """For each program and kind of call, so many cases that all accept."""
    picked = defaultdict(list)
    for case, _, state, said in results:
        if state == "agree" and next(iter(said.values()))[0] in ("yes", "code 2", "code 5", "code 6"):
            files = case["files"]
            picked[
                files.get("p.thin") or files.get("thick") or files.get("kit/facts") or files.get("home/kit/facts"),
                *sorted({kind_of(x) for x in files}),
                str(case["words"]),
                case["lean"],
            ].append(case)
    return [case for same in picked.values() for case in same[: o.each]]


def tried(jobs):
    global JOBS
    JOBS = jobs
    with get_context("fork").Pool(LANES.qsize()) as pool:
        return [(job[0], *x) for job, x in zip(jobs, pool.map(numbered, range(len(jobs)), 1)) if x]


def numbered(i):
    return trial(*JOBS[i])


def compare():
    sums, cases = start()
    print(*sums, f"{len(cases)} cases", sep="\n", flush=True)
    alike = defaultdict(set)
    for case in cases:
        for name, x in case["files"].items():
            alike[name.split(".")[0] if name.startswith(("head", "names")) else kind_of(name)].add(x)
    results = tried([(x,) for x in cases])
    for case, _, _, said in results:
        case["said"] = next(iter(said.values()))[1]
    jobs = []
    for case in accepted(results):
        alone, kinds = not case["words"] and "p.thin" not in case["files"], Counter(map(kind_of, case["files"]))
        for name, x in case["files"].items():
            if re.search(o.files, f"{case['label']} {name}") and not re.match("thick|words|kit$|(home/)?text/", name):
                others = sorted(
                    alike[name.split(".")[0] if name.startswith(("head", "names")) else kind_of(name)] - {x}
                )
                share = (
                    1
                    if name == "proof" and not alone or name.endswith("seal")
                    else (
                        8
                        if "kit/" in name or alone
                        else 2 if re.search("receipts|requests|openings|committed|replies|asked", name) else 4
                    )
                )
                jobs += [(case, name, i, others) for i in range(-(-o.changes // share // kinds[kind_of(name)]))]
    if re.search(o.ways, "gone"):  # A file that nobody misses isn't read.
        results += (without := tried([(*job[:2], -1) for job in jobs if job[2] == 0 and job[1] != "home/pins"]))
        unread = {
            (case["number"], name)
            for case, name, state, said in without
            if state == "agree"
            and [*next(iter(said.values()))[:2]] in ([x, case["said"]] for x in ("yes", "code 2", "code 5", "code 6"))
        }
        jobs = [job for job in jobs if (job[0]["number"], job[1]) not in unread]
    random.Random(0).shuffle(jobs)
    print(f"{len(jobs)} changes", flush=True)
    results += tried(jobs)
    table, states = defaultdict(Counter), Counter(x[2] for x in results)
    for case, name, state, said in results:
        for reader, (word, *_) in said.items():
            for row in (
                (case["label"], kind_of(name) or "as made", reader),
                ("all", kind_of(name) or "as made", reader),
                ("all", "all", reader),
            ):
                table[row].update(["calls", word if word in ("yes", "no") else "other", state])
    heads = "calls", "yes", "no", "other", "form", "short", "differ", "APART"
    rows = ["\t".join(map(str, [*row, *(count[x] for x in heads)])) for row, count in sorted(table.items())]
    (o.dir / "record.tsv").write_text(
        "\n".join([*sums, f"# seed {o.seed}", "\t".join(["case", "changed", "reader", *heads]), *rows]) + "\n"
    )
    print(*(x for x in rows if x.startswith("all\tall")), sep="\n")
    print(
        f"{len(results)} trials: {states['agree']} agree, {states['form']} differ on a file's form alone, {states['short']} have a no beside no verdict from another program or on a damaged one, {states['differ']} differ, {states['APART']} with a yes beside another verdict, or to a changed proof"
    )
    return 4 if states["APART"] else 1 if states["differ"] else 0


def timed():
    sums, cases = start()
    cores, first = sorted(os.sched_getaffinity(0)), {}
    for case in cases:
        first.setdefault(case["label"], []).append(case)
    print(*sums, "case\treader\tbytes\t1 core\t4\t8", sep="\n")
    for same in first.values():
        for case in same:
            calls, rows = {
                x: call
                for x, (one, call) in readers(case).items()
                if not one and x != "thick.plain"
            }, []
            for reader, call in calls.items() if len(calls) > 1 else ():
                times = []
                for n in [n for n in (1, 4, 8) if n <= len(cores) for _ in range(3)]:
                    with tempfile.TemporaryDirectory(dir=o.dir / "work") as folder:
                        laid(case, Path(folder))
                        began, said = time.time(), call(folder, cores[:n])
                        times.append(time.time() - began)
                    if said[0] != "yes":
                        break
                else:
                    size = sum(
                        (FILES / x).stat().st_size
                        for name, x in case["files"].items()
                        if name.endswith(("proof", ".link")) and name[:5] != "thick"
                    )
                    rows.append(
                        [
                            case["label"],
                            reader.removesuffix(".many"),
                            size,
                            *(f"{statistics.median(times[i:i + 3]):.2f}" for i in range(0, len(times), 3)),
                        ]
                    )
            if rows and len(rows) == len(calls):
                print(*("\t".join(map(str, x)) for x in rows), sep="\n", flush=True)
                break


if __name__ == "__main__":
    if sys.argv[1:2] == ["note"]:
        sys.exit(note(Store(Path(tempfile.gettempdir(), "agree")), sys.argv[2], sys.argv[3:]))
    if sys.argv[2:3] == ["add"]:
        sys.exit(note(Store(Path(sys.argv[1], "store")), "thick", sys.argv[3:]))
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("dir", type=lambda x: Path(x).resolve())
    parser.add_argument("steps", nargs="*", choices=["make", "compare", "time"])
    for name, x in dict(
        only="", skip=SKIP, jobs="", files="", ways="", seed=1, changes=24, each=2, seconds=900
    ).items():
        parser.add_argument(f"--{name}", type=type(x), default=x)
    parser.add_argument("--built", action="store_true")
    o = parser.parse_intermixed_args()
    if not o.built and "make" in (o.steps or ["make"]):  # Ahead of own.py, which fences tests.
        subprocess.run([sys.executable, *"start.py build client verifier cpu wasm".split()], cwd=ROOT, check=True)
    sys.path.insert(0, str(ROOT))
    from own import begun
    from record import tagged

    assert re.fullmatch(r"[\w./-]+", str(begun(o.dir))), "DIR needs a plainer name"
    sys.exit(
        max(
            dict(make=make, compare=compare, time=timed)[step]() or 0 for step in o.steps or ["make", "compare", "time"]
        )
    )
