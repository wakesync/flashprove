# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What the proved function itself answers, and the safeguards' bits. Nothing is proved.

    python3 run/reply.py SITE TEXT [--limit 256] [--raw] [--turn COMMAND]    shows the reply to the text in a file
    python3 run/reply.py SITE ASKED REPLIES [--turn COMMAND]                 answers a verifier's requests (run/request.py) in a new file, which run/prove.py takes

SITE is run/setup.py's, also one without commitments (--ahead, --bare). --raw leaves out the chat form.
On GPUs the exact writer runs, with its limits (writer/README.md). A toy for the plain prover takes the function's Python model, once for each token. The bits come from the prover's own lines, without those of judges; --no-bits leaves them out.
Where that writer doesn't serve long bf16, vLLM writes as for the service. A bare site lacks it (run/write.py lay). Its replies are only near the function's, so they are checked without --exact. A batch has under 30, so they end CONSISTENT at best, unless all are exact; groups pass by the service.
A test of the cards behind vLLM clears them, with --turn in a turn of its own. That command must pass input and output on unchanged. Behind a kill none follows, vLLM may load on for minutes, and its folder in TMPDIR stays. Its silence has no limit. If the test doesn't end well, workers linger, or vLLM fails once it has started, the site halts. Its log is erased, but a failure shows the last lines, which may hold tokens. If prove gets --mark DIR, give it here too, which shuts vLLM out of DIR.
A request with a hand (run/seeds.py) gets its share, which is then spent on it, and is sampled under the seed of both. The same ASKED can run again.
ASKED and REPLIES aren't erased, and SITE/private/written keeps a digest of each request with its reply.
"""

import argparse
import fcntl
import json
import os
import runpy
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from contextlib import suppress
from functools import partial
from pathlib import Path
from threading import Event, Thread

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from functions.ends.gumbel import table
from run import bits, step


def call(name, args, bufs, config):
    """For cpu/prove, around the model: the last call leaves the first request's choice."""
    from functions.ends import model as ends

    if name not in step.LAST:
        return model["call"](name, args, bufs, config)
    if name == "ends_noise":
        logits, low = ends.counted(args, bufs["logits"])
        logits = (logits >> low)[..., : args["vocabulary"]]
    else:
        from functions.exact.ends_model import sums

        rows = args["first"] * args["rows"] + np.arange(args["slots"] * args["rows"])
        logits = sums(bufs, rows, args["used"])[2].reshape(-1, args["slots"], args["rows"], args["used"])
    if "chunks" in config:
        lines, number, _, into, _ = model["tokens_model"].judged(args, config)
        judged = [((card, 0, row), x := lines[number[card, row]], len(x["prompt"]) - 1) for card, row in zip(*np.nonzero(into >= 0))]
    else:
        judged = ends.judged_rows(args, config, len(logits))
    for row, request, t in judged:
        if request is config["request_lines"][0]:
            noise = ends.noise_at(request, t, len(logits[row]), np.array(table(), np.int64))
            Path(os.environ["CHOICE"]).write_text(str((logits[row] + noise).argmax()))


def calls(path):
    """Those that lead to the choices."""
    header, buffers, lines = step.read(path, last=())
    kept, needed = [], set()
    for line in reversed(lines):
        [x.pop("prime", None) for x in (line, line.get("bufs", {}))]
        (reads, writes), name = step.uses(line), line.get("name", "")
        if name in step.LAST:
            line["bufs"] = {key: x for key, x in line["bufs"].items() if key in ("logits", "in", "gain", "factor", "weights")}
            line["writes"], reads = [], {*line["bufs"].values()}
        if name in step.LAST or writes & needed and not name.endswith(("question", "answer")):
            stays = name in ("await", "ints_ones") or line.get("args", {}).get("skip")
            needed = needed - (set() if stays else writes) | reads
            kept.insert(0, line)
    named = sorted({b for line in kept for some in step.uses(line) for b in some})
    return [{key: header[key] for key in ("format", "name", "cards", "toy", "config")}, *map(buffers.get, named), *kept]


def put(path, rows):
    path.write_text("".join(json.dumps(x) + "\n" for x in rows))
    return path


def plainly(work):
    return [*map(partial(one, work, put(work / "calls", calls(room.path))), requests)]


def one(work, program, request):
    reply = []
    env = os.environ | {"CHOICE": str(work / "choice"), "FUNCTION": site["function"], "PROVE_REPLACES": "1"}
    while len(reply) < request["limit"] and not {*reply[-1:]} & chat.controls:
        batch = room.shape.take([request | {"prompt": request["prompt"] + reply, "reply": [0]}], [0] * room.shape.ahead)
        words = [ROOT / "cpu/prove", program, work / "unused", "--weights", private / "weights", "--keep", work]
        words += "--requests", put(work / "requests", batch[0]), "--layout", work / "layout", "--model", __file__
        (work / "choice").unlink(missing_ok=True)
        subprocess.run([*words, "--replay", work, "--test-keys"], env=env, cwd=ROOT, check=True)
        reply.append(int((work / "choice").read_text()))
    return reply


def on_cards(work):
    step.write(room.path, work / "step", 256 << (rooms.most(room.shape) > 2048))
    words = [ROOT / "build/write", work / "step", work / "reply", "--weights", private / "weights"]
    words += "--requests", put(work / "requests", requests), "--ends", put(work / "ends", [sorted(chat.controls)])
    told = json.loads(next((work / "step").open()))["config"]
    if told["longest"] > 8192 and not told.get("by_heads"):  # What fits of short texts leaves no room for a long one.
        words += "--seats", "16"
    carded([*words, "--padding", "skip", *(["--pool", "1"] if site["toy"] else ["--strict"])])
    return [x["reply"] for x in sorted(map(json.loads, (work / "reply").open()), key=lambda x: x["number"])]


def nearly(work):
    """Starts vLLM as run/service.py does. It ends when its input closes, and a test of the cards then clears what it left."""

    def feed(pipe):
        with suppress(BrokenPipeError), pipe:
            for r in requests:
                ended.is_set() or print(json.dumps({key: r[key] for key in ("prompt", "seed", "temperature", "limit")}), file=pipe, flush=True)
            ended.wait()

    def hear(pipe):
        try:
            for x in (json.loads(line) for line in pipe if line[0] == "{"):
                talk.up = True
                said.update({x["seed"]: x["reply"]} if "reply" in x else {})
                len(said) < len(requests) or ended.set()
        finally:
            ended.set()

    said, ended, scratch = {}, Event(), tempfile.mkdtemp()  # for its sockets, which need a short path
    talk = argparse.Namespace(feed=feed, hear=hear, end=ended.set, up=False, killed=False)
    words = ["sh", "-c", 'echo $$ > "$0.id"; exec "$@" 2>> "$0"', log := work / "writer.log", "env", f"TMPDIR={scratch}", "WRITER_BUILD="]
    words += f"WRITER_MARK={o.mark or site.get('mark', MARK)}", sys.executable, f"run/{'toy' if site['toy'] else 'write'}.py", "serve", o.site
    copied = (private / "served/weights").resolve() != Path(site["checkpoint"]).resolve()
    print("vLLM loads, which takes minutes.", file=sys.stderr, flush=True)
    try:
        carded([*words, *["--drops"] * copied], talk)
        len(said) == len(requests) or sys.exit("vLLM has left replies out.")
    except SystemExit:
        log.exists() and print(*log.read_text(errors="replace").splitlines()[-20:], sep="\n", file=sys.stderr)
        raise
    finally:
        unused, free = site["plain"] or not (code := work / "code").read_text(), False  # Without a word there it didn't start.
        try:
            if not (unused or talk.killed):
                code.write_text("")
                with suppress(KeyboardInterrupt):
                    free = not lingers(work / "writer.log.id") if o.turn else busy(room.shape.cards) is False
                carded([ROOT / "build/prove", "--test-cards", "--gpus", str(room.shape.cards)], apart=True)
        finally:
            why = "The GPUs may not be cleared behind vLLM, which build/prove --test-cards does."
            (clear := unused or free and code.read_text().split()[1:] == ["0"]) or halt(why)
            erase.erase(Path(scratch).resolve())
            clear or talk.killed or sys.exit(f"HALTED: {why}")
    return [said[r["seed"]] for r in requests]


def lingers(told):
    """Whether a program of the session that this file names is left after a minute."""

    def found(path):
        with suppress(OSError):
            state, _, _, session = path.read_text().rpartition(")")[2].split()[:4]
            return state != "Z" and session == told.read_text().strip()

    return all(any(map(found, Path("/proc").glob("[0-9]*/stat"))) and not time.sleep(1) for _ in range(60))


def flagged(work, done):
    """For each request the names of its bits that are 1."""
    room = min((x for x in found if all(len(r["prompt"] + r["reply"]) <= rooms.most(x.shape) for r in done)), key=lambda x: x.shape.most)
    if not (lines := bits.cut(room.path)):
        return [[] for _ in done]
    waiting, hits = [{key: r[key] for key in KEYS} | {"was": i} for i, r in enumerate(done)], {}
    prompt = room.shape.ahead and memoryview((private / "weights/safeguard/prompt").read_bytes()).cast("I").tolist()
    words = [put(work / "bits", lines), work / "told", "--weights", private / "weights", "--keep", work / "pass"]
    (work / "pass").mkdir(), (work / "pass/key").write_bytes(os.urandom(32) + b"keyed streams".ljust(72, b"\0"))  # So the cards are wiped.
    words += "--requests", work / "requests", "--layout", work / "layout", "--words", f"{room.path}.words"
    while waiting:
        batch, waiting = room.shape.take(waiting, prompt)
        places = {r["number"]: r.pop("was") for r in batch if "was" in r}
        put(work / "requests", batch), [(work / x).unlink(missing_ok=True) for x in ("told", "layout")]
        if site["plain"]:
            model = ROOT / f"functions/{site['function']}/model.py"
            subprocess.run([ROOT / "cpu/prove", *words, "--model", model, "--replay", work, "--test-keys"], cwd=ROOT, check=True)
        else:
            carded([ROOT / "build/prove", *words, "--strict", "--padding", "skip", *["--packed"] * site.get("packed", False)])
        verdicts = (work / "told").read_bytes()[2:]
        for number, i in places.items():
            hits[i] = [x for k, x in enumerate(room.shape.bits) if verdicts[16 * number + k // 8] >> k % 8 & 1]
    return [*map(hits.get, range(len(done)))]


def halt(why):
    for folder in {private, origin(private)}:
        with suppress(FileExistsError), open(folder / "HALTED", "x") as file:
            print(why, file=file)


def carded(words, talk=None, apart=False):
    """The code comes from behind --turn's command, which a signal may end first. No first signal reaches a program APART, or one whose pipes TALK serves."""
    (told := work / "code").write_text("")
    tells = "sh", "-c", 'trap : INT TERM HUP QUIT; echo $$ > "$0"; "$@"; echo $? >> "$0"', told, *["setsid"] * bool(talk or apart)
    pipes = dict(stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) if talk else dict(stdout=sys.stderr)
    running, stops, name = subprocess.Popen([*o.turn, *tells, *words], cwd=ROOT, **pipes), 0, "vLLM" if talk else words[0]
    if talk:
        Thread(target=talk.feed, args=[running.stdin], daemon=True).start()
        (hearing := Thread(target=talk.hear, args=[running.stdout], daemon=True)).start()
    while stops < 2:
        try:
            with suppress(subprocess.TimeoutExpired):
                running.wait(1)  # Two signals at once can go unheard in a wait without end.
            if running.poll() is None:
                continue
            if len(said := told.read_text().split()) != 1 or not os.path.exists(f"/proc/{said[0]}"):
                break
            time.sleep(0.2)
        except KeyboardInterrupt:
            (stops := stops + 1) < 2 and print(f"It {'ends vLLM' if talk else 'wipes'} first. A second Ctrl-C kills it.", file=sys.stderr, flush=True)
            talk and talk.end()
    shell, *code = [*map(int, told.read_text().split())] or sys.exit(running.kill() or f"{name} didn't start.")
    if not code:
        with suppress(OSError):  # only below the shell that was begun here
            if tells[2].encode() in Path(f"/proc/{shell}/cmdline").read_bytes():
                [(os.killpg if talk else os.kill)(int(x), signal.SIGKILL) for x in Path(f"/proc/{shell}/task/{shell}/children").read_text().split()]
        print("Behind a kill, build/prove --test-cards clears the GPUs.", file=sys.stderr)
    if talk:
        talk.killed = not code
        with suppress(KeyboardInterrupt):
            hearing.join(5)
    code = (code or [137])[0] or 15 * stops
    early = talk and not (talk.up or talk.killed)  # It has begun no request, and the test judges the cards.
    own = () if talk or apart else (2, 5, 8, 9, 10)  # of prover and exact writer
    if code not in (0, 15, 129, 130, 143, *own) and not early:  # These show no fault, and the cards are wiped or unused.
        halt(f"{name} of {private} stopped with code {code}.")
    code and sys.exit(f"{name} ended with code {code}." + " --no-bits leaves this step out." * (code in (5, 8, 9) and code in own))


if __name__ != "__main__":
    sys.path.insert(0, str(home := ROOT / "functions" / os.environ["FUNCTION"]))
    RAW_BF16, HALVED = map((model := runpy.run_path(str(home / "model.py"))).get, ("RAW_BF16", "HALVED"))
else:
    import erase
    from batches import Batches
    from faults import busy
    from own import No, begun, handed, loads, outlast, sheltered
    from run import rooms, seeds
    from run.ask import add
    from run.board import HEX
    from run.prove import KEYS, written
    from run.request import asked
    from run.setup import MARK, origin
    from run.text import Chat

    parser = argparse.ArgumentParser(usage=__doc__)
    for name in "site", "text":
        parser.add_argument(name, type=lambda path: Path(path).resolve())
    parser.add_argument("replies", type=Path, nargs="?")
    parser.add_argument("--limit", type=int, default=256)
    parser.add_argument("--raw", action="store_true")
    parser.add_argument("--no-bits", action="store_true")
    parser.add_argument("--turn", type=shlex.split, default=[])
    parser.add_argument("--mark", type=lambda path: sheltered(path).resolve())
    parser.error = lambda why: parser.exit(3, f"{why}; -h has the options.\n")
    o, _ = parser.parse_args(), os.umask(0o77)
    if not ((private := begun(o.site, new=False) / "private") / "done/programs").exists():
        parser.exit(3, f"{o.site} has no programs yet.\n")
    site, chat = json.loads((private / "site.json").read_text()), Chat(o.site / "text")
    if near := site["function"] == "far" not in step.SERVED:
        site["toy"] or (private / "served/venv").exists() or parser.exit(3, "In long bf16 vLLM writes, which this site lacks: run/write.py lay.\n")
        shutil.which("setsid") or parser.exit(3, "This takes the program setsid (util-linux).\n")
    elif site["function"] not in step.SERVED or not (site["plain"] or (ROOT / "build/write").exists()):
        parser.exit(3, "This takes the exact writer (python3 start.py build writer), and a function that it serves.\n")
    try:
        [fcntl.flock(os.open(x, os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB) for x in (private, *private.glob("keep"))]
    except BlockingIOError:
        parser.exit(3, f"Another call works in {o.site}.\n")
    found = [rooms.Room(name, o.site) for name in site.get("rooms", [""])]
    for room in found:
        room.shape = Batches(rooms.planned(private / "programs" / room.name))
    room = max(found, key=lambda x: x.shape.most)  # All have its function.
    try:
        given = handed(o.text.parent, o.text.name) or b""
        requests = [*map(loads, given.splitlines())] if o.replies else [asked(chat, given.decode().removesuffix("\n"), o.limit, o.raw)]
        for r in requests:
            whole, drawn = type(r) is dict and {"seed": "0" * 64} | r | {"reply": [0]}, type(r) is dict and "hand" in r
            if not (whole and room.shape.pieces(whole) == [whole] and r.keys() == asked(chat, "", 1, True, hand=drawn).keys()):
                raise No("a request is malformed")
            if drawn and not (HEX(str(r["hand"])) and HEX(str(r["mine"])) and r["temperature"] in (0, 256)):
                raise No("a request is malformed")
            if why := chat.refuses(r["prompt"]) or r["temperature"] and not drawn and "a sampled request needs a hand":
                raise No(why)
            if r["stops"] != chat.stops or type(r["limit"]) is not int or r["limit"] not in range(1, chat.most - len(r["prompt"]) + 1):
                raise No("the stops aren't the model's, or the limit is out of range")
        if not requests or o.replies and (o.replies.exists() or not (o.site / "public/ids.json").exists()):
            raise No(f"there is no request, {o.replies} exists, or the site isn't committed")
    except (No, ValueError) as why:
        parser.exit(3, f"Refused: {why}.\n")
    if any((x / "HALTED").exists() for x in (private, origin(private))) or not (site["plain"] or o.turn) and busy(room.shape.cards):
        parser.exit(3, f"{private} or a site that shares its PRF keys has HALTED, or another program uses the GPUs.\n")
    if drawn := [r for r in requests if "hand" in r]:
        if None in (shares := seeds.Shares(o.site).reveal_all(drawn)):
            parser.exit(3, "Refused: a hand is unknown or spent.\n")
        first = next(iter(json.loads((o.site / "public/ids.json").read_text()).values()))
        [r.update(share=x, seed=seeds.seed(first, r, x, r["prompt"])) for r, x in zip(drawn, shares)]
    if near and len({r["seed"] for r in requests}) < len(requests):  # vLLM names replies by it.
        parser.exit(3, "Refused: two requests have one seed.\n")
    (work := private / f"turn.{os.urandom(4).hex()}").mkdir(mode=0o700)
    erase.later(private, 24, work)
    [signal.signal(x, signal.default_int_handler) for x in (*outlast()[1:], signal.SIGQUIT)]
    try:
        replies = [chat.cut(x)[0] for x in (nearly if near else plainly if site["plain"] else on_cards)(work)]
        done = [r | {"reply": x} for r, x in zip(requests, replies, strict=True)]
        hits = [] if o.no_bits else flagged(work, done)
    finally:
        site["plain"] or work.exists() or halt(f"{work} was erased too soon. Look for programs on the GPUs, which build/prove --test-cards clears.")
        erase.erase(work)
    if o.replies:
        add(o.replies, done)
        with open(private / "written", "a") as file:
            print(*map(written, done), sep="\n", file=file)
    print(*[f"Replies in {o.replies}: {len(replies)}"] if o.replies else map(chat.text, replies), sep="\n")
    [print(f"bits of request {i}:", ", ".join(x + ["the key shows no safeguard's"] * (len(room.shape.bits) == 1)) or "none set") for i, x in enumerate(hits, 1)]
    hits and print("Judges aren't asked here.", file=sys.stderr)
    near and print("vLLM wrote, not the proved function." + " Verify without --exact: that ends CONSISTENT at best, unless all replies are exact." * bool(o.replies), file=sys.stderr)
