# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The provider's service: vLLM and the prover take turns on the same GPUs, and each sleeps while the other works.

    python3 run/service.py SITE SPOOL [--batches 8 | ROOM=N,...] [--pace SECONDS | --write SECONDS] [--lengths FILE] [--drain] [--turns N] [--exact] [--seats N] [--no-sleep] [--prover WORDS] [--mark DIR] [--committed DIR] [--twice N] [--halt] [--hours 24] [--go-on]

Asks come into SPOOL/in, from run/door.py or run/ask.py. Replies, proofs and the board's line leave into SPOOL/out once a turn, and without --pace also behind each length key.
With --pace they leave whenever the clock is a multiple of it, with --batches proofs whatever came. So the load doesn't show while turns are on time. A client's wait can still tell the model, also if all its peers use these numbers.
Without it a turn proves only what waits, and vLLM writes until it is done, the batches are full, or --write seconds (120) are over.
--exact takes the slower writer whose replies are the proved function's own (run/exact.py). It loads anew in each turn, so --write is then 1,200 unless given.
Each request's batch and place are drawn in secret, and a filler takes the empty places.
With --no-sleep vLLM stops and starts anew in each turn, and takes up very long replies again. That takes minutes, and is also done if the prover leaves no room for its sleep.
Where requests share slots, all batches have one layout, which suits the lengths in FILE (tokens of prompt and reply, of usual requests). It is public, so a hidden model's peers must share FILE too.
A turn's last two proofs often wait for the next turn (spec/MACHINE.md, section 9). One batch in --twice is proved twice, and --halt halts at any fault and keeps its files.
--committed DIR, closed to others, gets for each batch a file of its name with all numbers' commitments and bits, for check.py --committed. It tells of all texts in the batch, no door serves it, and it is yours to erase. Hand it over only behind the tick, since it lies there ahead of it, and stays if the service is killed. Sites with a judge don't take it.
Asks, replies and proofs are erased --hours after they are done (twice that, if they stay open), by this program or erase.py.
Behind a door for several sites it refuses prompts that belong to a site ahead (SPOOL/in/.floor, by run/door.py).
With length keys (run/rooms.py) --batches N holds for each, and keys that a list leaves out take nothing.
vLLM also sleeps while keys serve that were fitted beside it. It stops for the others, and for a link.
With length keys, --no-cache leaves the file cache alone (run/keeps.py). Else long ones drop from it the weights that they have packed.
A site ends at its share (run/setup.py), in fastest after about 41 links unless it has another. With --go-on it takes at least 256.
It ends behind a turn on Ctrl-C or SIGTERM, after --turns, or with --drain once nothing is open. A second signal gives up the turn's proofs. A new call takes up what was open.
"""

import argparse
import fcntl
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from contextlib import suppress
from itertools import count
from pathlib import Path
from queue import Empty, SimpleQueue
from stat import S_ISREG
from threading import Thread

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import erase
from faults import GRACE, STOPPED, Halt
from own import No, begun, outlast, handed, sheltered
from own import private as closed, loads
from run import board, keeps, seeds
from run.ask import lines
from run.hall import Hall
from run.judge import Judge
from run.rooms import ASLEEP, Room
from run.setup import MARK, SHARES, SHEETS, links_of, uncache
from run.shift import Site, Spent, origin
from run.text import Chat

SILENCE, STEP = 1800, 0.1  # seconds that a writer may say nothing, and vLLM more a token
LEAD = 20, 120  # seconds from the writer's end to the tick, if it sleeps or stops
NAME = "([a-z0-9]{1,24}-)?[0-9a-f]{16}"  # of an ask, behind its account
HALF = r"\.[0-9a-f]{16}"  # what a killed door left
ASKED = {"text", "system", "temperature", "limit", "before", "raw", "booked", "hand", "mine"}
PROVED, SHOWN = ("prompt", "reply", "seed", "temperature", "stops", "turn", "room", "account"), (
    "refused",
    "share",
    "reply",
    "ended",
    "proofs",
    "pending",
)


spare = Counter()


def same_files():
    """Whether vLLM reads the checkpoint itself, as the prover in bf16 does."""
    return (private / "served/weights").resolve() == Path(site["checkpoint"]).resolve()


class Writer:
    running, up, slept = None, False, False
    under, turning = frozenset(), False

    def start(self):
        words = [
            sys.executable,
            f"run/{'exact' if o.exact else 'toy' if site['toy'] else 'write'}.py",
            "serve",
            o.site,
            *["--seats", o.seats] * bool(o.seats),
            *[f"--most={last.most}"] * bool(last.name and (o.exact or not last.long)),
            *["--sleeps"] * ("PROVE_BESIDE" in os.environ),
            *["--drops"] * ((site.get("function") == "far" or last.chunked) and not (o.exact or o.no_cache or same_files())),
        ]
        self.scratch = tempfile.mkdtemp()  # for its sockets, which need a short path
        self.running = subprocess.Popen(
            words,
            cwd=ROOT,
            env=os.environ | {"TMPDIR": self.scratch, "WRITER_MARK": str(o.mark), "WRITER_SHUT": str(o.committed or ""), "WRITER_BUILD": ""},
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=open(work / "writer.log", "a"),
            text=True,
            bufsize=1,
            start_new_session=True,
        )
        self.said, self.busy, self.awake = SimpleQueue(), 0, not o.exact  # That one loads at its first request.
        self.under, self.up = set(), True
        self.since, self.orders = time.time(), SimpleQueue()
        Thread(target=self.feed, args=(self.orders, self.running.stdin), daemon=True).start()
        Thread(
            target=lambda put=self.said.put: [*map(put, map(json.loads, self.running.stdout)), put(None)], daemon=True
        ).start()
        self.seats = self.hear("start")["seats"]

    def hear(self, word=None, seconds=None):
        """Takes in replies until this word comes, or for so long."""
        end = seconds and time.time() + seconds
        while not end or time.time() < end:
            with suppress(Empty):
                r = self.said.get(timeout=min(max(end - time.time(), 0), 10) if end else 10)
                self.since = time.time()
                if not r or "did" in r:
                    return r or sys.exit(f"The writer has stopped, and {work}/writer.log may say why.")
                if "alive" in r:
                    continue
                self.busy -= 1
                self.under.discard(r["seed"])
                (resumed if "begun" in r else written)(open_lines[r.pop("seed")], r)
            if (
                (word or self.busy and self.awake)
                and (quiet := time.time() - self.since) > SILENCE
                and quiet > self.patience()
            ):
                print(why := f"The writer has been silent too long. See {work}/writer.log, and end it.", flush=True)
                (private / f"PROVING.{work.name}").write_text("keep the log")
                self.turning &= word != "sleep"  # It may have hung ahead of that order.
                shift.halt(why)

    def patience(self):
        """vLLM speaks when a reply ends, and the exact writer also every 100 steps."""
        most = max((r["limit"] for r in open_lines.values() if "sent" in r and "reply" not in r), default=0)
        return SILENCE + most * STEP * (not o.exact)

    def send(self, order):
        self.since = self.since if self.busy and type(order) is not str else time.time()
        self.orders.put(order)

    def feed(self, orders, pipe):
        """Beside the service, which a writer that has hung must not hold."""
        with suppress(BrokenPipeError), pipe:
            for order in iter(orders.get, None):
                print(json.dumps(order), file=pipe)

    def stop(self):
        if not self.running:
            return
        self.orders.put(None)
        for kind in signal.SIGTERM, signal.SIGKILL:
            try:
                self.running.wait(None if o.halt else GRACE)
            except subprocess.TimeoutExpired:
                os.killpg(self.running.pid, kind)
        writing = self.awake and not self.turning
        self.said, self.awake, self.up, self.slept = SimpleQueue(), False, False, False
        erase.erase(Path(self.scratch).resolve())
        if self.running.poll() != 0:  # The next start tests and clears the cards.
            shift.untested = True
            (private / f"PROVING.{work.name}").write_text("keep the log")
            if self.under and writing and not stopped:
                with open(private / "failed", "a") as file:
                    file.writelines(json.dumps(board.hashed(x)) + "\n" for x in self.under)
                erase.later(private, 2 * o.hours, private / "failed")
                self.under = set()
            stopped or (private / "HALTED").exists() or shift.mark_halt(
                f"The writer ended badly, and {work}/writer.log may say why."
            )
        return self.running.returncode == 0

    def turn(self, awake, ends=False):
        """With ENDS vLLM leaves the cards, also if it sleeps."""
        if self.up and not (awake or o.exact) and (ends or o.no_sleep):
            self.busy and (self.tell("wake"), self.send("end"), self.hear("end"))
            self.stop() or sys.exit("The writer ended badly.")
        if awake and not self.up:
            shift.pinned()
            self.start()
        self.tell("wake" if awake else "sleep")

    def tell(self, word):
        if self.awake != (awake := word == "wake"):
            shift.pinned()  # ahead of vLLM's pins
            self.slept |= not (awake or o.exact)
            self.turning = True
            self.send(word)
            self.awake, clock[word], self.turning = awake, self.hear(word), False


def clear(for_good=False):
    """A prover wants all memory of the cards."""
    if for_good and os.environ.pop("PROVE_BESIDE", None):
        o.no_sleep = True
        print("The prover has no room beside a sleeping vLLM, which will start anew in each turn.", flush=True)
    writer.turn(False, ends=True)


def halted(_):
    """The door then hands nothing out."""
    (o.spool / "HALTED").touch()


def read(text, floor=0):
    """A line and its prompt, or why it is refused."""
    try:
        match line := loads(text[: max(2**16, 32 * chat.most)]):
            case {"text": str(), "temperature": int(0 | 256), "limit": int(limit), "hand": str(), "mine": str(own)} if (
                limit > 0 and re.fullmatch("[0-9a-f]{64}", own) and line.keys() <= ASKED
                and {list, dict}.isdisjoint(type(line.get(x)) for x in ("raw", "booked"))
            ):
                prompt = chat.of(line)
                short = len(prompt) <= floor and f"prompts of up to {floor:,} tokens go to the site for shorter ones"
                return line, prompt, chat.refuses(prompt) or short
    except (KeyboardInterrupt, SystemExit):
        raise
    except BaseException:  # The tokenizer's failures needn't be of Exception.
        pass
    return {}, None, "the line is malformed, has an unknown field, or its text can't be read"


def admit(full, ahead):
    """Takes up new asks for a second, the oldest first, while the writer or the ask's account has too little to write. Says whether time ran out."""
    found = set()
    for path in plain(o.spool / "in", NAME):
        with suppress(FileNotFoundError):
            found.add((path.lstat().st_mtime_ns, path.name))
    seen.intersection_update(found)
    ready, end = Counter(), time.time() + 1
    for lane, own in unwritten.items():
        ready[lane[0]] += len(own) * free(lane, full, ahead)
    for came, name in sorted(found - seen):
        if account_of(name) not in dict(ahead) and (ready.total() < writer.seats or not ready[account_of(name)]):
            if time.time() > end:
                return True
            seen.add((came, name))
            ready[account_of(name)] += sum(full.isdisjoint(r["span"]) for r in take(came, name))


def free(lane, full, ahead):
    """A full room still takes a few lines of each account, up to one turn's places, so that busy ones can't starve others."""
    return not any(
        (lane[0], room) in ahead or room in full and not spare[room] > spare[lane[0], room] + spare[lane[0], None]
        for room in lane[1]
    )


def measure(full):
    """What each account has waiting in a room or under way, and how many lines it may have in a full one."""
    spare.clear()
    spare.update((r["account"], r["room"]) for r in waiting if r["room"] in full)
    spare.update((open_lines[x]["account"], None) for x in writer.under if x in open_lines)
    for room, places in hall.places().items():
        few = max(places // 8, 1)
        taken = sum(min(n, few) for x, n in spare.items() if type(x) is tuple and x[1] in (room, None))
        spare[room] = few * (taken < places)


def account_of(name):
    return name.rpartition("-")[0]


def take(came, name):
    """Yields the lines to write. What an earlier call handed out stands, and a hand serves no ask that comes again after its erasure."""
    earlier = lines(path) if (path := out / "replies" / name).exists() else None
    if name in asks or earlier is not None and not any(not r or r.get("pending") for r in earlier):
        return
    try:
        if S_ISREG((path := o.spool / "in" / name).lstat().st_mode):
            erase.later(private, 2 * o.hours, path)
        floor = int(handed(o.spool / "in", ".floor") or 0) * (earlier is None)
        found = [read(x, floor) for x in (handed(o.spool / "in", name) or b"").splitlines()]
    except (No, FileNotFoundError, ValueError) as why:
        return print(f"{name} is left out: {why}")
    if earlier is not None and len(earlier) != len(found):
        return print(f"{name} is left out: it isn't the ask that was answered")
    asks[name], given = [], shares.reveal_all(
        [{} if why else line | {"ask": [name, came, i]} for i, (line, _, why) in enumerate(found)]
    )
    for i, ((line, prompt, why), share, was) in enumerate(zip(found, given, earlier or [{}] * len(found), strict=True)):
        asks[name].append(r := was | {"at": (name, i)})
        news["taken"] += [r["at"]] * (earlier is None)
        if was and not was.get("pending"):
            continue
        share = share if was.get("share", share) == share else None  # A reply is proved for the line that it was written for.
        if not (room := not why and share and hall.book(prompt, line["limit"])):
            if earlier is not None and share and not why:  # Its room is left out of this run.
                continue
            drop(
                r,
                "refused" if line else "ill-formed",
                refused=why or (hall.why(prompt, line["limit"]) if share else "the hand is unknown or spent"),
            )
            continue
        r |= {
            "prompt": prompt,
            "seed": seeds.seed([*ids.values()][0], line, share, prompt),
            "temperature": int(line["temperature"]),
            "limit": min(int(line["limit"]), room.most - len(prompt)),
            "secret": share,
            "span": hall.span(prompt, room, "booked" in line),
            "account": account_of(name),
        }
        open_lines[r["seed"]], r["failed"] = r, failed[board.hashed(r["seed"])]
        if was:
            written(r, {"stops": chat.stops})
        elif r["failed"] > 1:
            drop(r, "writer", refused="the writer failed on it")
        else:
            unwritten[r["account"], r["span"]].append(r)
            yield r
    news["asks"].add(name)


def written(r, reply):
    r |= reply | {"share": r["secret"], "proofs": [], "pending": True, "turn": turn}
    news["asks"].add(r["at"][0])
    r["room"] = hall.seat(r)
    drop(r, "unfit") if r["room"] is None else waiting.append({key: r[key] for key in PROVED})


def resumed(r, begun):
    r |= begun
    del r["sent"]
    unwritten[r["account"], r["span"]].appendleft(r)


def close(r, **shown):
    r |= shown
    r.pop("pending", None), open_lines.pop(r.get("seed"), None)
    news["asks"].add(r["at"][0])


def drop(r, why, **shown):
    close(r, **shown)
    news["dropped"].append((*r["at"], why))


def further(r):
    """Seats of the writer's short form hold 1,024 tokens each."""
    return (len(r["prompt"]) + r["limit"]) // 1024 * (not last.long)


def write(end):
    """Accounts take turns. Full rooms wait, and so do accounts that are a turn ahead. Without a pace the time runs from the first thing to hand out.
    An account with lines that were under way at a bad end of the writer writes alone, so a second one blames no other.
    """

    def first():
        if alone and any(open_lines[x]["account"] != alone for x in writer.under):
            return None
        return next((x for x in unwritten if free(x, full, ahead) and alone in (None, x[0])), None)

    while time.time() < (end or float("inf")) and len(full := hall.full(waiting)) < sum(
        map(bool, hall.counts.values())
    ):
        measure(full)
        more = admit(full, ahead := hall.ahead(waiting))
        alone = next((r["account"] for r in open_lines.values() if r["failed"] and "reply" not in r), None)
        if first() or any(
            "reply" not in r and "sent" in r and (o.pace or free((r["account"], r["span"]), set(), ahead))
            for r in open_lines.values()
        ):
            began = time.time()
            o.exact and shift.ready()  # That writer takes the memory that is left.
            writer.turn(True)
            end += (time.time() - began) * bool(end and not o.pace)
        elif not (o.pace or more) and (end or stopped or o.drain):
            break
        shift.ready()
        more_seats = sum(further(open_lines[x]) for x in writer.under if x in open_lines)
        while writer.busy + more_seats < 1.25 * writer.seats and (lane := first()):
            r = (left := unwritten.pop(lane)).popleft()
            writer.send({key: r[key] for key in r.keys() & {"prompt", "seed", "temperature", "limit", "begun"}})
            for x in [x for x in unwritten if x[0] == lane[0]]:
                unwritten[x] = unwritten.pop(x)  # The whole account goes to the end.
            unwritten.update({lane: left} if left else {})
            writer.busy, r["sent"], more_seats = writer.busy + 1, True, more_seats + further(r)
            writer.under.add(r["seed"])
            spare[lane[0], None] += 1
        writer.hear(seconds=1 if writer.busy else 0.2)
        end = end or bool(news["asks"]) * (time.time() + o.write)
    if o.pace:
        time.sleep(max(end - time.time(), 0))


def release(folder, batch, keep, name):
    """Lays out a checked proof, which leaves at the tick."""
    files = {
        f"batches/{name}/{kind}": folder / kind
        for kind in ("proof", "layout", "room", "total")
        if (folder / kind).exists()
    }
    files |= {f"batches/{name}/keep/{path.name}": path for path in links_of(keep)}
    files |= {
        f"batches/{name}/{path.relative_to(folder / 'joined')}": path
        for path in folder.glob("joined/**/*")
        if path.is_file()
    }
    for file, source in files.items():
        (stage / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, stage / file)
    copies[name] = int(keep.suffix[1:] or 0)  # No proof leaves behind a later copy's link.
    released.append((name, batch, {r["number"]: r for r in lines(folder / "receipts")}))


def withdraw():
    """The batches that haven't left never will."""
    for name, *_ in released * bool(o.committed):
        try:
            erase.erase(o.committed / name)
        except OSError as why:
            print(f"{o.committed / name} stays, though its batch is withdrawn: {why.strerror}", flush=True)
    released.clear()


def gather():
    """What leaves at the next tick."""
    given_up, tokens = [x for x in shift.settle() if x[1] != STOPPED], 0  # A new call takes the others up.
    going = [released.pop(0) for _ in released[: max(sum(hall.counts.values()) - len(given_up), 0) if o.pace else None]]
    names = sorted(name for name, *_ in going)
    for r in (open_lines[r["seed"]] for batch, _ in given_up for r in batch if r["seed"] in open_lines):
        drop(r, "withheld")
    for name, batch, receipts in going:
        for r in (r for r in batch if r["seed"] in open_lines):
            tokens += len(r["prompt"]) + len(r["reply"]) - 1
            close(
                open_lines[r["seed"]],
                proofs=[
                    {"batch": name}
                    | {
                        key: x
                        for key, x in receipts[r["number"]].items()
                        if key in ("number", "score", "receipt", "bits", "opening", "judge")
                    }
                ],
            )
    for name in news["asks"]:
        (stage / "replies" / name).write_text(
            "".join(json.dumps({key: r[key] for key in SHOWN if key in r}) + "\n" for r in asks[name])
        )
        if not any(r.get("seed") in open_lines for r in asks[name]):
            del asks[name]
    moves = [
        *(f"batches/{name}" for name in sorted(names, key=copies.pop)),
        *(f"replies/{name}" for name in news["asks"]),
    ]
    told = {"batches": names, "withheld": len(given_up), "taken": news["taken"], "dropped": news["dropped"]}
    news.update(asks=set(), taken=[], dropped=[])
    return moves, told, tokens


def leave(tick=0):
    """A line of the board for what leaves now."""
    global handing
    handing and handing.result()
    moves, told, tokens = gather()
    handing = aside.submit(hand_out, tick or int(time.time()), moves, told)
    done.update(proofs=len(told["batches"]), tokens=tokens)


def hand_out(*plan):
    """The plan is kept, so that a new call can end what a stop broke off."""
    posted = lambda: (out / "board").read_bytes().count(b"\n") if (out / "board").exists() else 0
    if plan:
        board.lay(stage / "plan", json.dumps([posted(), o.pace, *plan]).encode())
    if (stage / "plan").exists():
        [[before, pace, tick, moves, told]] = lines(stage / "plan")
        assert all(map(board.FILE, moves))
        time.sleep(max(tick - time.time(), 0))
        for name in moves:
            if (stage / name).exists():
                for path in stage / name, *(stage / name).rglob("*"):
                    os.utime(path, (tick, tick))  # Dates would tell how long the turn took.
                (stage / name).rename(out / name)
        if posted() == before:
            board.post(out, tick, pace, **told)
        due = {out / name: 1 for name in moves}
        for name in (name[8:] for name in moves if name.startswith("replies/")):
            due |= {
                o.spool / kind / name: 1 + any(map(board.waits, lines(out / "replies" / name)))
                for kind in ("in", "out/replies", "out/marks")
            }
        for times in 1, 2:
            erase.later(private, times * o.hours, *sorted(path for path in due if due[path] == times and path.exists()))
        (stage / "plan").unlink()
    stock()


def plain(folder, form):
    return [
        Path(x) for x in os.scandir(folder) if re.fullmatch(form, x.name, re.A) and x.is_file(follow_symlinks=False)
    ]


def sweep():
    """Also what a killed door left half written."""
    while True:
        try:
            erase.later(
                private,
                1,
                *(
                    path
                    for path in plain(o.spool / "in", r"\.([\w-]+\.)?[0-9a-f]{8,16}")
                    if (x := (path, *erase.same(path))) not in parts and not parts.add(x)
                ),
            )
            erase.due(private)
        except Exception as why:
            print(f"Erasing failed, and is tried again in a minute: {why!r}", flush=True)
        time.sleep(60)


def stock():
    while sum(name[0] != "." for name in os.listdir(o.spool / "hands")) < SHEETS:
        shutil.copyfile(sheet := seeds.hand(o.site, SHARES), stage / "sheet")
        (stage / "sheet").rename(o.spool / "hands" / sheet.name)


if __name__ == "__main__":
    parser, absolute = argparse.ArgumentParser(usage=__doc__), lambda path: Path(path).resolve()
    for name in "site", "spool", "--lengths", "--committed":
        parser.add_argument(name, type=absolute if name[0] == "-" else lambda path: sheltered(path).resolve())
    parser.add_argument("--batches", default="8")
    for name, usual in ("--pace", 0), ("--write", None), ("--twice", 0), ("--turns", 0):
        parser.add_argument(name, type=int, default=usual)
    parser.add_argument("--hours", type=float, default=24)
    for name in "--drain", "--no-sleep", "--go-on":
        parser.add_argument(name, action="store_true")
    parser.add_argument("--exact", action="store_true")
    keeps.words(parser)
    parser.add_argument("--halt", action="store_true")
    parser.add_argument("--seats")
    parser.add_argument("--prover")
    parser.add_argument("--mark", type=lambda path: sheltered(path).resolve())
    o, ending = parser.parse_args(), outlast()
    if o.committed and any(map(o.committed.is_relative_to, (o.site, o.spool))):
        sys.exit("--committed takes a folder apart from SITE and SPOOL.")
    o.committed and (os.path.lexists(o.site / "private/judge") and sys.exit("Sites with a judge take no --committed.") or closed(o.committed))
    o.write = (1200 if o.exact else 120) if o.write is None else o.write
    (begun(o.site, new=False) / "public/ids.json").exists() or sys.exit(f"The setup of {o.site} hasn't ended.")
    begun(o.spool, shared=True), os.umask(0o27)
    public, private, out, stage = o.site / "public", closed(o.site / "private"), o.spool / "out", o.spool / ".stage"
    site, ids, chat = (
        json.loads((private / "site.json").read_text()),
        json.loads((public / "ids.json").read_text()),
        Chat(o.site / "text"),
    )
    o.mark = o.mark or Path(site.get("mark", MARK))
    if o.exact and (site["plain"] or not (ROOT / "build/write").exists()):
        sys.exit("The exact writer needs GPUs (for a toy, --cards) and its build (python3 start.py build writer).")
    try:
        judge = (private / "judge/private").resolve()  # It locks its own.
        for folder in {private.resolve(), origin(private), origin(judge)} - {judge}:
            fcntl.flock(os.open(folder / "keep", os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        sys.exit("Another service runs on this site, or on one that shares its PRF keys.")
    (work := private / f"turn.{os.urandom(4).hex()}").mkdir(mode=0o700)
    for folder in (
        o.spool,
        out,
        *(top / kind for top in (out, closed(stage)) for kind in ("replies", "batches", "marks")),
    ):
        folder.mkdir(mode=0o750, exist_ok=True)
        if (x := folder.lstat()).st_uid != os.geteuid() or x.st_mode & 0o22 or folder.is_symlink():
            sys.exit(f"Only this account may write in {folder}.")
    (named := private / "name").exists() or board.lay(named, os.urandom(16).hex().encode())
    (served := stage / "site").exists() or board.lay(served, json.dumps([ids, named.read_text()]).encode())
    if lines(served) != [[ids, named.read_text()]]:
        sys.exit(f"{o.spool} is another site's spool.")
    for folder in o.spool / "in", o.spool / "hands":
        folder.mkdir(mode=0o770, exist_ok=True)
        folder.is_symlink() and sys.exit(f"{folder} is a link.")

    o.prover and sheltered(shutil.which(shlex.split(o.prover)[0]) or ROOT)
    Room.pins *= not (o.exact or o.no_sleep)
    hall, shares = Hall(
        o.site, o.batches, [*map(int, o.lengths.read_text().split())] if o.lengths else ()
    ), seeds.Shares(o.site)
    any(x.shape.narrow() for x in hall.rooms) and sys.exit("The service takes keys that list all scores. These take run/prove.py.")
    if o.pace and hall.served[0].name:  # Else the model's fit decides whether proofs wait a tick.
        hall.alone = None
    several = not hall.alone
    if (hall.served[1:] or hall.served[0].long) and o.pace and o.batches.isdigit():
        sys.exit("With length keys, --pace needs --batches ROOM=N,...")
    kernel = "writer/far.cu" if hall.served[-1].total else "writer/whole.cu"
    if o.exact and hall.served[-1].long and not (ROOT / kernel).exists():
        sys.exit("The exact writer doesn't serve these lengths.")
    last, o.no_sleep = (
        hall.served[-1],
        bool(o.no_sleep or hall.judged or len(hall.tight) >= (1 if o.pace else len(hall.served))) and not o.exact,
    )  # A judge's prover leaves vLLM no room.
    if hall.tight and not (last.long or o.exact):
        print(
            f"vLLM ends ahead of length keys {sorted(hall.tight)}, which leave it no memory on the cards or the host.",
            flush=True,
        )
    failed = Counter(lines(path) if (path := private / "failed").exists() else ())
    if hall.rooms[0].name:  # Clients then make no asks for rooms that this call leaves out.
        board.lay(public / "shut", " ".join(x.name for x in hall.rooms if not hall.counts[x]).encode())
        (public / "shut").chmod(0o644)
    seen, asks, open_lines, unwritten, waiting, released, stopped = set(), {}, {}, defaultdict(deque), [], [], []
    news, clock, handing, turn, copies = {"asks": set(), "taken": [], "dropped": []}, {}, None, 0, {}
    for number in ending:
        signal.signal(
            number,
            lambda x, _: (
                x == signal.SIGHUP or sys.exit("Stopped twice.")
                if stopped
                else stopped.append(print("This ends behind the turn.", flush=True))
            ),
        )
    Judge.hours = o.hours
    Site.halted, Site.goes_on = halted, o.go_on
    try:
        shift = hall.shift(
            o.site,
            work,
            o.prover and shlex.split(o.prover),
            release,
            o.mark,
            committed=o.committed,
            twice=o.twice,
            strict=o.halt,
        )
        shift.stopped, shift.behind = stopped, lambda: released and not o.pace and leave()
        shift.every *= not (several and o.pace)  # Fixed counts leave nothing owed.
        shift.all_logged()
        shift.untested and shift.test()
        for own in shift, *filter(None, [getattr(shift, "other", None)]):  # the judge too
            try:
                own.copy(renew=False) or own.share()
            except Spent:
                raise own.copy() and sys.exception()  # This erases what is spent, and ends ahead of a new copy.
    except Spent as why:
        (o.spool / "SHUT").touch(), (o.spool / "HALTED").unlink(missing_ok=True)
        shift.stop(), hand_out()
        sys.exit(str(why))
    except Halt as why:
        any((x / "HALTED").exists() for x in (private, origin(private))) and (o.spool / "HALTED").touch()
        sys.exit(str(why))
    [(o.spool / name).unlink(missing_ok=True) for name in ("HALTED", "SHUT")]
    hand_out()
    parts, moved = set(), private / "spool"
    if not moved.exists() or moved.read_text() != f"{o.site} {o.spool}":  # The list of what is due has whole paths.
        erase.later(
            private,
            2 * o.hours,
            *[*{*private.glob("turn.*")} - {work}] * moved.exists(),
            *(path for kind in ("in", "out/replies", "out/marks") for path in plain(o.spool / kind, NAME)),
            *(path for path in (out / "batches").iterdir() if board.HEX(path.name)),
        )
        moved.write_text(f"{o.site} {o.spool}")
    watched = [
        [2 * o.hours, str(x), "[0-9a-f]{64}" if x.name == "batches" else f"{NAME}|{HALF}", x.stat().st_ino]
        for x in (
            o.spool / "in",
            *(top / kind for top in (out, stage) for kind in ("replies", "marks", "batches")),
        )
    ]
    earlier = lines(path)[0] if (path := private / "watched").exists() else ()
    watched += [
        x for x in earlier if os.path.isdir(x[1]) and not Path(x[1]).is_relative_to(o.spool)
    ]  # Earlier spools may still take asks.
    board.lay(path, json.dumps(watched).encode())
    Thread(target=sweep, daemon=True).start()
    aside = ThreadPoolExecutor(1)
    [*map(erase.erase, [*stage.glob("*/*")])]
    if not (o.no_sleep or o.exact or site["toy"]):
        os.environ["PROVE_BESIDE"] = ASLEEP
        asks_size = "--batches", "2", "--gpus", "1", "--memory"  # Rooms have their fits.
        if (
            not last.name
            and subprocess.run(
                [*shift.command("proof", "none", shift.first), *shift.words, *asks_size], capture_output=True
            ).returncode
        ):
            o.no_sleep = os.environ.pop("PROVE_BESIDE")
            print("The prover has no room beside a sleeping vLLM, which will start anew in each turn.", flush=True)
    if site.get("packed") and not (o.exact or o.no_cache):  # Batches read the packed files, and pins want the room.
        uncache(*(x.with_suffix("") for x in private.glob("model/*/*.packed")))
    writer, shift.clear, shift.pins = Writer(), clear, lambda: writer.slept
    try:
        writer.start()
        shift.start()
        for turn in count():
            done = Counter()
            began, more = time.time(), (shift.hold - len(shift.owes()) - len(released)) * bool(o.pace)
            batches, waiting = hall.deal(
                waiting,
                bool(o.pace),
                more,
                [(stage / f"batches/{name}/room").read_text() for name, *_ in released * bool(several)],
            )
            writer.turn(writer.awake and not (batches or shift.owes()))
            shift.prove(batches)
            clock = {"prover": round(time.time() - began, 1)}
            tick = o.pace and int(time.time() + (lead := LEAD[bool(o.no_sleep or o.exact)])) // o.pace * o.pace + o.pace
            write(
                tick - lead
                if o.pace
                else bool(batches or released or shift.lost or shift.owes()) * (time.time() + o.write)
            )
            ends = any(r["room"] in hall.tight for r in waiting) or stopped and not writer.slept  # No pins for nothing.
            writer.turn(writer.awake and not (waiting or o.pace), ends)
            leave(tick)
            rate = lambda seconds: f"{done['tokens'] / max(seconds, 1) / last.shape.cards:,.0f}"
            print(
                f"turn {turn}: {done['proofs']} proofs in {time.time() - began:.0f} s, {rate(time.time() - began)} tokens a second and GPU, {rate(clock['prover'])} while proving; "
                f"replies waiting {len(waiting)}, under way {writer.busy}; {clock}",
                flush=True,
            )
            if stopped or turn + 1 == o.turns or o.drain and not open_lines:
                if (
                    shift.at and shift.owes() and not (stopped or o.pace)
                ):  # A trial lets out what the sleeping prover holds.
                    writer.turn(False)
                    Site.prove(shift)
                if not o.pace and (released or shift.lost):
                    leave()
                open_lines and print(f"{len(open_lines)} lines are left to the next call.", flush=True)
                break
        handing.result()
    except Halt as why:
        handing and handing.result()
        (o.spool / "SHUT").touch() if type(why) is Spent else withdraw()  # The door then takes no asks.
        while released:
            hand_out(int(time.time()) // (o.pace or 1) * (o.pace or 1) + o.pace, *gather()[:2])
        hand_out(int(time.time()), *gather()[:2])
        [*map(erase.erase, [*stage.glob("*/*")])]
        sys.exit(str(why))
    finally:
        shift.stop()
        withdraw()
        writer.stop()
        erase.later(private, o.hours, work, *stage.glob("*/*"))
        with suppress(Halt):
            shift.marked or shift.test()  # This clears what the writer left on the cards.
    shift.marked and sys.exit("HALTED: the writer ended badly, or the cards failed their last test.")
