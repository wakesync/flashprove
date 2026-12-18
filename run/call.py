# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A client's calls at a provider's door (run/door.py). It trusts nothing of the door, and a repeated call goes on where the last one ended.

    python3 run/call.py HOME open URL TOKEN DIGESTS...      once; TOKEN is a file, and the digests, --vouched, --earlier and --no-lean are as for run/ask.py
    python3 run/call.py HOME open URL TOKEN DIGESTS... --next [URL TOKEN] DIGESTS... [--other-weights] [--other-function]    a further site, for longer texts, at this door or another
    python3 run/call.py HOME lean                        takes the verifier's programs and Lean's small files anew, or if open couldn't (run/lean.py accept)
    python3 run/call.py HOME ask TEXTS [ask.py's options]    gets hands, asks and sends
    python3 run/call.py HOME probe                       the same for ask.py's --probe
    python3 run/call.py HOME fetch [--wait SECONDS] [--due LINES]
    python3 run/call.py HOME hand NAME:LINE OUT          lays a checked request for another verifier: check.py VK COMMITMENTS OUT/given --requests OUT/requests --text TEXT (it can name a hidden model, and so can token numbers without it)
    python3 run/call.py HOME check [these options, and check.py's]    fetches and checks, with check.py's exit codes

fetch lays HOME/got/clients/NAME for each ask, holds these to the board, and prints the folders for check.py.
It waits until no line is open. A line is overdue so many lines of the board after it was sent, or else after four full turns.
What is out of order is also laid in the folders, where check.py repeats it. It passes nothing behind a no, until that is mended, or set aside by --close.
With --next each site has a home of its own, HOME/1, HOME/2, and the calls on HOME serve all. A line goes to the first site that holds its prompt and limit. A short prompt stays there, with a lower limit (run/door.py).
Each site is a group by itself, but a client's alarms, failed groups and closed noes count at all sites of a door. Between doors only the first two cross, on a commitment that both trust and client/kits.txt doesn't list. check ends with the worst word (a site at which a client has nothing open counts with the word of its last closed group), ask refuses behind a no or an alarm, and --close closes all groups (a call on HOME/2 serves that site alone).
--earlier names such a HOME, or comes once for each site ("-" for none). --vouched holds for all, if they trust the same weights and function or it is "nobody"; else give it to each site (run/ask.py HOME/K --vouched WHO). ask and check refuse if only some sites on one commitment say "nobody". A repeated open takes the same words.
hand shows its receiver this line's texts, seed, score and bits, and no other line. Which line is handed, where prompt ends and reply begins, the limit and any stops are the hander's word, so picked lines say nothing of a group. A sampled reply gets its score and no pass, since the seed is taken as given.
A signal to the whole process group (a lost terminal, a timeout) reaches check.py twice, since check sends it on, and can leave a folder work.* in
~/.cache/proved-inference, as a check that is killed outright does. Erase it.
Exit codes: 0 in order, 1 a no, 2 something is open or out of order (which accuses nobody), 3 the door gave no answer, or the call is at fault.
"""

import os
import sys

if __name__ == "__main__" and not sys.flags.isolated:  # No module comes from the caller's folders.
    os.execv(sys.executable, [sys.executable, "-I", *sys.argv])
if __name__ == "__main__":  # Python's own code 1 would read as a no.
    lacks = "This runs isolated, so its packages must lie in a venv or the system, not in the user's folder.\n"
    sys.excepthook = lambda *why: os._exit(sys.__excepthook__(*why) or sys.stderr.write(lacks * (why[0] is ModuleNotFoundError)) * 0 or 3)
import argparse
import fcntl
import json
import pwd
import re
import shutil
import signal
import subprocess
import tempfile
import time
from collections import Counter
from http.client import HTTPConnection, HTTPException, HTTPSConnection
from itertools import pairwise, zip_longest
from importlib import import_module
from pathlib import Path
from urllib.parse import urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from check import CACHE, largest, locked
from own import STATE, No, begun, fence, loads, outlast, private, sheltered
from record import tagged
from run import ask, board, rooms
from run.ask import STAYS, backer, sites
from run.board import FILE, HEX, parsed, unguarded

ASK = sys.executable, "-I", Path(__file__).with_name("ask.py")
CHECK = sys.executable, "-I", Path(__file__).resolve().parents[1] / "check.py"
WORST = 1, 4, 3, 2, 5, 6, 0  # as in client/src/road
CODES = {
    400: "malformed",
    401: "the token is unknown at this site",
    409: "the name is used",
    413: "too large",
    429: "over the account's caps",
    503: "try later",
}


class Down(Exception):
    pass


def known(link):
    """Without TLS the token goes only to a program of this account, or of the one that the address names."""
    link.connect()
    ends = r":%04X \w+:(?:0000|%04X) \w+ \S+ \S+ \w+ +(\d+) +\d+ [1-9]" % (
        link.port,
        link.sock.getsockname()[1],
    )  # who listens, or has taken the call
    found = {*re.findall(ends, (held(Path("/proc/net/tcp")) + held(Path("/proc/net/tcp6"))).decode())}
    if found != (
        {str(x.pw_uid) for x in pwd.getpwall() if x.pw_name == url.username} or {url.username or str(os.geteuid())}
    ):
        raise Down("another account listens there; if it is the door's, open http://ACCOUNT@127.0.0.1:PORT")


def call(path, body=None, most=2**26):
    """None if the door has no such file. No redirect is followed."""
    link, end, parts = (
        (HTTPSConnection if url.scheme == "https" else HTTPConnection)(url.hostname, url.port, timeout=60),
        time.monotonic() + 1800,
        [],
    )
    try:
        url.scheme == "https" or known(link)
        link.request(
            "GET" if body is None else "PUT",
            f"{url.path.rstrip('/')}/{path}",
            body,
            {"Authorization": "Bearer " + token},
        )
        if (said := link.getresponse()).status == 404:
            return None
        if said.status != 200 or said.length is None or said.length > most:
            raise Down(
                f"{path}: "
                + CODES.get(
                    said.status, f"over {most:,} bytes" if said.status == 200 and said.length else "no proper answer"
                )
            )
        while said.length:
            if not (part := said.read1(2**20)) or time.monotonic() > end:
                raise TimeoutError
            parts.append(part)
        return b"".join(parts)
    except (OSError, HTTPException) as why:
        raise Down(f"{path}: {type(why).__name__}")
    finally:
        link.close()


def lay(path, data):
    if len(data) > 2**20 and shutil.disk_usage(work).free < 2**31 + len(data):
        raise Down(f"The disk has too little room for {path.name}.")
    board.lay(path, data)


def held(path):
    return path.read_bytes() if path.is_file() else b""


def door(address, secret):
    global url, token
    url, token = urlsplit(address), secret
    if (
        not HEX(token)
        or url.scheme != "https"
        and (url.scheme, url.hostname) != ("http", "127.0.0.1")
        or not url.hostname
        or url.port == 0
    ):
        raise ValueError("A token has 64 hex digits, and the address begins with https, or is http://127.0.0.1.")


def enter(home):
    global got
    o.home, got = home, home / "got"
    door(*(home / "door").read_text().split())


def long():
    """Rooms have larger files (run/rooms.py)."""
    return b'"rooms"' in (o.home / "kit/facts").read_bytes()


def folder(path, into):
    """All files that the door lists, or nothing."""
    if not into.exists():
        names, room, each = parsed(call(path, most=2**16) or ""), *(
            (2**31, 2**30) if o.act == "open" else (2**30, largest(o.home / "kit"))
        )
        if (
            type(names) is not list
            or ("proof" not in names if o.act != "open" else not names)
            or not all(
                type(x) is str
                and FILE(x)
                and not {*map(str, Path(x).parents)} & {*map(str, names)}
                and token not in x
                for x in names
            )
        ):
            return False
        names = [
            x
            for x in names
            if not (o.act == "open" and x.split("/")[0] == "lean")
        ]  # These come at need.
        if shutil.disk_usage(work).free < 2**31:
            raise Down("the disk has less than 2 GiB left")
        into.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        judge = {x.name.rpartition("judge-")[2][:-6] for x in o.home.glob("kit/*judge-*.facts")}  # run/judge.py
        with tempfile.TemporaryDirectory(dir=work) as part:
            for name in names:
                if shutil.disk_usage(part).free < 2**31 + min(room, each):
                    raise Down("the disk is nearly full")
                if (content := call(f"{path}/{name}", most=min(room, each))) is None:
                    return False
                lay(Path(part, "x", name), content)
                room -= len(content)
            for own, new in (
                (own, Path(part, "x", x, "keep", own.name[6:])) for x in judge for own in o.home.glob("keep/judge.*")
            ):
                new.exists() or new.parent.mkdir(parents=True, exist_ok=True) or os.link(own, new)
            os.rename(Path(part, "x"), into)
    return True


def offered(lean=True):
    return ask.offered(o.home, lambda name: call(f"public/{name}", most=2**28), lean)


def copy():
    text, sums = held(o.home / "board"), held(o.home / "board.sums").decode()
    if sums and tagged(text) not in sums:
        raise ValueError("Your own copy of the board has changed.")
    return text


def lines():
    """The own copy of the board only grows."""
    old = text = copy()
    while len(text) - len(old) < 2**28 and (more := call(f"board/{len(text)}", most=2**22)):
        if not re.search(rb'"dropped": "\w{64}"}\n$', more) or more in text:
            raise Down("this is no board")
        text += more
    if shutil.disk_usage(o.home).free < 2**31 + len(text):
        raise Down("The disk has too little room for the board.")
    found = board.read(text)
    since = len(old.splitlines()) if old else len(found)
    lay(
        o.home / "late",
        held(o.home / "late") + "".join(x + "\n" for x in board.uneven(found, since, time.time())).encode(),
    )
    gaps = "".join(f"{y['turn']}\n" for x, y in pairwise(found[max(since - 1, 0) :]) if board.skips(x, y))
    gaps and print("These turns left out ticks, as at a link:", *gaps.split(), file=sys.stderr)
    lay(o.home / "board.sums", f"{tagged(old)} {tagged(text)}".encode())
    lay(o.home / "board", text)
    return found


def hands(home, wanted):
    """So an ask that the account may not send isn't made."""
    enter(home)
    lay(
        o.home / "hands",
        "\n".join(filter(HEX, (call(f"hands/{wanted}") or b"").decode(errors="replace").split())).encode() + b"\n",
    )
    most, shut = call("most", most=16) or b"", o.words and call("public/shut", most=2**10) or b""
    used.append(home)
    return most.isdigit() and int(most), re.findall(r"[\w-]+", shut.decode(errors="replace"))


def send(turn):
    good = True
    for path in sorted((o.home / "inbox").glob("[!.]*")):
        if not (sent := o.home / "sent" / path.name).exists():
            try:
                if call("asks/" + path.name, body := path.read_bytes()) != (ticket := board.ticket(body)).encode():
                    raise Down(f"{path.name}: the ticket is wrong")
                lay(sent, json.dumps([ticket, len(body.splitlines()), turn]).encode())
            except Down as why:
                good = print("Not sent:", why, file=sys.stderr)
    return bool(good)


def heard(line):
    """As it reads once it is laid, or None."""
    flat = line.count(b"[") + line.count(b"{") < 2**12  # Parsers differ on deep ones.
    return parsed(json.dumps(parsed(line)).replace(token, "TOKEN")) if flat else None


def kept(old, new):
    """A reply that has come stays, so does a refusal, and a proof gives way only to another."""
    if type(old) is dict and "reply" in old:
        newer = type(new) is dict and "reply" in new and (new.get("proofs") or not old.get("proofs"))
        return new | {key: old.get(key) for key in ("share", "reply")} if newer else old
    if type(old) is dict and old and old.get("pending") is not True:
        return old
    if type(new) is dict and new.keys() & {"refused", "reply"} == {"refused"}:
        return {"refused": new["refused"]}
    return {} if new is None else new


def judged(batch, answers):
    """Lays the judge's receipts of all lines in this batch."""
    for x in (x for answer in answers if not board.waits(answer) for x in answer.get("proofs") or ()):
        if x["batch"] == batch.name and type(own := x.get("judge")) is dict:
            for path in (at / "receipts" for at in batch.glob("*/*/") if at.name == str(own.get("at"))):
                (line := json.dumps(own).encode() + b"\n") in held(path) or lay(path, line + held(path))


def state(answer, i, taken, dropped, late, place, answers):
    if board.waits(answer):
        return ("overdue" if late else "waiting") + ", not under a root" * (i not in taken)
    match answer:
        case {"proofs": [_, *_] as proofs}:
            for name in (x["batch"] for x in proofs):
                if not (mine := place / "batches" / name).exists():
                    if not folder("batches/" + name, got / "batches" / name):
                        return "files missing"
                    if shutil.disk_usage(work).free < 2**31:
                        raise Down("the disk is nearly full")
                    shutil.copytree(got / "batches" / name, part := work / name, copy_function=os.link)
                    judged(part, answers)
                    part.rename(mine)
            return "here"
    return "dropped" if i in dropped else "dropped, but not on the board"


def replies(place, answers):
    """A proof is due until its files are here."""
    due = (
        lambda x: type(x) is dict
        and type(x.get("proofs")) is list
        and not all((place / "batches" / y["batch"]).exists() for y in x["proofs"])
    )
    lay(
        place / "replies",
        "".join(json.dumps(x | {"pending": True} if due(x) else x) + "\n" for x in answers)
        .replace(token, "TOKEN")
        .encode(),
    )


def asks():
    """Those of the open group."""
    names, closed = [x.suffix[1:] for x in sorted(o.home.glob("asked/[!.]*"))], {x.split()[0] for x in noted("closed")}
    return [
        x
        for x in names[max([i for i, x in enumerate(names, 1) if x in closed], default=0) :]
        if (o.home / "inbox" / x).exists()
    ]


def fetch(found):
    known, good = {x for line in found for x in line["batches"]}, send(len(found))
    for sent in filter(Path.exists, map((o.home / "sent").joinpath, asks())):
        if not (done := o.home / "done" / sent.name).exists():
            (ticket, count, turn), place = json.loads(sent.read_text()), got / "clients" / sent.name
            (place / "batches").mkdir(mode=0o700, parents=True, exist_ok=True)
            old, new = (
                held(place / "replies"),
                call("replies/" + sent.name, most=count * 2 ** (23 if long() else 18)) or b"",
            )
            answers = [*map(kept, *(([*map(read, x.splitlines())] + [{}] * count)[:count] for read, x in ((parsed, old), (heard, new))))]
            taken, dropped, marks = board.marked(
                found, ticket, held(place / "marks") + (call("marks/" + sent.name, most=count * 2**13) or b"")
            )
            for x in answers:  # A proof counts once its batch is on the board.
                if (
                    type(x) is dict
                    and x.get("proofs")
                    and not (
                        type(x["proofs"]) is list
                        and all(
                            type(y) is dict and type(y.get("batch")) is str and y["batch"] in known for y in x["proofs"]
                        )
                    )
                ):
                    x |= {"proofs": [], "pending": True}
            for i in dropped & {i for i, x in enumerate(answers) if board.waits(x)}:
                answers[i] = (
                    answers[i] | {"pending": False}
                    if type(answers[i]) is dict and "reply" in answers[i]
                    else {"refused": "dropped"}
                )
            for batch in place.glob("batches/*/"):
                judged(batch, answers)
            replies(place, answers)
            lay(place / "marks", marks)
            states = Counter(
                state(x, i, taken, dropped, len(found) - turn > o.due, place, answers) for i, x in enumerate(answers)
            )
            replies(place, answers)
            said[place] = dict(states)
            if states.keys() <= {"here", "dropped"}:
                lay(done, b"")
            good &= done.exists()
    return good


def noted(kind):
    return {*re.findall(f"^{kind} (.+)$", held(o.home / "notes").decode(), re.M)}


def unjudged(late, notes):
    """The open asks. A client's dropped lines count by themselves."""
    places, heard = [got / "clients" / x for x in asks()], noted("heard")
    for x in places:
        (x / "replies").exists() or lay(x / "replies", b"{}\n" * held(o.home / "inbox" / x.name).count(b"\n"))
        late and x == places[-1] and lay(x / "late", held(x / "late") + late)  # This stays.
        why = [
            y
            for y in dict.fromkeys(notes * (x == places[-1]) + held(x / "late").decode().splitlines())
            if f"{x.name} {tagged(y.encode())}" not in heard
        ]
        lay(x / "told", "\n".join(why).encode()) if why else (x / "told").unlink(missing_ok=True)
    return places


def failed(why):
    """A no stays, and a client's lines count without an answer too."""
    false = str(why).startswith("the board's ")
    if false:
        with open(o.home / "notes", "a", opener=lambda *x: os.open(*x, 0o600)) as file:
            print("false board", file=file)
    if o.act == "fetch":
        print(*(places := unjudged(b"", [ascii(str(why))])), sep="\n")
        for path in (x / "halt" for x in places * false):
            lay(path, held(path) + f"NO: {why}\n".encode())


def hand(line, out):
    name, _, at = line.partition(":")
    found = sorted(y for x in homes for y in x.glob(f"checked/{name}.*") if HEX(name * 4))
    r = dict(enumerate(ask.lines(found[-1]) if found else (), 1)).get(at.isdecimal() and int(at), {})
    if r.get("state") != "yes" or r.get("cut") or r.keys() & {"pieces", "probe", "by"} or out.exists():
        raise ValueError("This takes NAME:LINE of a whole request with a yes from this home's check, neither cut nor a probe, and a new folder.")
    place = (home := found[-1].parents[1]) / "got/clients" / name
    [x] = (now := ask.lines(place / "replies")[int(at) - 1])["proofs"]
    seats = {y["at"] for y in r.get("told", ())} - {f"batch {x['batch']}, request {x['number']}"}
    if (now["reply"], x["score"], [f"batch {x['batch']}"]) != (r["reply"], r.get("score"), r["batches"]) or seats:
        raise ValueError("A later fetch has changed this line, or the check didn't count its score.")
    fence(begun(out), shared=())
    own = lambda x: {key: x[key] for key in ("number", "score", "receipt", "bits", "opening")}
    batch, k = place / "batches" / x["batch"], int(x.get("judge", {}).get("at", -1))
    once = r"keep/((weights|safeguard|root|twin)\.(proof|names|link)|twin\.receipt)"
    for top, names in (home, once), (batch, rf"proof|layout|room|total|(\w+/)?{once}|\w+/(pairs|batches|{k}/proof)"):
        for path in (y for y in top.glob("**/*") if re.fullmatch(names, str(y.relative_to(top)), re.A)):
            board.lay(out / "given" / path.relative_to(top), path.read_bytes())
    [ask.add(path.with_name("receipts"), [own(x["judge"])]) for path in out.glob("given/*/*/proof")]
    ask.add(out / "given/receipts", [own(x)])
    (home / "proved").exists() and import_module("proved.door").lay(out / "given", map(Path.read_bytes, home.glob("proved/*/*")), 0)
    ask.add(out / "requests", [{key: r[key] for key in ("prompt", "reply", "seed", "temperature", "limit")}])
    [os.utime(y, (0, 0)) for y in out.glob("**/*")]


def main():
    if o.act == "lean":
        return 2 * (not offered())
    if o.act in ("ask", "probe"):
        if waits := [str(x) for at in homes for x in at.glob("inbox/[!.]*") if not (at / "sent" / x.name).exists()]:
            return (
                print(
                    "Nothing is asked, since this waits:",
                    *waits,
                    "\nfetch sends it. To withdraw it erase the file; its lines then count as missing.",
                    file=sys.stderr,
                )
                or 2
            )
        share()
        behind = [x for x in homes[1:] and homes if re.search("|".join(f"^({y})$" for y in STAYS.values()), held(x / "notes").decode(), re.M)]
        if behind and o.act == "ask":
            words = "Nothing is asked, since a no or an alarm is noted in", *behind, "\nA call on one site's home still asks there."
            return print(*words, file=sys.stderr) or 2
        if why := ask.main([str(top), *(o.words or ["--probe"]), "inbox", *rest], hands):
            return print(why, file=sys.stderr) or 2
        return 2 * (not all([enter(home) or send(len(lines())) for home in used]))
    end, given, o.due, found = time.monotonic() + o.wait, o.due, o.due or 0, lines()
    if given is None:  # Four turns. Without a pace each room adds a line.
        o.due = 4 + 4 * len(rooms.of_home(o.home)) * (not (found and found[-1]["pace"]))
    while not (good := fetch(found)) and time.monotonic() < end:
        size = (o.home / "board").stat().st_size
        fcntl.flock(lock, fcntl.LOCK_UN)
        while time.sleep(2) or time.monotonic() < end and not call(f"board/{size}", most=2**22):
            pass
        fcntl.flock(lock, fcntl.LOCK_EX)
        found = lines()
    late = held(o.home / "late")
    for place, states in said.items():
        print(place.name, ascii(states), file=sys.stderr)
    sys.stderr.writelines(f"{x}\n" for x in dict.fromkeys(late.decode().splitlines()))
    print(*(places := unjudged(late, [])), sep="\n", flush=True)
    places and lay(o.home / "late", b"")
    halts = b"".join(b"\n" + held(x / "halt") for x in places)
    return 1 if b"\nNO: " in halts else 0 if good and not (late or halts.strip()) else 2


def trusted(home):
    """The commitment, and whether the home says that nobody vouched for it."""
    pins = json.loads(held(home / "pins"))
    return pins.get("weights") or pins["root"], backer(pins) == "nobody"


def share():
    """What one site's home found counts in all behind its door, which one provider keeps. A listed commitment may be any provider's."""
    if not homes[1:]:
        return
    locks, found, listed = [locked(home) for home in homes], {}, CHECK[2].with_name("client").joinpath("kits.txt").read_text()
    for home in homes:
        found[home] = {*re.findall("^failed [0-9a-f]{64} [0-9a-f]{64}$", own := held(home / "notes").decode(), re.M)}
        found[home] |= {x for x, words in STAYS.items() if re.search(f"^({words})$", own, re.M)}
    for home in homes:
        new = set()
        for other, some in found.items():
            if held(home / "door").split()[1] == held(other / "door").split()[1]:
                new |= some
            elif trusted(home)[0] == trusted(other)[0] not in listed.split():
                new |= some - {"false board"}
        with open(home / "notes", "a", opener=lambda at, how: os.open(at, how | os.O_NOFOLLOW, 0o600)) as file:
            file.writelines(f"\n{x}\n" for x in sorted(new - {*held(home / "notes").decode().split("\n")}))
    [*map(os.close, locks)]


def digests(words):
    return all(HEX(x) if i != 1 else re.fullmatch(ask.GUARDS, x, re.A) for i, x in enumerate(words))


def opened():
    """A repeated call opens the sites that are missing."""
    first = o.words[0].rstrip("/")
    more = (x if "://" in x[0] else [f"{first}/{k}", o.words[1], *x] for k, x in enumerate(o.next, 2))
    given = [[first, *o.words[1:]], *more]
    pins, earlier = [x[2:] for x in given], [y for x in o.earlier for y in sites(x)]
    if len(earlier) > len(pins) or len(pins) > 9 or len({*map(len, pins)}) > 1 or not all(map(digests, pins)):
        raise ValueError("Each of up to nine sites takes as many digests, of 64 hex digits, and one earlier home at most.")
    apart = [given[0], *(x for x in o.next if "://" in x[0])]
    if any(re.search("/[2-9]/*$", x[0]) for x in apart[1:]) or o.next[len(o.next) - len(apart) + 1 :] != apart[1:]:
        raise ValueError("A further door takes its own address, without a site's number, behind the first door's sites.")
    if len({Path(x[1]).read_text().strip() for x in apart}) < len(apart):
        raise ValueError("Each door has a token of its own.")
    if len({x[0] for x in pins}) > 1 and not o.other_weights:
        raise ValueError("These sites have other weights. If you mean that, add --other-weights.")
    vouched = [y for x, y in zip(rest, rest[1:]) if x == "--vouched"] + [x[10:] for x in rest if x[:10] == "--vouched="]
    if (len({x[0] for x in pins}) > 1 or o.other_function) and {*vouched} - {"nobody"}:  # A voucher for one says nothing of the other.
        raise ValueError("These sites have other weights or functions, so give --vouched to each site: run/ask.py HOME/K --vouched WHO.")
    if any((o.home / x).exists() for x in ("sites", "pins")):
        raise ValueError("HOME must be new.")
    fence(begun(o.home), private(STATE), shared=())
    same = json.dumps([rest, [str(x.absolute()) for x in earlier]]).encode()
    if any(o.home.glob("?/door")) and held(o.home / "words") != same:  # A site that is open wouldn't get them.
        raise ValueError(f"{o.home} was begun with other words. Repeat those, or take a new HOME.")
    lay(o.home / "words", same)
    words = ["--vouched", "nobody"] * any(backer(parsed(held(x / "pins")) or {}) == "nobody" for x in earlier)
    for k, (own, old) in enumerate(zip_longest(pins, earlier, fillvalue=Path("-")), 1):
        (address, secret), home = given[k - 1][:2], o.home / str(k)
        if not (home / "door").exists():
            more = *words, *rest, *["--earlier", old] * (str(old) != "-")
            if code := subprocess.run(
                [sys.executable, "-I", __file__, home, "open", address, secret, *own, *more]
            ).returncode:
                return print(f"Site {k} isn't open. The same call goes on there.", file=sys.stderr) or code
        told, found = (address, Path(secret).read_text().strip(), own[0], ask.guards(own[1]), *own[2:]), json.loads(held(home / "pins"))
        model, guards = ask.typed(found)
        if (*(home / "door").read_text().split(), model, ask.guards(guards), found["kit"], found["text"]) != told:
            raise ValueError(f"{home} was opened with other words.")
    if len({rooms.variant(x) for x in o.home.glob("?/kit")}) > 1 and not o.other_function:
        [ask.vouch(x.parent, "nobody") for x in o.home.glob("?/pins") if vouched]
        raise ValueError("These sites have other functions. If you mean that, add --other-function" + ", in a new HOME" * bool(vouched) + ".")
    most = [loads(x.read_text())["most"] for x in sorted(o.home.glob("?/text/chat.json"))]
    if any(x >= y for x, y in pairwise(most)):
        raise ValueError(f"Each site must take longer texts than the one ahead, but they take {most} tokens.")
    kinds = {
        "safeguards": lambda x: ask.typed(json.loads(held(x / "pins")))[1],
        "constraints": lambda x: held(x / "kit/constraints"),
        "function": lambda x: (rooms.rules(x / "kit"), held(x / "kit/model"), held(x / "kit/prove")),
        "tokens": lambda x: (held(x / ask.TEXT[0]), held(x / ask.TEXT[2]), (parsed(held(x / ask.TEXT[1])) or {}) | {"most": 0}),
    }
    for k in range(2, len(pins) + 1):
        other = [x for x, of in kinds.items() if of(o.home / "1") != of(o.home / str(k))]
        over = f"of over {rooms.floor(most[k - 2]):,} tokens" if most else "over the floor of the site ahead"
        other and print(f"Site {k} differs from site 1 in:", *other, file=sys.stderr)
        print(f"Prompts {over} can go to site {k}, and then meet its safeguards alone.", file=sys.stderr)
    lay(o.home / "sites", " ".join(str(k + 1) for k in range(len(pins))).encode())
    warn(sites(o.home))


def warn(homes):
    """By the verifier keys, and not by the door's word."""
    own = lambda home: [json.loads(x.read_text()) for x in home.glob("kit/*facts") if "judge-" not in x.name]
    kinds = lambda home: {name for x in own(home) for key, name in (("ahead", "classifier"), ("judges", "judge")) if x.get(key)}
    [print(x, flush=True) for x in unguarded([*map(kinds, homes)])]


def step(*words, shown=False):
    """Its exit code and lines. All but the last may be shown at once."""
    said = []
    with subprocess.Popen([*map(str, words)], stdout=subprocess.PIPE, text=True, errors="replace") as running:
        steps.append(running)
        stopped and running.terminate()
        for line in running.stdout:
            shown and said and print(said[-1], flush=True)
            said.append(line.rstrip("\n"))
    return (running.returncode, said) if running.returncode in WORST else (3, [])


def unsent():
    """Asks in the inbox that no call has sent, also those of a closed group."""
    return [x for x in o.home.glob("inbox/[!.]*") if not (o.home / "sent" / x.name).exists()]


def each():
    """Calls home by home, and checks if wanted. A site at which a client has nothing open counts with its last closed group."""
    end = time.monotonic() + o.wait
    for number in outlast():  # The step ends in order. Ctrl-C reaches it by itself.
        signal.signal(number, lambda x, _: stopped.append(x == signal.SIGINT or steps and steps[-1].send_signal(x)))
    act, idle, last_words = "fetch" if o.act == "check" else o.act, set(), {}
    act *= not (once := any(x.startswith("--o") for x in rest))
    lean = {x[7:] for x in o.passed if x[:7] == "--lean="} - {"needed", "off"}
    fence(top, private(CACHE), *lean, shared=())
    share()
    for o.home in homes:
        code, places = 0, []
        if not once and (not homes[1:] or act != "fetch" or asks() or unsent()):
            words = "--wait", max(int(end - time.monotonic() + 0.5), 0), *["--due", o.due] * (o.due is not None)
            code, places = step(sys.executable, "-I", __file__, o.home, act, *words)
            places = [*filter(None, places)]
        if o.act != "check":
            ends[o.home] = code, places and print(*places, sep="\n", flush=True)
        elif stopped or code in (1, 3) and not places:
            ends[o.home] = (1, "NO: by the board") if code == 1 else (3, "NO VERDICT: nothing was fetched")
        elif homes[1:] and not (code or once or places or any(o.home.glob("asked/[!.]*"))):
            ends[o.home] = 3, "NO VERDICT: nothing is asked"
            idle.add(o.home)
        else:
            homes[1:] and print(f"== site {o.home.name}", flush=True)
            code, said = step(*CHECK, o.home, *places, *o.passed, *rest, shown=True)
            ends[o.home] = code, (last := said[-1] if said else "NO VERDICT: check.py was ended")
            closed = re.findall("^closed [^ ]+ (.+)$", held(o.home / "notes").decode(), re.M)
            if code == 3 and not places and last.startswith("NO VERDICT: no ask is open"):
                word = (closed or ["NOT PASSED"])[-1]
                if word == "PASSED":
                    idle.add(o.home)
                else:
                    last_words[o.home] = 6 if word.startswith("CONSISTENT") else 2, f"{word} (its last group, which is closed)"
            homes[1:] and print(f"site {o.home.name}: {last}", flush=True)
        share()
        if stopped:
            raise Down("stopped")
    if ends.keys() - idle - last_words.keys():  # Else nothing is open at all.
        ends.update(last_words)
    return worst(idle)


def worst(idle):
    code, last = min((ends[x] for x in ends.keys() - idle or ends), key=lambda x: WORST.index(x[0]))
    if o.act == "check":
        told = "; ".join(f"site {home.name}: {x[1]}" for home, x in ends.items())
        print(f"{re.split(r' [(]|:', last)[0]} [{told}]" if homes[1:] else last)
    return code


if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False)
    parser.add_argument("home", type=Path)
    parser.add_argument("act", choices=("open", "lean", "ask", "probe", "fetch", "hand", "check"))
    parser.add_argument("words", nargs="*")
    parser.add_argument("--next", nargs="+", action="append", default=[])
    parser.add_argument("--earlier", type=Path, action="append", default=[])
    for name in "--lean", "--abreast", "--seconds", "--hours":  # check.py's
        parser.add_argument(name, type=lambda x, name=name: f"{name}={x}", action="append", dest="passed", default=[])
    parser.add_argument("--other-weights", action="store_true")
    parser.add_argument("--other-function", action="store_true")
    for name, number in ("--wait", 0), ("--due", None):
        parser.add_argument(name, type=int, default=number)
    parser.error = lambda why: parser.exit(3, f"{__doc__}\n{why}\n")
    (o, rest), said, ends, used, stopped, steps = parser.parse_known_args(), {}, {}, [], [], []
    if (
        len(o.words) < {"open": 6, "ask": 1, "hand": 2}.get(o.act, 0)
        or len(o.words) > {"open": 6, "ask": 1, "hand": 2}.get(o.act, 0)
        or rest
        and o.act not in ("open", "ask", "check")
        or (o.next or o.earlier or o.other_weights or o.other_function)
        and o.act != "open"
        or o.passed
        and o.act != "check"
    ):
        parser.error("words are missing or unknown")
    if re.search(r"[\s*?[]", str(o.home)):
        parser.error("name HOME by a path without blanks, which a shell would cut; one from the folder above will do")
    try:
        o.next and sys.exit(opened())
        top, homes = o.home, [o.home] if o.act == "open" else sites(begun(o.home, new=False))
        if len(earlier := [y for x in o.earlier for y in sites(x)]) > 1:
            raise ValueError("There are more earlier homes than sites.")
        o.act == "hand" and sys.exit(hand(o.words[0], sheltered(o.words[1]).resolve()))
        o.act == "check" and warn(homes)
        if homes[1:] and o.act in ("ask", "check") and len(said_of := {*map(trusted, homes)}) > len(dict(said_of)):
            raise ValueError("Only some of these sites say that nobody vouched for the weights (run/ask.py HOME --vouched).")
        if o.act == "check" or homes[1:] and o.act not in ("ask", "probe"):
            sys.exit(each())
        rest = rest + ["--earlier", *earlier] * len(earlier)
        with tempfile.TemporaryDirectory(
            prefix=".call.", dir=sheltered(o.home).parent if o.act == "open" else o.home
        ) as work:
            work, got = Path(work), o.home / "got"
            if o.act == "open":
                fence(o.home.absolute().parent, private(STATE), shared=())
                for fault, why in (
                    (o.home.exists(), "HOME must be new."),
                    (not os.path.isfile(o.words[1]), "TOKEN must be a file."),
                    (not digests(o.words[2:]), "A digest has 64 hex digits."),
                ):
                    if fault:
                        raise ValueError(why)
                door(o.words[0], Path(o.words[1]).read_text().strip())
                if not folder("public", work / "public"):
                    raise Down("the public files are missing")
                if subprocess.run(
                    [*ASK, o.home, "--open", work / "public", *o.words[2:], *rest, "--no-lean"]
                ).returncode:
                    raise Down(f"{o.home} isn't open. If it is left of this call, move it away.")
                shutil.rmtree(work / "public/kit", ignore_errors=True)
                (work / "public").rename(o.home / "public")  # for run/kit.py
                lay(o.home / "door", f"{o.words[0]} {token}".encode())
                sys.exit(offered("--no-lean" not in rest) and 0)
            fence(o.home, shared=())
            for lock in (locks := [open(home / "door") for home in homes]):
                fcntl.flock(lock, fcntl.LOCK_EX)
            enter(homes[0])
            try:
                sys.exit(main())
            except Exception as why:
                raise failed(why) or why
    except (Exception, SystemExit) as why:
        if type(why) is SystemExit and type(why.code) is not str:
            raise
        print(type(why).__name__, why, file=sys.stderr)
        words = "NO VERDICT: the call is at fault, or was stopped"
        if {1, 4} & {code for code, _ in ends.values()}:  # A no or an alarm ahead of the fault stands.
            ends |= {home: (3, words) for home in homes if home not in ends}
            sys.exit(worst(set()))
        o.act == "check" and sys.exit(print(words) or 3)
        sys.exit(1 if isinstance(why, No) else 3)
