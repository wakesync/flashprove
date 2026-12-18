# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The door to spools of run/service.py, over HTTP on this machine alone. The operator puts TLS in front.

    python3 run/door.py SITE SPOOL [SITE SPOOL ...] [--port 8471] [--unguarded]
    python3 run/door.py SITE SPOOL [SITE SPOOL ...] --add client ACCOUNT FILE [--again] [--asks 64] [--lines 4096]

--add writes a secret token to the new FILE. A name that was in use takes --again, which ends its older token and shows the new one its asks. So many asks and lines may wait at a time, with 16 KiB for
each line allowed. The kind "none" only ends the token.
Further sites take longer texts than those ahead, and lie at ADDRESS/2, ADDRESS/3. Their services refuse prompts that leave the site ahead room for about 1,024 tokens of reply, or half of what it takes. A client can still
pad a text, so a site without the classifier or judge of one ahead takes --unguarded, and run/call.py tells clients. A token opens the sites that --add names, each with these caps and in this place of the order alone, as long as it opens all those ahead. A name is one holder's at all sites.
A site that joins others keeps its own door's accounts, and --again looks only at live tokens: a name used there before, an ended one too,
must be the same holder's as at the other sites, or the new token takes over the older holder's account at that site.
The door reads SITE/public, SITE/text and SPOOL, and keeps its state in SPOOL/in/.door. It can run under an account that shares only the group of SPOOL, which then lies outside SITE: the
service's account makes SPOOL (chmod 2750, own.py) with in and hands (chmod 2770), and opens SITE and SITE/text to that group (chgrp SITE, chgrp -R SITE/text, chmod 710 SITE), which must also pass the folders above both, so close CHECKPOINT and converted files there.
The door's account has a home. Under a pace fetches and new asks wait for 6 seconds behind each tick. run/call.py is the other side.
"""

import os
import sys

if (
    __name__ == "__main__" and os.environ.pop("PYTHONPATH", None) is not None
):  # No module comes from the caller's folders.
    os.execv(sys.executable, sys.orig_argv)
import argparse
import fcntl
import json
import re
import time
from collections import defaultdict
from contextlib import ExitStack, suppress
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from itertools import pairwise
from pathlib import Path
from threading import BoundedSemaphore, Lock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import own
from run.board import FILE, guarded, hashed, lay, parsed, ticket, unguarded, waits
from run.rooms import floor

BODY, PAGE, TICK = 2**26, 2**22, 6
locks, closed, threads, large = defaultdict(Lock), set(), BoundedSemaphore(64), BoundedSemaphore(4)


class Refused(Exception):
    pass


def listed(folder):
    if folder.is_dir():
        return json.dumps(
            sorted(
                os.path.relpath(f"{at}/{x}", folder) for at, _, names in os.walk(folder) for x in names if x[0] != "."
            )
        ).encode()


def is_sheet(path):
    return (
        path.is_file()
        and not path.is_symlink()
        and re.fullmatch(b"([0-9a-f]{64}\n)+", own.handed(path.parent, path.name) or b"")
    )


def pace_of(out):
    with suppress(FileNotFoundError), open(out / "board", "rb") as file:
        file.seek(max(os.path.getsize(file.name) - 2**17, 0))
        return int([0, *re.findall(rb'"pace": (\d+)', file.read())][-1])
    return 0


def behind_ticks(paces):
    """How long a turn takes to leave would show the load."""
    while (left := max((TICK - time.time() % x for x in paces if x > TICK), default=0)) > 0:
        time.sleep(left)


class Account:

    def __init__(self, header, number):
        """At the site of this number."""
        found = re.fullmatch("Bearer ([0-9a-f]{64})", header or "")
        about = [found and own.handed(x.state, "tokens/" + hashed("token", found[1])) for x in sites[:number]]
        if len(about) < number or not all(x and json.loads(x).get("place", 1) == k for k, x in enumerate(about, 1)):
            raise Refused(401)  # A 404 would read as an empty board.
        if any(json.loads(x).get("kind", "client") != "client" for x in about):  # of an older door
            raise Refused(401)
        self.__dict__ |= json.loads(about[-1]) | vars(sites[number - 1])
        self.folder = self.state / "accounts" / self.name

    def asked(self):
        """For each ask its ticket and count of lines."""
        return {x[0]: x[1:] for x in map(parsed, (own.handed(self.folder, "asked", 2**30) or b"").splitlines()) if x}

    def waiting(self, name, count):
        if (path := self.spool / "in" / name) not in closed and path.exists():
            if left := count - sum(
                not waits(parsed(x)) for x in (own.handed(self.spool, "out/replies/" + name, 2**30) or b"").splitlines()
            ):
                return left
        closed.add(path)

    def put(self, name, body):
        name, said, texts, asked = f"{self.name}-{name}", ticket(body), body.splitlines(), self.asked()
        if name not in asked:
            if not texts or any(type(parsed(x)) is not dict for x in texts):
                raise Refused(400)
            behind_ticks([pace_of(x.out) for x in sites])
            left = {old: x for old, (_, count) in asked.items() if (x := self.waiting(old, count))}
            if (
                len(left) >= self.asks
                or sum(left.values()) + len(texts) > self.lines
                or sum(os.path.getsize(self.spool / "in" / x) for x in left) + len(body) > self.lines * 2**14
            ):
                raise Refused(429 if left else 413)
            if (old := own.handed(self.spool, "in/" + name)) is None:
                lay(self.spool / "in" / name, old := body, new=True, group=True)
            asked[name] = ticket(old), len(old.splitlines())
            self.hands(spent={y for x in old.splitlines() if type(y := parsed(x).get("hand")) is str})
            with open(self.folder / "asked", "a") as file:
                file.write(f"\n{json.dumps([name, *asked[name]])}\n")
        if asked[name][0] != said:
            raise Refused(409)
        return said.encode()

    def hands(self, wanted=0, spent=()):
        """The account's unspent hands, at least so many."""
        path, sheet = self.folder / "hands", self.folder / "sheet"
        if wanted > self.lines:
            raise Refused(429)
        have = [x for x in (own.handed(self.folder, "hands") or b"").decode().split() if x not in spent]
        while sheet.exists() or len(have) < wanted:
            with locks[""]:
                if not sheet.exists():
                    if not (stock := next(filter(is_sheet, (self.spool / "hands").glob("[!.]*")), None)):
                        raise Refused(503)
                    stock.rename(sheet)
            lay(
                path,
                "\n".join(have := [*dict.fromkeys(have + own.handed(self.folder, "sheet").decode().split())]).encode(),
            )
            sheet.unlink()
        lay(path, text := "\n".join(have).encode())
        return text

    def get(self, path):
        match tuple(path.split("/", 2)):
            case ("public",):
                return json.dumps(
                    json.loads(listed(self.public))
                    + [f"text/{x}" for x in json.loads(listed(self.site / "text") or "[]")]
                ).encode()
            case "public", "text" as kind, name:
                return own.handed(self.site / kind, name)
            case "public", *name:
                return own.handed(self.public, "/".join(name), 2**30)
            case "board", start if start.isdigit() and (self.out / "board").exists():
                with open(self.out / "board", "rb") as file:
                    file.seek(int(start[:12]))
                    return b"".join(file.read(PAGE).rpartition(b"\n")[:2])
            case "batches", name:
                return listed(self.out / "batches" / name)
            case "batches", _, _:
                content = own.handed(self.spool, "out/" + path, 2**30)
                return content if (self.out / path).exists() else None
            case "replies" | "marks" as kind, name:
                return own.handed(self.spool, f"out/{kind}/{self.name}-{name}", 2**30)
            case ("most",):
                return b"%d" % min(BODY, self.lines * 2**14)
            case "hands", number if number.isdigit():
                with locks[self.name]:
                    behind_ticks([pace_of(x.out) for x in sites])
                    return self.hands(int(number))


class Door(BaseHTTPRequestHandler):
    timeout = 60

    def answer(self):
        number, path = re.fullmatch("(?:([2-9])/)?(.*)", self.path[1:], re.S).groups("1")
        account = Account(self.headers["Authorization"], int(number))
        if not FILE(path):
            return None
        asks = self.command != "GET" or path.startswith("hands")
        if (account.spool / "HALTED").exists() or asks and (account.spool / "SHUT").exists():
            raise Refused(503)
        if self.command == "GET":
            name = re.sub("^(replies|marks)/", rf"\1/{account.name}-", path.replace("public/text/", "text/", 1))
            if (
                ".." not in path
                and os.path.isfile(x := (account.site if path.startswith("public/") else account.out) / name)
                and os.path.getsize(x) > BODY
            ):  # Files are read whole.
                self.held.enter_context(large)
            behind_ticks([pace_of(x.out) for x in sites])
            return account.get(path)
        size = self.headers.get_all("Content-Length", [])
        if (
            not re.fullmatch("asks/[0-9a-f]{16}", path)
            or len(size) != 1
            or not re.fullmatch("[0-9]{1,9}", size[0])
            or "Transfer-Encoding" in self.headers
        ):
            raise Refused(400)
        if int(size[0]) > BODY:
            raise Refused(413)
        with locks[account.name]:
            if len(body := self.rfile.read(int(size[0]))) < int(size[0]):
                raise Refused(400)
            return account.put(path[5:], body)

    def do_GET(self):
        try:
            with ExitStack() as self.held:
                self.send_error(404 if (body := self.answer()) is None else 200, body=body or b"")
        except (Refused, own.No) as why:
            self.send_error(why.args[0] if type(why) is Refused else 404)

    do_PUT = do_GET

    def send_error(self, code, *_, body=b""):
        """Each answer has a connection of its own, and neither date nor words."""
        self.wfile.write(
            b"HTTP/1.0 %d \r\nContent-Length: %d\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n"
            % (code, len(body))
        )
        end = time.monotonic() + 1800  # as in call.py
        for at in range(0, len(body), 2**20):
            time.monotonic() < end and self.wfile.write(memoryview(body)[at : at + 2**20])

    def log_message(self, *_):
        pass


class Server(ThreadingHTTPServer):
    def process_request(self, *call):
        threads.acquire()
        super().process_request(*call)

    def shutdown_request(self, request):
        super().shutdown_request(request)
        threads.release()

    def handle_error(self, *_):
        print("A call failed:", sys.exception().__class__.__name__, file=sys.stderr, flush=True)


def add(kind, name, *file):
    if not re.fullmatch("[a-z0-9]{1,24}", name) or (kind, len(file)) not in (("client", 1), ("none", 0)):
        sys.exit("--add takes client NAME FILE or none NAME, and a name has up to 24 small letters and digits.\n" + __doc__)
    if file and os.path.lexists(file[0]):
        sys.exit(f"{file[0]} is there already. A token goes to a new file.")
    if file and any((x.state / "accounts" / name).exists() for x in sites) and not o.again:
        sys.exit("This name was in use. Give a new holder a new name, or the same holder --again.")
    older = [
        path for x in sites for path in x.state.glob("tokens/[!.]*") if json.loads(path.read_text())["name"] == name
    ]
    if file and any(not (sites[0].state / "tokens" / path.name).exists() for path in older):
        sys.exit("A further site has another token under this name. If the holder is the same, end it there first.")
    file and lay(Path(file[0]), (token := os.urandom(32).hex()).encode(), new=True)
    for place, state in enumerate((x.state for x in sites if file), 1):
        (state / "accounts" / name).mkdir(parents=True, exist_ok=True)
        lay(
            state / "tokens" / hashed("token", token),
            json.dumps({"name": name, "asks": o.asks, "lines": o.lines, "place": place}).encode(),
        )
    for path in older:
        path.unlink()


def entered(site, spool):
    if not spool.exists() or spool.stat().st_uid == os.geteuid():
        own.begun(spool, shared=True)
    if not (spool / ".own").is_file() or any(
        x.is_symlink() for x in (spool, *map(spool.joinpath, ("in", "hands", "out")))
    ):
        sys.exit(f"{spool} is no service's spool, or has links.")
    if spool.stat().st_uid != site.stat().st_uid or any(
        x.stat().st_mode & 0o3 for x in map(spool.joinpath, ("in", "hands")) if x.exists()
    ):
        sys.exit(f"{spool} must be the account's that has {site}, with in and hands closed to others.")
    own.TRUSTED.add(site.stat().st_uid), own.new(spool)
    own.sheltered(spool)
    public, state = site / "public", spool / "in/.door"
    if (public / "text").exists():
        sys.exit(f"The folder text names the model, and belongs beside {public}.")
    for folder in "in", "hands":
        (spool / folder).mkdir(mode=0o770, exist_ok=True)
    any(own.private(state, walk=False).iterdir()) or own.take(state)
    if not (state / ".own").is_file() or not own.taken(state):
        sys.exit(f"{state} wasn't begun here by this account, so its tokens may be known to others.")
    return argparse.Namespace(site=site, spool=spool, public=public, state=state, out=spool / "out")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("places", type=Path, nargs="+")
    parser.add_argument("--add", nargs="+")
    [parser.add_argument(name, action="store_true") for name in ("--again", "--unguarded")]
    for name, number in ("--port", 8471), ("--asks", 64), ("--lines", 4096):
        parser.add_argument(name, type=int, default=number)
    o = parser.parse_args()
    if len(o.places) % 2 or len(o.places) > 18 or len({x.resolve() for x in o.places}) < len(o.places):
        parser.error("give up to nine sites, each with a spool of its own")
    if shut := [x for x in o.places[::2] if not os.access(x, os.X_OK)]:
        sys.exit(f"{shut[0]} is missing, or it or a folder above is closed to this account.")
    most = [json.loads((x / "text/chat.json").read_text())["most"] for x in o.places[::2] if o.places[2:]]
    if any(x >= y for x, y in pairwise(most)):
        sys.exit(f"Each site must take longer texts than the one ahead, but they take {most} tokens.")
    if lacks := unguarded([guarded(x / "public") for x in o.places[::2]]):
        print(*lacks, sep="\n", file=sys.stderr) if o.unguarded else sys.exit(f"{lacks[0]} --unguarded takes that.")
    if any(x.exists() and x.stat().st_uid != os.geteuid() for x in o.places[1::2]):
        os.umask(0o7)  # The service's account takes what is laid.
    sites = [*map(entered, o.places[::2], o.places[1::2])]
    if o.add:
        sys.exit(add(*o.add, *[""] * (len(o.add) < 2)))
    try:
        for x in sites:
            fcntl.flock(os.open(x.state, os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
        own.fence(*(x.spool / name for x in sites for name in ("in", "hands")), shared=())
        server = Server(("127.0.0.1", o.port), Door)
    except OSError as why:
        sys.exit(f"Another door has this spool, or the port {o.port} is taken: {why.strerror}")
    if (path := sites[0].spool / "in/.floor").exists():
        print(f"{sites[0].site} takes short prompts again.", file=sys.stderr)
        path.unlink()
    for x, ahead in zip(sites[1:], most):
        lay(x.spool / "in/.floor", b"%d" % floor(ahead), group=True)
    print(f"http://127.0.0.1:{server.server_port}", flush=True)
    server.serve_forever()
