# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Serves several sites on one machine in turn, such as those that share PRF keys (setup.py --beside).

    python3 run/both.py SITE SPOOL [service.py's words] -- SITE SPOOL [service.py's words] ...

One door can front them all (run/door.py). A site with open lines gets a call of run/service.py of up to 4 turns (--turns), and then the next one does. With --drain ahead of the sites it ends when no line moves any more, with code 5 if some stay open.
It ends with a call that fails, which shuts all doors, and behind the running one on Ctrl-C or SIGTERM (a second one gives 5). Each change starts vLLM anew, and one ask forces it. Waits show the other sites' load, and --pace can't be kept.
A reply that isn't whole at a call's end begins anew, so long limits need a larger --write or --turns. What doesn't move is tried three times more.
"""

import fcntl
import json
import os
import signal
import subprocess
import sys
import threading
import time
from argparse import Namespace
from contextlib import suppress
from itertools import groupby
from pathlib import Path

sys.path.insert(0, str(ROOT := Path(__file__).resolve().parent.parent))
import erase
from own import No, begun, handed, outlast, sheltered, usage
from run import board

SERVICE = sys.executable, ROOT / "run/service.py"


def undone(spool):
    """Asks with open lines and how far they are, a door that is shut or has no hands, and whether a line lacks its reply."""
    found, due = {} if any(spool.glob("hands/[!.]*")) else {"hands": 0}, False
    found |= {name: 0 for name in ("SHUT", "HALTED") if (spool / name).exists()}
    for ask in spool.glob("in/[!.]*"):
        try:
            replies = handed(spool, f"out/replies/{ask.name}", 2**30)
        except No:
            continue
        if any(map(board.waits, lines := [*map(board.parsed, (replies or b"0").splitlines())])):
            found[ask.name], due = replies, due or {} in lines
    return found, due


def shut(spool):
    """A spent site lays the file anew."""
    with suppress(FileNotFoundError):
        return Path(spool, "SHUT").stat().st_mtime_ns


def erasing(folders):
    while True:
        for private in folders:
            try:
                erase.due(private)
            except Exception as why:
                print(f"Nothing is erased in {private}: {why}", flush=True)
        time.sleep(60)


def tell(calls, word):
    """To all doors."""
    for _, spool, *_ in calls:
        with suppress(OSError):
            Path(spool, word).touch()


def serve(words):
    drain, signals, passed = words[:1] == ["--drain"], [], 0
    calls = [[*own] for apart, own in groupby(words[drain:], "--".__eq__) if not apart]
    if len(calls) < 2 or any(len(x) < 2 or any(word.startswith("--pa") for word in x) for x in calls):
        usage(__doc__)
    if len({Path(x[1]).resolve() for x in calls}) < len(calls):
        return "Each site takes a spool of its own."

    for number in outlast():  # A lost terminal is no second stop.
        signal.signal(number, lambda x, _: x == signal.SIGHUP and signals or signals.append(x))
    folders = [begun(sheltered(site).resolve(), new=False) / "private" for site, *_ in calls]
    for private, (_, spool, *_) in zip(folders, calls):
        served, name = begun(sheltered(spool).resolve(), shared=True) / ".stage/site", private / "name"
        if served.exists() and not (name.exists() and name.read_text() in served.read_text()):
            return f"{spool} is another site's spool."
        if not (private / "keep").is_dir():
            return f"{private.parent} isn't set up."
        try:
            fcntl.flock(lock := os.open(private / "keep", os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return f"A service still runs on {private.parent}, or on a site that shares its PRF keys."
        finally:
            os.close(lock)
    threading.Thread(target=erasing, args=[folders], daemon=True).start()
    seen = [Namespace(open={}, tries=0, at=0, spent=False) for _ in calls]
    while not signals:
        called = False
        for own, (site, spool, *more) in zip(seen, calls):
            if halted := [x for x in folders if (x / "HALTED").exists()]:
                tell(calls, "HALTED")
                return f"{halted[0]} has failed and has HALTED, so none is served."
            now, due = undone(Path(spool))
            if json.dumps(f"{Path(spool).resolve()}/in").encode() not in (handed(site, "private/watched") or b""):
                now["unwatched"] = 0  # A call lists a new or moved spool for erasing.
            own.tries *= not (moved := now.items() - own.open.items())
            if not (signals or own.spent) and (moved or now and own.tries < 3 and (due or time.time() > own.at + 600)):
                own.open, own.tries = now, own.tries + (not moved)
                print(f"== {site}", flush=True)
                before = shut(spool)
                called = running = subprocess.Popen(
                    [*SERVICE, site, spool, "--drain", "--turns", "4", *more], start_new_session=True
                )
                while running.poll() is None:
                    if signals[passed:]:  # Each goes on once.
                        running.send_signal(signals[passed])
                        passed += 1
                    time.sleep(0.2)
                halted = any((x / "HALTED").exists() for x in folders)
                if running.returncode and shut(spool) not in (None, before) and not halted:
                    own.spent = True
                    print(f"{site} is left out from now on.", flush=True)
                elif running.returncode and (halted or -running.returncode not in signals and len(signals) < 2):
                    tell(calls, "HALTED" if halted else "SHUT")
                    return f"The service of {site} failed, so this ends for all sites."
                if running.returncode and len(signals) > 1:
                    return 5
                own.at = time.time()
                own.tries < 3 or print(
                    f"Lines of {spool} don't move, and wait for news. Raise --write or --turns.", flush=True
                )
        if not called and drain:
            if left := [spool for _, spool, *_ in calls if undone(Path(spool))[0]]:
                print("Lines stay open, or doors shut, in", *left, flush=True)
            return 5 * bool(left)
        called or time.sleep(1)


if __name__ == "__main__":
    sys.exit(serve(sys.argv[1:]))
