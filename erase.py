# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Erases texts, seeds and handed files once their time is up.

    python3 erase.py PRIVATE [--watch]

PRIVATE is SITE/private, or serve.py's OUT.private. Its file "due" lists what the programs wrote or took in, and when it must go.
The earliest time on a name counts. Only these very files go: not one that took a listed name later, nor what a link points to. What lies outside PRIVATE and is moved stays.
The file "watched" names the spools' folders, by path and inode, where all that has a name of the programs' form gets a line. --watch looks every minute.
"""

import fcntl
import json
import os
import re
import stat
import sys
import time
from contextlib import suppress
from pathlib import Path

from own import begun, strangers, usage

OVERWRITTEN, ZEROS = 2**30, bytes(2**22)


def erase(path, at=None, owner=None):
    """A file, or a folder with all below it. A short file without a second name gets zeros."""
    with suppress(FileNotFoundError):
        if (x := os.stat(path, dir_fd=at, follow_symlinks=False)).st_uid not in (os.geteuid(), owner):
            raise PermissionError(1, "it is another account's", path)
        if not at and Path(path).parent.resolve() != Path(path).absolute().parent:
            raise PermissionError(1, "it lies behind a link", path)
        if stat.S_ISDIR(x.st_mode):
            for name in os.listdir(inner := os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY, dir_fd=at)):
                try:
                    erase(name, inner)
                except OSError as why:  # The folder then stays, which is an error.
                    print(f"{ascii(name)} stays in {path}: {why.strerror}", file=sys.stderr)
            os.close(inner)
            return os.rmdir(path, dir_fd=at)
        if stat.S_ISREG(x.st_mode) and x.st_nlink == 1 and x.st_size <= OVERWRITTEN:
            with suppress(PermissionError), open(
                os.open(path, os.O_WRONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=at), "wb"
            ) as file:
                if not os.path.samestat(x, os.fstat(file.fileno())):
                    raise OSError(16, "it was swapped")
                os.unlink(path, dir_fd=at)  # A reader who still finds the name has read no zeros.
                file.writelines(ZEROS[: x.st_size - at] for at in range(0, x.st_size, len(ZEROS)))
                file.flush()
                os.fdatasync(file)
        os.unlink(path, dir_fd=at)
        if stat.S_ISREG(x.st_mode) and 0 < x.st_size <= OVERWRITTEN and x.st_uid == os.geteuid():
            print(f"{path} has a second name or can't be written, so it went without zeros", file=sys.stderr)


def same(path):
    x = os.lstat(path)
    return [x.st_ino, *[x.st_uid, x.st_size, x.st_mtime_ns] * stat.S_ISREG(x.st_mode)]


def locked(private):
    fcntl.flock(file := open(private / "due.lock", "a"), fcntl.LOCK_EX)
    return file


def later(private, hours, *paths):
    """A folder in PRIVATE goes whole. Of one outside, only what it holds now."""
    shared = lambda top: strangers(top.parent.lstat()) & 2  # Another account could swap it for a link.
    paths = [
        path
        for top in paths
        for path in ([top] if top.is_relative_to(private) or shared(top) else [*reversed(sorted(top.rglob("*"))), top])
    ]
    with locked(private), open(private / "due", "a") as file:
        for path in paths:
            with suppress(FileNotFoundError):
                file.write(
                    f"\n{json.dumps([time.time() + 3600 * hours, str(path).removeprefix(f'{private}/'), same(path)])}"
                )
        file.flush()
        os.fsync(file)


def gone(private, when, path, was):
    """What fails is tried again, but for a folder that holds other files."""
    whole, path = was[1:] or path[0] != "/", str(private / path)
    try:
        if when > time.time():
            return False
        if same(path) != was or os.path.realpath(path) != path:
            return not print(f"{path} has changed, so it stays", file=sys.stderr)
        erase(path, None, *was[1:2]) if whole else os.rmdir(path)
    except FileNotFoundError:
        pass
    except OSError as why:
        return print(f"{path} stays: {why.strerror}", file=sys.stderr) or not whole
    return True


def sweep(private, wait=False):
    """What killed servers left, but for a look behind a strict one's halt. Returns their marks, which stay."""
    found = []
    for path in private.glob("PROVING.*"):
        with suppress(FileNotFoundError, BlockingIOError), open(path) as file:
            wait and print(f"{path} is left. If a prover or its helper still holds it, this waits.", flush=True)
            fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB * (not wait))  # A prover may outlive its server.
            if path.exists() and not (file.read() and (private / "HALTED").exists()):
                found, work = [*found, path], private / path.name[8:]
                [*map(erase, [*work.glob("start*/*/"), work / "writer.log"])]
    return found


def due(private):
    try:
        sweep(private)
    except OSError as why:
        print(f"What a server left stays: {why}", file=sys.stderr)
    newest = {}
    with locked(private), suppress(FileNotFoundError):
        for line in (listed := (private / "due").read_text()).split("\n"):
            with suppress(ValueError):
                when, name, was = json.loads(line)
                earlier = json.loads(newest.get(name, "[0, 0, 0]"))
                if not (earlier[2] == was and earlier[0] <= when):  # A new listing doesn't put the time off.
                    newest[name] = line
        left = "".join(f"\n{line}" for line in newest.values() if not gone(private, *json.loads(line)))
        if left != listed:
            with open(private / "due.new", "w") as file:
                file.write(left)
                file.flush()
                os.fsync(file)
            os.replace(private / "due.new", private / "due")
    for hours, folder, form, number in json.loads(path.read_text()) if (path := private / "watched").exists() else ():
        with suppress(FileNotFoundError):
            later(
                private,
                hours,
                *(
                    Path(x)
                    for x in os.scandir(folder)
                    if re.fullmatch(form, x.name, re.A)
                    and x.path not in newest
                    and os.lstat(folder).st_ino == number
                    and (x.is_dir if folder.endswith("batches") else x.is_file)(follow_symlinks=False)
                ),
            )


if __name__ == "__main__":
    if "-h" in sys.argv or not sys.argv[1:]:
        usage(__doc__)
    private = Path(sys.argv[1]).resolve()
    begun(private.parent if private.name == "private" else private, new=False)
    while "--watch" in sys.argv:
        try:
            due(private)
        except Exception as why:
            print(f"Erasing failed, and is tried again in a minute: {why!r}", flush=True)
        time.sleep(60)
    due(private)
