# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes room in the file cache for the prover's weights.

    python3 run/cache.py FOLDER

It takes memory and gives it back, which pushes old pages out.
The prover must read the files itself, to have them near its GPUs.
"""

import ctypes
import mmap
import os
import re
import sys
from multiprocessing import Barrier, Process
from pathlib import Path

STEP, libc = 1 << 24, ctypes.CDLL(None)


def cold(path):
    """How many steps have a first page that isn't in the cache."""
    with open(path, "rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_COPY) as pages:
        start, held = ctypes.addressof(ctypes.c_char.from_buffer(pages)), ctypes.c_ubyte()
        return sum(
            1
            for at in range(0, len(pages), STEP)
            if libc.mincore(ctypes.c_void_p(start + at), ctypes.c_size_t(1), ctypes.byref(held)) or not held.value & 1
        )


def take(size, others):
    Path("/proc/self/oom_score_adj").write_text("1000")  # If memory runs out, these end first.
    room = mmap.mmap(-1, size, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS)
    ctypes.memset(ctypes.addressof(ctypes.c_char.from_buffer(room)), 1, size)
    others.wait(900)


def files(folder):
    names = {f"{at}/{name}" for at, _, names in os.walk(folder, followlinks=True) for name in names}
    if (told := Path(folder, "private.json")).exists():  # Padded tensors are read from the files that it names.
        names |= {*filter(os.path.isfile, (f"{folder}/{x}" for x in re.findall(r'"file": "(.*?)"', told.read_text())))}
    packed = {x for name in names if name.endswith(".packed") for x in (name, os.path.realpath(name))}
    return {*map(os.path.realpath, names)} - {os.path.realpath(x.removesuffix(".packed")) for x in packed}  # unread


def warm(folder):
    """About so many bytes are in the cache."""
    return sum(n - STEP * (n >= STEP and cold(path)) for path in files(folder) if (n := os.path.getsize(path)))


def memory():
    """Bytes that are free, and that can be had."""
    free, available = (1024 * int(line.split()[1]) for line in Path("/proc/meminfo").read_text().splitlines()[1:3])
    if (limit := Path("/sys/fs/cgroup/memory.max")).exists() and limit.read_text()[0].isdigit():
        own, stat = int(limit.read_text()) - int(limit.with_suffix(".current").read_text()), dict(
            map(str.split, limit.with_suffix(".stat").open())
        )
        free, available = min(free, own), min(
            available, own + int(stat["file"]) - int(stat["shmem"]) - int(stat["file_mapped"])
        )
    return free, available


def make_room(folder):
    (free, available), paths = memory(), files(folder)
    if sum(os.stat(path).st_blocks * 512 for path in paths) > available:
        sys.exit("The host's memory can't hold the weights.")
    wanted = STEP * sum(cold(path) for path in paths if os.path.getsize(path) >= STEP)
    if wanted * 1.05 > free:
        share = int(min(wanted * 1.15, available * 0.8)) // 32, Barrier(32)
        for taker in [taker.start() or taker for taker in (Process(target=take, args=share) for _ in range(32))]:
            taker.join()
    return wanted, free


if __name__ == "__main__":
    if "-h" in sys.argv or not sys.argv[1:]:
        sys.exit(print(__doc__) or 3 * ("-h" not in sys.argv))
    print("cold: %.0f GB, free: %.0f GB" % tuple(x / 1e9 for x in make_room(sys.argv[1])))
