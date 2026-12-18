# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Long steps say each minute how far they are, and ask how many processes may help them."""

import ctypes
import os
import re
import signal
import sys
import traceback
from contextlib import suppress
from functools import cache
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
from time import monotonic

MARK = "... "


def free_memory():
    free = 1024 * int(re.search(r"MemAvailable: +(\d+)", Path("/proc/meminfo").read_text())[1])
    if (limit := Path("/sys/fs/cgroup/memory.max")).exists() and (most := limit.read_text())[0].isdigit():
        held = re.findall(r"(?m)^(?:anon|shmem) (\d+)", limit.with_suffix(".stat").read_text())
        free = min(free, int(most) - sum(map(int, held)))
    return free


@cache
def cores():
    quota = path.read_text().split() if (path := Path("/sys/fs/cgroup/cpu.max")).exists() else ["max"]
    own = len(os.sched_getaffinity(0))
    return min(own, max(1, int(quota[0]) // int(quota[1]))) if quota[0].isdigit() else own


def left_over():
    """Free memory that this process won't need itself. The variable PEAK has the bytes that a planner takes in the end,
    and SHARE those that it may take with its helpers, beside other planners."""
    own = 1024 * getrusage(RUSAGE_SELF).ru_maxrss
    shared = float(os.environ.get("SHARE", "inf")) - own
    return min(shared, free_memory() - max(float(os.environ.get("PEAK", 32e9)) - own, own / 4))


def spare(part):
    """How many, if each comes to take this part of the memory of the process that it is forked from. The variable HELPERS sets the most."""
    room = 1e9 + part * 1024 * getrusage(RUSAGE_SELF).ru_maxrss
    return min(cores() - 1, int(left_over() / room) - 1, int(os.environ.get("HELPERS", 16)))


def forked(work, rank=1000):
    """The process ends with this thread. If memory runs out, those of the highest rank are ended first."""
    parent = os.getpid()
    if child := os.fork():
        return child
    try:
        ctypes.CDLL(None).prctl(1, ctypes.c_ulong(signal.SIGKILL))
        with suppress(OSError):
            os.write(
                os.open("oom_score_adj", os.O_WRONLY | os.O_NOFOLLOW, dir_fd=os.open("/proc/self", 0)), b"%d" % rank
            )
        if os.getppid() == parent:
            work()
            os._exit(0)
    except BaseException:
        traceback.print_exc()
    finally:
        os._exit(1)


def told(what, items):
    last = monotonic()
    for i, x in enumerate(items):
        if monotonic() > last + 60:
            last = monotonic()
            print(f"{MARK}{what}, {100 * i // len(items)}%", file=sys.stderr, flush=True)
        yield x
