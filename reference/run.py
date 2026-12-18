# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a model's pass over one text gives to the constraints."""

import ctypes
import json
import os
from collections import namedtuple
from pathlib import Path

CORES = len(os.sched_getaffinity(0))
for setting, size in (-3, 2**25), (-1, 2**30):  # The C library keeps freed memory, so that threads don't wait for pages.
    getattr(ctypes.CDLL(None), "mallopt", min)(setting, size)

# taps: for each place of a layer and then the head, the integer rows that probes read, in units of 2^-tap_bits of a threshold's
# logits(rows): on the vocabulary, in 2^-10 nats, with unused tokens lowered
# capped, clamped: a flag for each row; clamped is None where clamps don't count
Run = namedtuple("Run", "taps logits capped clamped tap_bits", defaults=(None, 0))


def constants(name):
    return json.loads(Path(__file__).resolve().parent.parent.joinpath(f"spec/semantics/{name}.json").read_text())
