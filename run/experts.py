# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A copy of a 16-bit Llama 4 checkpoint with one matrix an expert, from which vLLM starts quickly in int8. No number changes.

Files without experts are linked.
"""

import json
import os
import re
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

import own
from functions.ints.known import files_of

FUSED, EACH = re.compile(r"(.*\.layers\.(\d+)\.feed_forward\.experts)\.(gate_up_proj|down_proj)"), 8


def header(path):
    with open(path, "rb") as file:
        n = int.from_bytes(file.read(8), "little")
        head = json.loads(file.read(n))
    head.pop("__metadata__", None)
    return {
        name: (x["dtype"], x["shape"], path, 8 + n + x["data_offsets"][0], x["data_offsets"][1] - x["data_offsets"][0])
        for name, x in sorted(head.items(), key=lambda x: x[1]["data_offsets"])
    }


def plan(checkpoint):
    """For each file of the copy: the file to link, or its tensors as name, type, shape, where the bytes lie, and the columns to turn."""
    files, fused = {}, {}
    for path in files_of(checkpoint.resolve()):
        rows = header(path)
        fused |= {name: x for name, x in rows.items() if FUSED.fullmatch(name)}
        if rest := [(name, *x, None) for name, x in rows.items() if name not in fused]:
            files[f"c-{path.name.split('-')[1]}.safetensors"] = path if len(rest) == len(rows) else rest
    for name, (dtype, (experts, high, wide), path, first, count) in sorted(fused.items(), reverse=True):
        head, layer, kind = FUSED.fullmatch(name).groups()
        assert dtype == "BF16", "the checkpoint must have 16-bit weights"
        parts = [("down", 0, wide)] if kind == "down_proj" else [("gate", 0, wide // 2), ("up", wide // 2, wide)]
        for e in range(experts):
            files.setdefault(f"x-{int(layer):02}-{e // EACH:02}.safetensors", []).extend(
                (
                    f"{head}.{e}.{part}_proj.weight",
                    dtype,
                    [b - a, high],
                    path,
                    first + e * count // experts,
                    count // experts,
                    (high, wide, a, b),
                )
                for part, a, b in parts
            )
    return files


def turned(block, a, b):
    out = np.empty((b - a, len(block)), block.dtype)
    for r in range(0, len(block), 256):  # in squares that fit the cache
        for c in range(a, b, 256):
            out[c - a : min(c + 256, b) - a, r : r + 256] = block[r : r + 256, c : min(c + 256, b)].T
    return out


def put(path, rows):
    if isinstance(rows, Path):
        return path.symlink_to(rows)
    head, at, held = {"__metadata__": {"format": "pt"}}, 0, None
    for name, dtype, shape, _, _, count, turn in rows:
        size = 2 * shape[0] * shape[1] if turn else count
        head[name], at = {"dtype": dtype, "shape": shape, "data_offsets": [at, at + size]}, at + size
    text = json.dumps(head, separators=(",", ":")).encode()
    text += b" " * (-len(text) % 8)
    with open(partial := path.with_suffix(".part"), "wb") as file:
        file.write(len(text).to_bytes(8, "little") + text)
        for *_, source, first, count, turn in rows:
            if held != (source, first):
                held, block = (source, first), np.fromfile(source, np.uint8, count, offset=first)
            (turned(block.view("<u2").reshape(turn[:2]), *turn[2:]) if turn else block).tofile(file)
        file.flush()
        os.fsync(file.fileno())
        os.posix_fadvise(file.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)  # The provers need the cache first.
    partial.rename(path)


def lay(checkpoint, out, jobs=16, most=None):
    """Goes on where an earlier call stopped. Returns the number of files that are left."""
    out.mkdir(parents=True, exist_ok=True)
    todo = [(out / name, rows) for name, rows in plan(checkpoint).items() if not os.path.lexists(out / name)]
    with ProcessPoolExecutor(jobs) as pool:
        list(pool.map(put, *zip(*todo[:most]))) if todo else None
    return len(todo[:most]) and len(todo) - len(todo[:most])
