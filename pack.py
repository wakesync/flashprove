# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Packs the large weights that each card uploads for itself, so that fewer bytes cross the host link.

    python3 pack.py PROGRAM WEIGHTS [PROCESSES]

writes FILE.packed beside each FILE that gains from it, for the prover's --packed. Nothing is lost: a weight is a pair of
bytes, the commonest pairs get numbers of 10 or 12 bits, and the others are listed. prover/packed.cuh has the layout.
"""

import json
import os
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import own


def pieces(share, apart):
    """A share's pairs, whose bytes are two digits or lie so far apart."""
    low, high = share[..., None] if len(share) == 2 else share.reshape(-1, 2, apart).swapaxes(0, 1)
    step = max(2**17 // low.shape[1], 1)
    for i in range(0, len(low), step):
        yield (high[i : i + step].astype("u2") << 8 | low[i : i + step]).ravel()


def pack(path, cards, digits, apart):
    shares = np.asarray(np.memmap(path, "u1", "r")).reshape(digits, cards, -1).swapaxes(0, 1)
    counts, n = (
        np.array([sum(np.bincount(x, minlength=2**16) for x in pieces(share, apart)) for share in shares]),
        shares[0].size // 2,
    )
    room = {bits: int(np.sort(counts)[:, : -(2**bits)].sum(1).max()) // 32 * 32 + 32 for bits in (10, 12)}
    size, bits = min((bits + 64 * others / n, bits) for bits, others in room.items())
    print(f"{path}: {size:.2f} bits", flush=True)
    if size > 14:
        return
    with open(f"{path}.part", "wb") as file:
        for share, count in zip(shares, counts):
            book = np.argsort(-count, kind="stable").astype("u2")
            numbers, highs, others, first = np.argsort(book).astype("u2"), [], [next(pieces(share, apart))[:1]], 0
            file.write(np.pad([n, apart, bits, room[bits]], (0, 28)))
            file.write(book[: 2**bits])
            for x in pieces(share, apart):
                y, k = numbers[x], 8 // (bits - 8)
                file.write(y.astype("u1"))
                rare, high = np.flatnonzero(y >= 2**bits), (y >> 8).astype("u1") & 2 ** (bits - 8) - 1
                highs.append(sum(high[i::k] * 2 ** (8 * i // k) for i in range(k)))
                others.append(first + rare << 16 | x[rare])
                first += len(x)
            file.writelines([*highs, np.resize(np.concatenate(others), room[bits])])
    Path(f"{path}.part").rename(f"{path}.packed")


def main(program, weights, processes=min(64, len(os.sched_getaffinity(0)))):
    lines, buffers, jobs = map(json.loads, open(program)), {}, {}
    cards = next(lines)["cards"]
    for line in lines:
        if line["op"] == "buf" and line["kind"] == "int" and line.get("each") and line["n"] >= 2**24:
            buffers[line["name"]] = line
        elif line["op"] == "call" and line["name"] == "fetch" and (b := buffers.get(line["bufs"]["out"])):
            path, digits = Path(weights, line["args"]["file"]), 1 if "bf16" in b else b.get("digits", 1)
            size = b["n"] * (2 if "bf16" in b else digits)
            if path.resolve() in jobs or digits > 2 or not path.exists() or path.stat().st_size != cards * size:
                continue
            apart = (
                1
                if "bf16" in b
                else b["n"] if digits == 2 else json.loads(Path(weights, "settings.json").read_text())["shape"]["width"]
            )
            if size % 256 == 0 and size % (2 * apart) == 0:
                jobs[path.resolve()] = path, cards, digits, apart
    with Pool(int(processes)) as pool:
        pool.starmap(pack, jobs.values(), 1)


if __name__ == "__main__":
    os.umask(0o77)
    main(*sys.argv[1:]) if sys.argv[2:] else own.usage(__doc__)
