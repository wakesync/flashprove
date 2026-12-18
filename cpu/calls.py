# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Runs a function's Python model for the CPU prover: calls.py PROGRAM MODEL DIR REQUESTS WEIGHTS (see TRACE.md)."""

import json
import os
import runpy
import sys

import numpy as np

sys.path[0] = os.path.dirname(sys.path[0])
from plan.check import bf16_numbers, from_bf16


def decode(buf, data, raw=False, halved=False):
    n = buf["n"]
    if "bf16" in buf:
        return data.view(np.uint16) if raw else from_bf16(data)
    if buf["kind"] in ("field", "g127"):
        halves = data.view(np.uint64).reshape(len(data), n, 2)
        if halved:
            return halves
        halves = halves.astype(object)
        return halves[..., 0] + (halves[..., 1] << 64)
    if buf["kind"] == "int":
        digits = data.view(np.int8).reshape(len(data), buf["digits"], n)
        return sum(
            digits[:, d].astype(np.int64 if buf["digits"] < 8 else object) << 8 * d for d in range(buf["digits"])
        )
    return data if buf["kind"] == "raw" else data.view(np.uint32)


def encode(buf, x):
    if x.dtype in (np.uint16, np.uint64):
        return x
    if "bf16" in buf:
        halves = {entry: bits for bits, entry in enumerate(bf16_numbers())} | {0: 0}
        return np.array([halves[entry] for entry in x.flat], np.uint16)
    if buf["kind"] in ("field", "g127"):
        x = x % (2**128 - 9 * 2**32 + 1 if buf["kind"] == "field" else 2**127)
        return np.stack([x % 2**64, x >> 64], -1).astype(np.uint64)
    if buf["kind"] == "int":
        digits = []
        for _ in range(buf["digits"]):
            digits.append((x & 255).astype(np.uint8))
            x = (x + 128) >> 8
        assert not x.any(), f"a value doesn't fit the digits of {buf['name']}"
        return np.stack(digits, 1)
    return x


def serve(program, model, folder, requests, weights):
    def completed(x):
        return x | json.load(open(f"{weights}/private.json"))[x["private"]] if "private" in x else x

    lines = [json.loads(line) for line in open(program)]
    declared = {line["name"]: line for line in lines if line.get("op") == "buf"}
    config = completed(lines[0].get("config", {}))
    config |= {"request_lines": [json.loads(line) for line in open(requests)]} if requests else {}
    sys.path.insert(0, os.path.dirname(os.path.abspath(model)))
    call, raw, halved = map(runpy.run_path(model).get, ("call", "RAW_BF16", "HALVED"))
    while number := int.from_bytes(os.read(0, 8), "little"):
        op, bufs = lines[number - 1], {}
        for role, name in op["bufs"].items():
            path = f"{folder}/{number}.{role}.in"
            copies = lines[0]["cards"] if declared[name].get("each") else 1
            bufs[role] = decode(
                declared[name],
                np.fromfile(path, np.uint8).reshape(copies, -1),
                raw,
                (op["name"], role) in (halved or ()),
            )
            os.remove(path)
        call(op["name"], completed(op.get("args", {})), bufs, config)
        for role in op["writes"]:
            encode(declared[op["bufs"][role]], bufs[role]).tofile(f"{folder}/{number}.{role}")
        os.write(0, b".")


if __name__ == "__main__":
    serve(*sys.argv[1:])
