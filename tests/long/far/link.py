# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls on codes and the link's large sum-checks alone.

    PYTHONPATH=. python3 tests/long/far/link.py DIR [cards slots positions length strips heads sources live far total]
    cpu/prove DIR/program DIR/cpu.proof --test-keys --weights DIR --trace DIR/cpu.trace --replay DIR/replay --model functions/far/model.py
    build/prove DIR/program DIR/gpu.proof --test-keys --weights DIR --trace DIR/gpu.trace [--padding skip]

From 4,096 positions on, q and k are noise, for timing.
"""

import json
import sys
from math import prod
from pathlib import Path

sys.path.append(f"{sys.path[0]}/../../..")
import own

import numpy as np

folder, rng = Path(sys.argv[1]), np.random.default_rng(2)
cards, slots, positions, length, strips, heads, sources, live, far, *total = map(
    int, sys.argv[2:] or (2, 2, 64, 256, 2, 6, 3, 4, 1)
)
tokens, parts, keys, lines = slots * positions, length // positions, max(live // 5, 2), []
order = np.arange(parts)[None] if parts % 2 else np.c_[: parts // 2, parts - 1 : parts // 2 - 1 : -1].reshape(1, -1)
alike = [
    {
        "buffers": [f"{side}_codes{end}" for end in ("", "/looks")],
        "row": 128 * room,
        "live": 128 * own,
        "labels": [*range(own), *[-2] * (room - own)],
    }
    for side, room, own in (("q", heads, live), ("k", sources, keys))
    if own < room
]
config = dict(
    cards=cards,
    slots=slots,
    positions=positions,
    length=length,
    heads=heads,
    sources=sources,
    alike=alike,
    g=16,
    chunks=(np.c_[: cards * slots : parts] + order).ravel().tolist(),
)


def call(name, args, reads, writes, **more):
    lines.append(
        {
            "op": "call",
            "who": "p",
            "tag": name,
            "name": name,
            "args": args,
            "bufs": reads | writes,
            "writes": list(writes),
        }
        | more
    )


def buffer(name, kind, n, each=True, data=None, noise=False, **more):
    lines.append({"op": "buf", "name": (name := name + ".1"), "kind": kind, "n": n, "each": each} | more)
    if data is not None:
        data.tofile(folder / name.replace("/", "_"))
        call("fetch", {"file": name.replace("/", "_")}, {}, {"out": name}), call("await", {}, {}, {"out": name})
    if noise:
        call("noise", {"seed": len(lines), "width": 7}, {}, {"out": name})
    return name


def sumcheck(tag, dims, *views):
    bits = [(n - 1).bit_length() for n in dims]
    rounds, own = sum(bits) + (cards - 1).bit_length(), {
        role: buffer(f"{tag}/{role}", "field", 400, False, noise=role == "masks")
        for role in ("masks", "maskw", "phi", "r", "coef")
    }
    summand = {
        "dims": [{"n": n, "at": sum(bits[i + 1 :])} for i, n in enumerate(dims)],
        "in": [{"b": b, "s": s, "secret": secret, "pow": 1} for b, s, secret in views],
    }
    lines.append(
        {"op": "sumcheck", "who": "pv", "tag": tag, "rounds": rounds, "work": 0, "summands": [summand]}
        | {role: {"b": b} for role, b in own.items()}
    )


def made(room, own, scale):
    x = rng.standard_normal((cards * tokens, room, 128)) * 2.0 ** (
        rng.integers(-30, 1, (cards * tokens, room, 128)) * (rng.random((cards * tokens, room, 128)) < 0.3)
    )
    x = (x * scale).astype("<f4").view("<u4") >> 16
    for share, value in (0.02, 0), (0.02, 0x8000), (0.02, 0x8013), (0.05, 0x3C80), (0.05, 0xBE80):
        x[rng.random(x.shape) < share] = value
    if total:
        x = np.where(
            rng.random(x.shape) < 0.2, rng.integers(0x7F80, size=x.shape) | rng.integers(2, size=x.shape) << 15, x
        )
    x[:, own:] = 0
    return x.astype("<u2")


def write():
    (folder / "program").write_text(
        "".join(
            json.dumps(line) + "\n"
            for line in [{"format": 4, "name": "link", "cards": cards, "toy": True, "config": config}, *lines]
        )
    )


def total_program():
    config["total"], places, looks = True, positions // strips, {}
    held = dict(
        rows=buffer("rows", "planes", tokens // 32 * heads * 260),
        copies=buffer("copies", "planes", heads * -(-2 * sources // 4) * 4),
    )
    tops = rng.integers(2**32, size=(cards * tokens * heads, 9), dtype="<u4")
    tops[:, 8] %= 4
    call(
        "far_reach",
        {"abreast": {"rows": 1}},
        {
            "tops": buffer("long", "list", tokens * heads * 9, True, tops),
            "sources": reads["sources"],
            "far": reads["far"],
        },
        held,
    )
    for side, room in ("q", heads), ("k", sources):
        n, args = tokens * room * 128, {"side": side, "abreast": 2}
        bits, looks[side] = buffer(side + "_codes/codes", "planes", n // 64 * 40), buffer(
            side + "_codes/looks", "raw", 4 * n
        )
        call(
            "far_codes",
            args,
            {"in": x[side], "carries": carries[side]},
            {"bits": bits}
            | {role: buffer(f"{side}_codes/{role}", "int", n, digits=2) for role in ("mantissa", "power")},
        )
        call(
            "far_lay",
            args,
            {"bits": bits},
            {"table": buffer(side + "_codes", "planes", n // 64 * 224), "looks": looks[side]},
        )
    w = {
        name: buffer(name, "field", n, False, noise=True)
        for name, n in dict(
            on_head=heads,
            on_strip=cards * slots * strips,
            coarse=65 * places,
            fine=places,
            on_key=places,
            high=8,
            low=16,
            up=68,
            down=4,
            above=66,
            below=4,
            stepped=66 * places,
            on_lane=32,
        ).items()
    }
    shape = [slots * strips * sources * 128, 272, 128]
    X, both = (buffer(name, "field", prod(shape)) for name in ("X", "table"))
    call(
        "far_rows",
        {},
        {"looks": looks["q"], "picks": picks} | {role: w[role] for role in ("on_head", "on_strip", "coarse", "fine")},
        {"out": X},
    )
    call(
        "far_keys",
        {},
        {"looks": looks["k"], "copies": held["copies"]} | {role: w[role] for role in ("on_key", "on_strip")},
        {"K": buffer("K", "field", shape[0] * 264 * 128), "out": both},
    )
    sumcheck("histograms", shape, (X, [272 * 128, 128, 1], True), (both, [272 * 128, 128, 1], True))
    for side, room in ("q", heads), ("k", sources):
        for part, roles in dict(
            high="high",
            low="low",
            mantissa="high low",
            above="above",
            below="below",
            stepped="stepped",
            rank="up down" + " fine coarse" * (side == "q"),
        ).items():
            call(
                "far_look",
                {"side": side, "part": part},
                {role: w[role] for role in roles.split()} | {"looks": looks[side]},
                {"out": buffer(f"{side}/{part}", "field", tokens * room * 128)},
            )
        call(
            "far_tally",
            {"side": side},
            {
                "looks": looks[side],
                "on_chunk": buffer(side + "_chunk", "field", 4 * room, noise=True),
                "on_lane": w["on_lane"],
            },
            {"out": buffer(side + "_tally", "field", tokens * 66)},
        )
    sys.exit(write())


folder.mkdir(parents=True, exist_ok=True)
(folder / "replay").mkdir(exist_ok=True)
x, carries, timed = {}, {}, positions >= 4096
for side, room, own, scale in ("q", heads, live, 3), ("k", sources, keys, 0.3):
    data = None if timed else made(room, own, scale)
    x[side] = buffer(side, "int", n := tokens * room * 128, True, data, timed, digits=15, bf16=[133])
    carried = (
        np.zeros(cards * n, bool)
        if timed
        else (data.ravel() % 512 == 128) & (data.ravel() % 2**15 > 512) & (rng.random(cards * n) < 0.5)
    )
    carries[side] = buffer(side + "_carries", "raw", n // 8, True, np.packbits(carried, bitorder="little"))
hot = 0x3F80 * np.eye(sources + 1, sources, dtype="<u2")[[i % keys if i < live else sources for i in range(heads)]]
reads = dict(
    x,
    tops=buffer(
        "tops",
        "list",
        tokens * heads,
        True,
        (2**16 + rng.integers(-9, 9, (cards * tokens, heads)) * (np.arange(heads) < live)).astype("<u4"),
    ),
    sources=buffer("sources", "int", heads * sources, False, hot, digits=15, bf16=[133]),
    far=buffer("far", "int", 8, False, np.full(8, 0x3F80 * far, "<u2"), digits=15, bf16=[133]),
)
picks = buffer("picks", "list", heads, False, np.array([i % keys if i < live else 2**16 for i in range(heads)], "<u4"))
if total:
    total_program()
abreast = {"rows": 2 - heads % 2, "keys": 2 - sources % 2, "q": 3 if heads % 3 == 0 else 2, "k": 2}
held = dict(
    rows=buffer("rows", "planes", tokens * heads * 4),
    keys=buffer("keys", "planes", tokens // 32 * sources * 76),
    copies=buffer("copies", "planes", heads * -(-sources // 2) * 4),
    q_lifts=buffer("q_lifts", "list", tokens * heads),
    k_lifts=buffer("k_lifts", "list", tokens * sources),
)
call("far_reach", {"abreast": abreast}, reads, held)
values = (
    None
    if timed
    else rng.integers(0x7F80, size=(cards * tokens, sources * 128), dtype="<u2")
    | rng.integers(2, size=sources * 128, dtype="<u2") << 15
)
by = buffer("c", "field", 128, False, rng.integers(2**62, size=256, dtype="<u8"))
call(
    "far_values",
    {},
    {"v": buffer("v", "int", tokens * sources * 128, True, values, timed, digits=15, bf16=[133]), "c": by},
    {"table": buffer("values", "planes", tokens * sources * 16)},
)
looks, squared = {}, {}
for side, room in ("q", heads), ("k", sources):
    n, args = tokens * room * 128, {"side": side, "abreast": abreast[side]}
    ints = {
        role: buffer(f"{side}_codes/{role}", "int", n, digits=digits)
        for role, digits in dict(mantissa=2, power=1, scale=4, top=2).items()
    }
    bits, looks[side] = buffer(side + "_codes/codes", "planes", n // 32 * 20), buffer(
        side + "_codes/looks", "raw", 2 * n
    )
    table = buffer(side + "_codes", "planes", n // 32 // abreast[side] * -(-75 * abreast[side] // 4) * 4)
    call(
        "far_codes",
        args,
        {"in": x[side], "carries": carries[side], "lifts": held[side + "_lifts"]},
        {"bits": bits, "mantissa": ints["mantissa"], "power": ints["power"]},
    )
    call(
        "far_lay",
        args,
        {"bits": bits},
        {"table": table, "looks": looks[side], "scale": ints["scale"], "top": ints["top"]},
        coded={part: {"side": side, "part": part, "codes": looks[side]} for part in ("scale", "top")},
    )
    squared[side] = ints

shape = [slots, strips, sources, 128, 27, 128]
w = {
    name: buffer(name, "field", n, False, noise=True)
    for name, n in dict(
        on_head=heads,
        on_strip=cards * slots * strips,
        coarse=positions // strips,
        fine=positions // strips,
        on_key=positions // strips,
        rank=27,
        high=8,
        low=16,
        token=tokens,
        position=positions,
        source=sources,
        pair=4,
        rest=32,
    ).items()
}
X, K, both = (buffer(name, "field", prod(shape)) for name in ("X", "K", "table"))
call(
    "far_rows",
    {},
    {"looks": looks["q"], "picks": picks} | {role: w[role] for role in ("on_head", "on_strip", "coarse", "fine")},
    {"out": X},
)
call(
    "far_keys",
    {},
    {"looks": looks["k"], "copies": held["copies"]} | {role: w[role] for role in ("on_key", "on_strip")},
    {"K": K, "out": both},
)
steps = [prod(shape[i + 1 :]) for i in range(6)]
sumcheck("histograms", shape, (X, steps, True), (both, steps, True))
lines.append(
    {
        "op": "sum",
        "who": "p",
        "tag": "fold",
        "dims": shape,
        "out": {
            "b": buffer("fold", "field", slots * strips * steps[3]),
            "s": [strips * steps[3], steps[3], 0, 0, 128, 1],
        },
        "in": [
            {"b": buffer("by", "field", sources * 128, False, noise=True), "s": [0, 0, 128, 1]},
            {"b": K, "s": steps},
        ],
    }
)
lines.append({"op": "send", "who": "pv", "tag": "fold", "in": {"b": "fold.1"}, "n": steps[3]})
for side, room, on in ("q", heads, "on_head"), ("k", sources, "source"):
    parts = {
        "rank": ["rank", "coarse", "fine"][: 3 if side == "q" else 1],
        "mantissa": ["high", "low"],
        "high": ["high"],
        "low": ["low"],
    }
    out = {part: buffer(f"{side}/{part}", "field", tokens * room * 128) for part in parts}
    for part, roles in parts.items():
        args, own = {"side": side, "part": part}, {role: w[role] for role in roles}
        call(
            "far_look",
            args,
            own | {"looks": looks[side]},
            {"out": out[part]},
            coded={"out": args | own | {"codes": looks[side]}},
        )
    dims, steps = [slots, positions, room, 32, 4], [positions * room * 128, room * 128, 128, 4, 1]
    weights = (
        (w["token"], [positions, 1], False),
        (w["position"], [0, 1], False),
        (w[on], [0, 0, 1], True),
        (w["rest"], [0, 0, 0, 1], False),
    )
    sumcheck(
        side + "_rank",
        dims,
        (out["mantissa"], steps, True),
        *weights,
        (out["rank"], steps, True),
        (w["pair"], [0, 0, 0, 0, 1], False),
    )
    dims, steps = [tokens, 2 * room, 64], [room * 128, 64, 1]
    sumcheck(
        side + "_nibbles",
        dims,
        (out["high"], steps, True),
        (out["low"], steps, True),
        (w["token"], [1], False),
        (w["position"], [0, 1], False),
        (w["position"], [0, 0, 1], False),
    )
    sumcheck(
        side + "_squares",
        dims,
        (squared[side]["scale"], steps, True),
        (squared[side]["top"], steps, True),
        (w["token"], [1], False),
        (w["position"], [0, 1], False),
    )
write()
