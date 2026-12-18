# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls in Python (cpu/TRACE.md). All but the folds of the scan follow the recipes that the rules leave."""

import numpy as np

from functions.ends import model as ends
from functions.menu.scan_far import FarSuper, counted
from functions.super.format import CHANNELS, CODE, INPUT, STATES, STREAM, WEIGHT
from functions.super.rules import Super
from plan.check import Trace, signed
from plan.program import PRIME

function, memory = None, {}


def call(name, args, bufs, config):
    global function
    if name.startswith("ends_"):
        return ends.call(name, args, bufs, config)
    if name == "super_digits":
        return np.copyto(bufs["out"], signed(bufs["elements"]), "unsafe")
    if name == "menu_turn":
        given = bufs["given"].reshape(config["cards"], config["slots"] * config["positions"], config["cards"], -1)
        return np.copyto(bufs["out"], given.swapaxes(0, 2).reshape(bufs["out"].shape))
    if "recipe" not in args and "far" in args:
        return in_order(name.removeprefix("super_"), config, dict(args), bufs)
    if "recipe" not in args:
        return globals()[name.removeprefix("super_")](config, **args, **bufs)
    function = function or (FarSuper if config.get("linked") else Super)(config, plan=False).F
    reads, writes, steps = function.recipes[args["recipe"]]
    memory.update({array.buffer: bufs[role] for role, array in (reads | writes).items() if role in bufs})
    for role, array in writes.items():
        if role not in bufs:
            memory.pop(array.buffer, None)
        Trace(function, memory).buffer(array)[:] = 0
    for array, is_table, axes, inputs, fill in steps:
        out = (trace := Trace(function, memory)).buffer(array)
        values = fill(*(trace.evaluate(a, axes) for a in inputs)).reshape(out.shape)
        out[:] = out | values if is_table else values


def in_order(name, c, args, bufs):
    """A card's slots of all cards as one text of one group (functions/menu/scan_far.py)."""
    far, cards, spans, words = args.pop("far"), c["cards"], c["positions"] // 32, c["slots"] * c["positions"] * c["heads"]
    where, one = np.argsort(counted(cards, far["chunks"]).ravel()), dict(slots=1, groups=1, heads=c["heads"] // cards)
    if "scan" in far and "steps" in bufs:
        one["finer_steps"], bufs = far["scan"], bufs | {"steps": bufs["steps"].view(np.int64)}
    if name in ("gate_fold", "skipped"):
        return globals()[name](c, **args, **bufs)

    def places(role, n):
        by_token = role == "bc" or (name, role) in (("channels", "x"), ("states", "out"))
        parts = 1 if by_token or name in ("reach", "seen") else max(n // words, 1)
        at = np.arange(n).reshape(parts, c["slots"], c["positions"] if by_token else spans, cards, -1)
        return np.moveaxis(at, 3, 1).reshape(parts, len(where), -1)[:, where].ravel()

    at = {role: places(role, a.shape[1]) for role, a in bufs.items() if role not in ("weights", "past", "before")}
    laid = bufs | {role: bufs[role][:, x] for role, x in at.items()}
    if name == "seen":
        laid |= {"past": bufs["past"].reshape(len(where), -1)[where], "units": (32 * min(spans, 32), 32 * spans)}
    globals()[name](c | one | {"positions": len(where) * c["positions"]}, **args, **laid)
    bufs["out"][:, at["out"]] = laid["out"]


def features(c, value, features):
    planes = value.reshape(c["cards"], -1, c["width"] // 32, value.size * 32 * len(CODE.coefs) // features.size)[
        ..., STREAM.bits - INPUT : STREAM.bits
    ]
    bits = (planes[..., None, :].astype(np.int64) >> np.arange(32)[:, None] & 1).reshape(
        *planes.shape[:2], c["width"], INPUT
    )
    features[:] = np.moveaxis(
        bits @ np.array(CODE.coefs, np.int64).T + np.array(CODE.constant, np.int64), -1, 2
    ).reshape(features.shape)


def by_position(c, words, *axes):
    """For each position, a view of words that lie on (card, part, slot, span, group, axes, position in the span)."""
    words = words.reshape(
        c["cards"], -1, c["slots"], c["positions"] // 32, c["groups"], *axes or [c["heads"] // c["groups"]], 32
    )
    return [words[:, :, :, i // 32, ..., i % 32] for i in range(c["positions"])]


def gate_fold(c, table, c0, coefs, weights, out, **_):
    bits = table.reshape(c["cards"], -1, weights.shape[1], 1, len(coefs)) >> np.arange(32)[:, None] & 1
    out[:] = (((bits @ coefs + c0) * weights[:, None, :, None]).sum(2) % PRIME).reshape(out.shape)


def channels(c, x, weights, out):
    last = c["heads"], CHANNELS
    sums = (x.reshape(c["cards"], 1, -1, 32, *last) * weights.reshape(c["cards"], -1, 1, 1, *last)).sum(-1)
    out[:] = (sums.swapaxes(-1, -2) % PRIME).reshape(out.shape)


def by_part(c, parts):
    """The parts' weights on (card, part, span of all texts, head, position in the span)."""
    shape = c["slots"] * c["positions"] // 32, c["heads"], 32
    own = (a.reshape(c["cards"], -1, 32).repeat(-(-np.prod(shape) // a.shape[1]), 1) for _, a in sorted(parts.items()))
    return np.concatenate([a.reshape(c["cards"], -1, *shape) for a in own], 1)


def skipped(c, skips, out, **parts):
    out[:] = (by_part(c, parts) * skips.view(np.int64).reshape(c["cards"], 1, -1, c["heads"], 32) % PRIME).reshape(
        out.shape
    )


def walked(c, steps, **parts):
    """For each position: near, far, the jump, and each part's weight."""
    steps, weights, bits = steps.astype(object), by_part(c, parts), WEIGHT.high + c.get("finer_steps", 0)
    return list(zip(*(by_position(c, a) for a in (steps % 2**bits, steps >> bits + 2, steps >> bits & 3, weights))))


def states(c, x, bc, out, **words):
    b = bc.reshape(c["cards"], 1, c["slots"], -1, c["groups"], 2, STATES)[..., :1, :].astype(object)
    out, now, later = out.reshape(c["cards"], c["slots"], -1, c["groups"], STATES), 0, 0
    for i, (x_i, others) in enumerate(zip(by_position(c, x), walked(c, **words))):
        x_i, near, far, jump, weight = (a[..., None] for a in (x_i, *others))
        now = (jump == 0) * now + (jump == 1) * later + near * x_i * b[:, :, :, i]
        later = (jump == 0) * later + far * x_i * b[:, :, :, i]
        out[:, :, i] = (weight * now).sum((1, 4)) % PRIME


def reaches(c, groups, **words):
    own = next = 0
    for j, (group, (near, far, jump, weight)) in reversed(
        list(enumerate(zip(by_position(c, groups, 1), walked(c, **words))))
    ):
        own = own + group * weight
        yield j, own, next, near * own + far * next
        own, next = (jump == 0) * own, (jump == 0) * next + (jump == 1) * own


def keys(c, out, **words):
    out = by_position(c, out)
    for j, _, _, both in reaches(c, **words):
        out[j][:] = both % PRIME


def reach(c, out, **words):
    out = by_position(c, out, c["heads"] // c["groups"], 2)
    for j, own, next, _ in reaches(c, **words):
        out[j][..., 0], out[j][..., 1] = own % PRIME, next % PRIME


def seen(c, high, low, past, before, out, upper=0, top=0, units=(1024, 0)):
    edges = (units[1] * top + units[0] * upper + 32 * high + low).reshape(-1, c["positions"] // 32, c["heads"], 2, 32)
    out[:] = ((past.reshape(-1, 1, 32) + before.reshape(2, -1)[[[0], [1]], edges].sum(3)) % PRIME).reshape(out.shape)
