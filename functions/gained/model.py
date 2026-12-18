# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls that follow no recipe. See FUNCTION.md."""

import numpy as np

from functions.ends import model as ends
from functions.gained.format import CAP, INNER_CODE, OUTER_CODE, STREAM


def curve_at(raw):
    """The value, the planes, the slope and the lever."""
    piece = np.searchsorted(CAP.curve["starts"], raw >> CAP.cut, "right") - 1
    start, code, slope, zero, lift = (np.array(x)[piece] for x in CAP.curve.values())
    offset, level = raw - (start << CAP.cut), (piece == 0) | (piece == len(CAP.curve["starts"]) - 1)
    lever = np.where(level, 0, start) + (offset >> CAP.cut) % 2**CAP.read - zero
    return (
        slope * lever + lift,
        [*ends.bits(offset, CAP.fields["offset"]), *ends.bits(code, CAP.fields["marks"])],
        slope,
        lever,
    )


def logits(args, X=None, weights=None, logits=None, **curve):
    if args["capped"]:
        X = X.reshape(len(X), -1, args["rows"], args["length"])[:, args["first"] :][:, : args["slots"]]
        sums = X.astype(np.int64) @ weights.reshape(-1, args["length"]).T.astype(np.int64)
    else:
        sums = np.zeros((len(curve["slope"]), args["slots"], args["rows"], args["lines"]), np.int64)
    value, planes, slope, lever = curve_at(sums)
    if args["capped"]:
        ends.as_logits(args, logits)[:] = args["gain"] * value
    if curve:

        def own(a):
            return a.reshape(len(a), -1, a.size * sums[0, 0].size // curve["slope"].size)[:, args["at"] :][
                :, : args["slots"]
            ]

        ends.lay(table := np.zeros(own(curve["table"]).shape, np.uint32), planes, 4)
        for role, x in dict(table=table, slope=slope, lever=lever).items():
            own(curve[role])[:] = x.reshape(own(curve[role]).shape)


def cap_row(args, X, lines, table, slope, lever):
    X = X.reshape(slope.size, -1).astype(np.int64)
    lines = lines.reshape(-1, X.shape[1])[args.get("line", slice(None))]
    _, planes, slope.flat, lever.flat = curve_at(args["capped"] * (X * lines).sum(1))
    ends.lay(table, planes)


def features(args, value, features):
    code = INNER_CODE if args["code"] == "inner" else OUTER_CODE
    count = features.size // len(code.coefs)
    bits = ends.planes_of(value, count, STREAM.bits, value.size * 32 // count // STREAM.bits)[-code.bits :].astype(
        np.int64
    )
    made = (np.array(code.coefs) @ bits + np.array(code.constant)[:, None]).reshape(len(code.coefs), -1, args["width"])
    features[:] = made.swapaxes(0, 1).reshape(features.shape)
