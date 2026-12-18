# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The check of an index's seal (plan/indexer.py). It is short enough to be read as a whole."""

import json
from itertools import accumulate
from types import SimpleNamespace

import numpy as np

from plan.audit.common import PRIME, SLACK, need
from plan.named import tagged

SOURCES = {"index/matrices": "matrix", "index/tape": "file", "index/steps": "bytes"}


def walk(view, dims):
    return (view.get("o", 0) + sum(s * i for s, i in zip(view["s"], np.indices(dims), strict=True))).ravel().tolist()


def findings(path):
    first, _, body = open(path, "rb").read().partition(b"\n")
    header, lines = json.loads(first), [*map(json.loads, body.splitlines())]
    sizes = {x["name"]: x.get("n") for x in lines if x["op"] == "buf"}
    seen = [x for x in lines if "v" in x.get("who", "")]
    of = lambda op, **values: [x for x in seen if x["op"] == op and x | values == x]
    need(
        header["format"] == 4
        and of("once", stack="index") == seen[:1] == of("once")
        and of("given", stack="index", tails=0) == of("given")
        and {x["op"] for x in seen} <= {*"once given matrix zero weighindex sum check".split()},
        "the check has another form",
    )
    need(header.get("described", header["index"]).endswith(f", laid as {tagged(body)}"), "the frame names another check")
    fixed = {
        x["out"]: (x["slots"], *(d[key] for d in x["dealings"] for key in ("k", "block")), x["range"], x["fixed"])
        for x in of("matrix")
        if "signs" not in x
    }
    (given, cards), public = (sorted(of("given"), key=lambda x: x["start"]), header["cards"]), {}
    need(
        given
        and [*accumulate((x["rows"] for x in given), initial=0)] == [*(x["start"] for x in given), given[0]["total"]],
        "a commitment is left out",
    )
    for x in given:
        entries = 2 * x["rows"]
        whole = lambda y, view: "l" not in view and walk(view, y["dims"]) == [*range(entries)]
        sums = [y for y in of("sum", add=True) if len(y["in"]) == 1 and whole(y, y["in"][0]) and whole(y, y["out"])]
        less = [y for y in sums if y["scale"] == -1 and y["in"][0]["b"] == x["answers"]["b"]]
        weighed = less and of("weighindex", out={"b": (true := less[0]["out"]["b"])}, rows=x["rows"], z=x["z"])
        need(weighed and not {"c"} & (less[0]["out"].keys() | less[0]["in"][0].keys()), "a commitment isn't compared")
        moved = [y for y in sums if y["scale"] == 1 and y["in"][0]["b"] == true and "c" not in y["in"][0]]
        need(
            len(moved) == 1
            and moved[0]["out"].get("c", entries * (cards == 1)) == entries
            and of("check", n=cards * entries, **{"in": {"b": (gap := moved[0]["out"]["b"])}})
            and sizes[gap] == cards * entries
            and [y["op"] for y in seen if gap in json.dumps(y)] == ["zero", "sum", "check"]
            and [y["op"] for y in seen if true in json.dumps(y)]
            == ["zero", *["weighindex"] * len(weighed), "sum", "sum"]
            and [y["op"] for y in seen if x["answers"]["b"] in json.dumps(y)] == ["given", "sum"]
            and [y["op"] for y in seen if f'"{x["z"]["b"]}"' in json.dumps(y)]
            == ["given", *["weighindex"] * len(weighed)],
            "some answers aren't tested",
        )
        need(
            all(SOURCES[x["keep"]] in y for y in weighed)
            and all(cards * y["len"] == x["len"] and t["len"] <= y["len"] for y in weighed for t in y["tensors"]),
            "a row is longer than its code allows",
        )
        places = [(t["row"], t["first"], t["len"], t["pitch"]) for y in weighed for t in y["tensors"]]
        public[x["keep"]] = *map(x.get, ("start", "rows", "total", "n", "len")), places
    need(len({*fixed.values()}) == len(fixed), "a matrix comes twice")
    rate = given[0]["len"] / given[0]["n"]
    alpha = (1 + 1 / SLACK) * rate**0.5
    error = 2 * ((alpha - rate) / (alpha**2 - rate) * given[0]["len"] / PRIME) ** 2
    weighed = of("weighindex")
    return SimpleNamespace(
        header=header,
        index={fixed[x["matrix"]]: (i, x["bits"], x["block"]) for i, x in enumerate(weighed) if "matrix" in x},
        public=public,
        words=set(),
        bits=set(),
        codes=set(),
        once="index",
        proves=False,
        steps=[(x["bytes"], x["height"] * x["width"]) for x in weighed if "bytes" in x],
        second=None,
        compares=next((((x["file"],), x["gates"], x["bits"]) for x in weighed if "file" in x), {}),
        rules=0,
        errors=np.array([[error, error]]),
        distance=0,
        ticks=0,
        trees=len(given),
        roots=0,
    )
