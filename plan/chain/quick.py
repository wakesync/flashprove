# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Quicker forms of the chain's clear lines, for the thin program alone (spec/LONG.md, section 1)."""

from collections import Counter

from plan.closed import names


def out_of(x):
    return x["out"].get("b") if isinstance(x.get("out"), dict) else x.get("out")


def shifts(x, writers):
    """The list of shifts and the modulus, if this list is (i + shift) mod q along its last dim."""
    if x["op"] != "index" or any(x["s"]) or x["o"] or len(x["in"]) != 1:
        return
    [term], first = x["in"], writers.get(x["in"][0]["view"]["b"], [{}])[-1]
    if (
        first.get("op") == "index"
        and first["s"] == [0] * (len(x["dims"]) - 1) + [1]
        and not first["o"]
        and first["dims"] == x["dims"]
        and first["out"]["s"] == x["out"]["s"] == term["view"]["s"]
    ):
        [inner] = first["in"]
        if (
            inner | {"view": 0} == term | {"view": 0}
            and term["div"] == term["mul"] == 1
            and x["dims"][-1] <= term["mod"]
            and not inner["view"]["s"][-1]
        ):
            return inner, term["mod"]


def quicker(lines):
    buffers, writers, out, cyclic = {x["name"]: x for x in lines if x["op"] == "buf"}, {}, [], {}
    uses = Counter(name for x in lines if x["op"] != "buf" for name in set(names({**x, "data": 0})) if name in buffers)
    for x in lines:
        if x["op"] == "sum":  # A run of a table that is laid twice stands for a list of shifted numbers.
            for k, v in enumerate(x["in"]):
                if (
                    (found := cyclic.get(v.get("l", {}).get("b")))
                    and v["l"] == found[0]
                    and x["dims"] == found[1]
                    and v["ls"] == 1
                    and v["s"][1:] == [0, 0]
                    and v["s"][0] == found[3]
                    and not v.keys() & {"o", "c"}
                    and not buffers[v["b"]]["each"]
                ):
                    n, q, twice = x["dims"][0], found[3], f"twice{len(out)}"
                    out += [
                        buffers[v["b"]] | {"name": twice, "n": 2 * n * q},
                        {
                            "op": "copy",
                            "who": "v",
                            "dims": [n, 2, q],
                            "out": {"b": twice, "s": [2 * q, q, 1]},
                            "in": {"b": v["b"], "s": [q, 0, 1]},
                        },
                    ]
                    x = x | {
                        "in": [
                            *x["in"][:k],
                            {"b": twice, "s": [2 * q, 0, 1], "l": found[2], "ls": 1},
                            *x["in"][k + 1 :],
                        ]
                    }
        if found := shifts(x, writers):
            (inner, q), small, dims = found, f"shifts{len(out)}", x["dims"][:-1]
            out += [
                {"op": "buf", "name": small, "kind": "list", "n": dims[0] * dims[1], "each": False},
                {
                    "op": "index",
                    "who": "v",
                    "dims": dims,
                    "out": {"b": small, "s": [dims[1], 1]},
                    "o": 0,
                    "s": [0, 0],
                    "in": [inner | {"view": inner["view"] | {"s": inner["view"]["s"][:-1]}}],
                },
            ]
            cyclic[out_of(x)] = x["out"], x["dims"], {"b": small, "s": [dims[1], 1, 0]}, q
        if x["op"] == "sumcheck" and buffers[x["phi"]["b"]]["kind"] == "g127":
            x = x | {"summands": [s | {"in": [made(v, s, writers, uses, out) for v in s["in"]]} for s in x["summands"]]}
        writers.setdefault(out_of(x), []).append(x)
        out.append(x)
    return needed(out)


def made(view, summand, writers, uses, lines):
    """A large operand as the product that makes it, entry by entry."""

    def whole(v, op):
        [x] = own if len(own := writers.get(v.get("b"), [])) == 1 else [{}]
        return (
            x.get("op") == op
            and not x.get("add")
            and x["dims"] == dims
            and uses[v["b"]] == 2
            and x["out"] == {key: v[key] for key in v if key not in ("secret", "pow")}
            and x
        )

    dims = [d["n"] for d in summand["dims"]]
    if (
        "b" not in view
        or view["secret"]
        or view["pow"] != 1
        or len(dims) != 3
        or not (x := whole(view, "sum"))
        or x["scale"] != 1
    ):
        return view
    factors = [{"base": y["base"], "in": y["in"]} if (y := whole(v, "power")) else v for v in x["in"]]
    made_at = {id(y): i for i, y in enumerate(lines)}
    if any(made_at[id(writers[b][-1])] > made_at[id(x)] for b in names(factors) if b in writers):
        return view
    return {"has": [0, 1, 2], "each": True, "made": factors}


def needed(lines):
    """Without the plain lines that nothing reads."""
    read, kept = set(), []
    for x in reversed(lines):
        if (
            x["op"] in ("sum", "power", "index", "copy", "const", "zero", "eq")
            and x["who"] == "v"
            and out_of(x) not in read
            or x["op"] == "buf"
            and x["name"] not in read
        ):
            continue
        read.update(names({**x, "data": 0}))
        kept.append(x)
    return kept[::-1]
