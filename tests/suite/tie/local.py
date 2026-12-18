# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The lines that send nothing: what they write has the highest level of what they read."""

from flow import lg

PUBLIC, SIGNS, WORDS, SECRET, MASKS = range(5)  # the levels of the pass on secrecy
WHOLE = "advice bitsum deal digitfold forward hot lay limbsums parities planes raise restsums ring scatter subsets transpose trees windows formula tapes"
ADDING = "bitsum", "digitfold", "ring", "subsets", "trees"


def runs(x, cards):
    """The runs that a line reads, by field and length, and the length of the run that it writes."""
    n = x.get("n")
    match x["op"]:
        case "spread":
            return {"in": cards * n}, n
        case "binary":
            return {"in": n}, n * x["width"]
        case "unpack":
            return {"in": n}, 128 * n
        case "spell":
            return {"in": n, "w": 16}, n
        case "tobits" | "limbs":
            return {"in": n}, None
        case "lift":
            return {"in": n, "w": 128}, n
        case "recast":
            return {"in": n}, 4 * n
        case "eq":
            return {"r": lg(n)}, n
        case "unroll":
            return {"in": None}, n
        case "products":
            return {"in": n * x["run"], "x": 5}, n
        case "weigh":
            return {"in": None, "w": 8 * x["len"]}, n
        case "bitweights":
            return {"bits": None, "w": None}, n
        case "pick":
            return {"in": None, "table": None}, n
        case "lanefolds":
            return {"planes": None, "w": None}, 32 * x["A"] * x.get("folds", 1)
        case "values":
            return {"planes": x["places"] * x["R"]} | dict.fromkeys({"gate"} & x.keys(), 1), 32 * x["places"] * x[
                "slots"
            ]
        case "digitsum":
            return {"in": 32 * x["A"] * x["chunks"], "wa": None, "wl": None}, 22 * x["chunks"]
        case "powers":
            return {"w": x["t"], "x" if x.get("x") else "pos": x["t"]}, x["len"]
        case "count":
            return {"in": n, "values": x["m"]}, x["m"]


def part(flow, p):
    if "blocks" in p:
        return max((flow.read_run(q["b"]) for q in p["blocks"]), default=0)
    return flow.read(p, (p["rows"] - 1) * p["stride"] + p["len"])


def step(state, flow, x, secrecy):
    op, read, write = x["op"], flow.read, flow.write
    some = lambda *keys: [read(x[key]) for key in keys if key in x]
    parts = lambda: [part(flow, p) for p in x["parts"]]
    if found := runs(x, flow.cards):
        level = max(read(x[key], n) for key, n in found[0].items())
        write(x["out"], level, found[1], op == "count" or op == "powers" and x["add"])
    elif op == "words":
        write(x["out"], WORDS * secrecy, x.get("n"))
    elif op == "evaluate":
        write(x["answers"], max(read(x["tail"]), *parts()), 2 * sum(p["rows"] for p in x["parts"]))
    elif op == "foldrows":
        write(x["out"], max(*some("w", "tail"), *parts()), 2 * x["n"] // flow.cards, x["add"])
    elif op == "early":
        for key in ("out", "rest") * ("out" in x):
            write(x[key], max(read(x["w"]), *parts()), None, True)
    elif op == "gram":
        chunks, rows = x["J1"] * x["J2"], x["R"]
        level = max([read(x["planes"], chunks * x["A"] * rows), *some("psi", "mix")])
        if "L" in x:
            write(x["L"], level, chunks * (160 * -(-rows // 16) * 16 if "period" in x else rows * 128))
        for claim in x["claims"]:
            write(claim["z"], max(level, read(claim["wa"], x["A"]), read(claim["wl"], 32)), chunks * rows)
    elif op == "sums":
        levels = [read(t["planes"], t["places"] * t["R"]) for t in x["tables"]]
        for t, level in zip(x["tables"], levels):
            "G" in t and write(t["G"], level, t["R"] ** 2)
        for key in {"out", "held"} & x.keys():
            write(x[key], max(*some("matrix", "upper"), *levels))
    elif op == "matrix":
        flow.level[x["out"]] = SIGNS * (secrecy and "signs" in x)
    elif op == "bitproduct":
        for t in x["tables"]:
            write(t["L"], read(t["planes"]))
        write(x["out"], max(read(t["planes"]) for t in x["tables"]))
    elif op == "divide":
        level = read(x["in"], x["count"] * x["n"])
        write(x["out"], level, x["count"] * x["width"])
        if secrecy and x["by"]["b"].startswith("prime.") and x["count"] == 1:
            state.notes["residues for the advice test are taken as public"] += 1
            level = PUBLIC
        write(x["rest"], level, x["count"])
    elif op == "gather":
        for t in x["terms"]:
            "sums" in t and write(t["sums"], max(read(b) for b in state.names(t) if b != t["sums"]))
        write(x["out"], max(map(read, state.names(x["terms"]))), 127)
    elif op == "planes" and secrecy:
        for k, b in enumerate(x["out"]):
            write(b, PUBLIC if k else SIGNS)
    elif op in WHOLE.split():
        outs = [x[key] for key in ("out", "sums", "constant") if key in x]
        level = max(map(read, {*state.names(x)} - {*state.names(outs)}), default=0)
        for out in outs:
            for v in out if isinstance(out, list) else [out]:
                write(v, level, None, op in ADDING)
    else:
        state.fault("an instruction that this test doesn't know", x)
