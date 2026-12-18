# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Cuts one step of the writer out of a proof's program: the calls that lead from tokens to logits, on a few rows.

    python3 run/step.py PROGRAM OUT [ROWS]

The calls keep their arguments, so the step of an honest program computes what it proves. Those that look at earlier
positions give way to forms with a cache (writer/seats.h). build/write repeats it.
"""

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import own
from functions.ends.gumbel import UNIT
from functions.ints.joined import WARMTH_BITS

# The new name and the roles that stay. Without a name the call is left out.
CACHED = {
    "ends_tokens": ("write_tokens", "out"),
    "ends_question": (),
    "ends_noise": ("ends_pick", "table logits"),
    "ints_attend": ("ints_cached_attend", "q k v o"),
    "exact_attend": ("exact_cached_attend", "q k v sources awake out"),
    "scan_scan": ("cached_scan", "in gain factor z x bc step bias rate x_taps x_bias bc_taps bc_bias skip out"),
    "far_attend": ("cached_far_attend", "q k v sources far out"),
    "super_conv": ("cached_super_conv", "sums taps bias note exponents"),
    "super_steps": ("cached_super_steps", "sums exponents scale bias rate skip floor gain skips steps"),
    "super_scan": ("cached_super_scan", "x bc steps skips y"),
    "super_gate": ("super_gate", "gain y z scale note"),
    "super_average": ("cached_super_attend", "q k v o"),
    "super_routed": ("cached_super_routed", "latent choice share w_up w_grade w_down gathered"),
}
LONG = {
    "ints_cross": (),
    "ints_back": (),
    "ints_project": ("ints_project", "features wq wk wv first_k first_v q k v"),
    "whole_attend": ("cached_whole_attend", "q k v o"),
}
DEALT = LONG | {  # a class's rooms past a chunk
    "menu_move": (),
    "menu_turn": (),
    "super_blend": ("cached_super_joined", "q k v o"),
    "cold_project": ("ints_project", "features wq wk wv first_k first_v q_sum k v"),
}
JOINED = {"super_average": "sums", "super_blend": "mix"}  # It takes over the roles of the call that wrote this one.
PLACED = "write_tokens", "ints_project", "exact_turn", "cached_warm"  # The first gives each row's position to the others.
HEADS = {"ends_exact_margins": "exact_logits"}  # The proofs lay no logits of this function.
LAST = "ends_noise", *HEADS
SERVED = "ints", "super", "menu", "exact"
SERVED += ("hybrid",)  # as sites name it
SMALL, LARGE, ROOMY, AHEAD = 2**20, 2**30, 40e9, 3


def read(path, last=LAST):
    """The header, buffers and calls, up to the first of these."""
    lines, buffers, calls = open(path), {}, []
    header = json.loads(next(lines))
    for text in lines:
        if text.startswith('{"op":"buf"'):
            buffers |= {(line := json.loads(text))["name"]: line}
        elif text.startswith(('{"op":"call"', '{"op":"const"', '{"op":"layout"')):
            calls.append(line := json.loads(text))
            if line.get("name") in last:
                break
        elif (out := re.search(r'"out":(?:\{"b":)?"([^"]*)"', text)):
            buffers[out[1]]["by"] = "another instruction"
    # What was dropped and made again (plan/remake.py) is kept instead.
    for line in (line for line in calls if "bufs" in line):
        line["bufs"] = {role: re.sub(r"_\d+$", "", b) if "by" in buffers[b] else b for role, b in line["bufs"].items()}
    return header, buffers, calls


def exact_head(buffers, rows, noise, margins):
    args, reads = margins["args"], {
        role: margins["bufs"][role] for role in ("in", "gain", "factor", "weights") if role in margins["bufs"]
    }
    buffers["logits"] = {
        "op": "buf",
        "name": "logits",
        "kind": "list",
        "each": True,
        "n": args["slots"] * rows * args["lines"],
    }
    return [
        margins | {"name": HEADS[margins["name"]], "bufs": reads | {"logits": "logits"}, "writes": ["logits"]},
        noise
        | {
            "name": "ends_noise",
            "args": args | {"width": 32, "unit": UNIT},
            "bufs": noise["bufs"] | {"logits": "logits"},
        },
    ]


def by_rows(calls):
    """Long requests have q, k, v and o on the cards of their heads. Here they lie on those of their rows."""

    def other(name, role, line):
        return next(
            (x["bufs"] for x in calls if x.get("name") == name and x["bufs"].get(role) == line["bufs"].get(role)), {}
        )

    for line in calls:
        if line.get("name") == "ints_project":
            line["bufs"] |= other("ints_cross", "q_sum", line)
            line["args"].pop("far")
        elif line.get("name") == "ints_attend":
            args = line["args"]
            args["scale"] = [x >> sum(map(args.get("join", {}).get, ("live", "finer"), (0, 0))) for x in args["scale"]]
            line["bufs"]["o"], line["name"] = other("ints_back", "code", line)["o"], "whole_attend"


def in_place(calls):
    """In a class's rooms past a chunk, tokens cross between cards. Here a text stays on its card."""
    same = {x["bufs"]["out"]: x["bufs"]["given"] for x in calls if x.get("name") in ("menu_move", "menu_turn")}
    for line in (line for line in calls if "bufs" in line):
        line["bufs"] = {role: same.get(b, b) for role, b in line["bufs"].items()}
        far = line["args"].pop("far", None)
        if line["name"].startswith("super_") and far and far.keys() - {"chunks"}:
            line["args"]["far"] = {key: x for key, x in far.items() if key != "chunks"}


def as_planes(calls, buffers, config, n):
    """There ints has the rule of functions/planes, whose calls serve it."""
    chunk, join, warmth = config["positions"], config["join"], config.pop("warmth", None)
    for line in list(calls):
        args, bufs, own = line.get("args"), line.get("bufs"), join.get("own", 1)
        if line.get("name") == "ints_joined":
            assert own == 2 * join.get("parts", 1) and "joined" not in args, "the writer has no form of these segments"
            args["scale"] = [x >> join["live"] + join["finer"] for x in args["scale"]]
            args |= {"chunk": chunk // own, "within": own * (n if "k0" in bufs else 1), "from": chunk}
            args["join"] = join | {"weights": [1 << e for e in range(join["live"], -1, -1)]}
            line["name"], config["by_heads"] = "whole_attend", True
        elif line.get("name") == "ints_project" and "wq" in bufs:
            q = args["q"]
            args["q"] = q | {"shift": q["shift"] - WARMTH_BITS}
            if not args["rotary"]:
                sums = bufs.setdefault("q_sum", bufs["q"] + "/sum")
                buffers.setdefault(sums, buffers[bufs["q"]] | {"name": sums, "digits": 3})
                warm = {"args": q | {"warmth": warmth}, "bufs": {"q_sum": sums, "q": bufs["q"]}, "writes": ["q"]}
                calls.insert(calls.index(line) + 1, line | warm | {"name": "cached_warm"})
                line |= {"name": "cold_project", "writes": sorted({*line["writes"], "q_sum"})}


def one_scan(calls):
    """The scan in bf16 takes over the roles of the calls ahead of it."""
    for line in (x for x in calls if x.get("name") == "scan_scan"):
        for role, prefix in ("x", "x_"), ("bc", "bc_"), ("key", ""), ("z_cells", ""):
            first = next(x for x in calls if line["bufs"][role] in uses(x)[1])
            line["bufs"] |= {prefix + name: b for name, b in first["bufs"].items()}


def cached(line, forms, placed):
    if line["op"] != "call" or not (new := forms.get(line["name"], (line["name"], " ".join(line["bufs"])))):
        return line if line["op"] == "const" else None
    bufs = {
        role: b
        for role, b in line["bufs"].items()
        if role in new[1].split() and role not in ("layout", "last", "prime", "carries")
    }
    bufs |= {role: role for role in placed if new[0] in PLACED}
    args = {key: x for key, x in line["args"].items() if key != "if"}
    return {
        "op": "call",
        "who": "p",
        "name": new[0],
        "args": args,
        "bufs": bufs,
        "writes": [role for role in line.get("writes", []) if role in bufs] + [*placed] * (new[0] == PLACED[0]),
    }


def uses(line):
    """What it reads and what it writes."""
    if line["op"] != "call":
        return set(), {line["out"]}
    return tuple(
        {b for role, b in line["bufs"].items() if (role in line.get("writes", ())) == written}
        for written in (False, True)
    )


def size(b):
    return b["n"] * (2 if "bf16" in b else b.get("digits", 1))


def cut(path, rows=256):
    header, buffers, calls = read(path)
    one_scan(calls)
    if calls[-1].get("name") in HEADS:
        calls[-2:] = exact_head(buffers, header["config"]["positions"], *calls[-2:])
    assert calls[-1].get("name") == "ends_noise", "the writer has no form of this head"
    for line, role in ((x, JOINED[x["name"]]) for x in calls if x.get("name") in JOINED):
        line["bufs"] = (
            next(x["bufs"] for x in calls if x.get("bufs", {}).get(role) == line["bufs"][role]) | line["bufs"]
        )
    if dealt := (config := header["config"]).pop("dealt", False):
        as_planes(calls, buffers, config, dealt)
        in_place(calls)
        config |= {"spread": False, "longest": dealt * config["positions"], "chunk": config["positions"]}
    if long := config.pop("spread", False):
        by_rows(calls)
        config |= {"by_heads": True, "longest": header["cards"] * config["positions"]}
    if far := config.pop("chunks", False):
        config |= {"by_heads": True, "longest": config["length"], "chunk": config["positions"]}
    for name, words in (placed := {"places": 1} | ({"heats": 2} if far else {})).items():
        n = words * config["slots"] * config["positions"]
        buffers[name] = {"op": "buf", "name": name, "kind": "list", "each": True, "n": n}
    forms = CACHED | (LONG if long else DEALT if dealt else {})
    *calls, last = filter(
        None, (cached(line, forms, placed) for line in calls if not line.get("args", {}).get("ahead"))
    )
    needed, kept = uses(last)[0], [last]
    for line in reversed(calls):
        if line.get("name") != "await" and (written := uses(line)[1]) & needed:
            needed = needed - (written if line.get("name") != "ints_ones" else set()) | uses(line)[0]
            kept.insert(0, line)
    assert not needed, f"no call writes {needed}"
    assert header["name"] in SERVED and not any(
        "gained" in line.get("name", "") for line in kept
    ), "the writer doesn't serve this function"
    assert not any("by" in buffers[b] for line in kept for b in uses(line)[0]), "calls alone don't make the logits"

    fetches = {line["bufs"]["out"]: line for line in kept if line.get("name") == "fetch"}
    crowded = sum(size(buffers[b]) for b in fetches if buffers[b].get("each")) > ROOMY or header["toy"]
    small = 4096 if header["toy"] else SMALL
    groups, named = [], dict.fromkeys(fetches)
    for line in (line for line in kept if line.get("name") != "fetch"):
        read_here, written = uses(line)
        for b in written - named.keys() if line["op"] == "call" else ():
            each = line["args"]["rows"] * line["args"].get("parts", 1) if dealt and {"slots", "rows"} <= line["args"].keys() else config["positions"]
            tokens = line["args"].get("slots", config["slots"]) * each // (1 if line["name"] == "hybrid_add" else line["args"].get("parts", 1))
            assert buffers[b]["each"] and buffers[b]["n"] * rows % tokens == 0, f"{b} doesn't go by rows"
            buffers[b] = {key: x for key, x in buffers[b].items() if key != "whole"} | {
                "n": buffers[b]["n"] * rows // tokens
            }
        named |= dict.fromkeys(sorted(written))
        if "slots" in line.get("args", ()):
            line["args"] |= {"first": 0, "skip": 0, "slots": 1, "rows": rows}
        own_fetches = [fetches.pop(b) for b in sorted(read_here) if b in fetches]
        for fetch in own_fetches:
            b = buffers[fetch["bufs"]["out"]]
            fetch["args"]["stay"] = (
                size(b) < small or bool(b.get("each")) and (not crowded or line["name"] == "ends_lines")
            )
        early = [
            f
            for f in own_fetches
            if not (b := buffers[f["bufs"]["out"]]).get("each") and not f["args"]["stay"] and size(b) < LARGE
        ]
        groups.append(([f for f in own_fetches if f not in early], [f | {"name": "await"} for f in own_fetches], line))
        if early:  # These come beside earlier calls.
            ahead = [g for g in groups if any(not a["args"]["stay"] for a in g[1])]
            ahead[max(len(ahead) - 1 - AHEAD, 0)][0].extend(early)
    config = config | {"slots": 1, "positions": rows, "rows": 0, "longest": config.get("longest", config["positions"])}
    header = {key: header[key] for key in ("format", "name", "cards", "toy")} | {"config": config}
    return [
        header,
        *(buffers[b] for b in named),
        *(line for fetched, awaited, call in groups for line in (*fetched, *awaited, call)),
    ]


def write(path, out, rows=256):
    with open(out, "w") as file:
        file.writelines(json.dumps(line, separators=(",", ":")) + "\n" for line in cut(path, int(rows)))


if __name__ == "__main__":
    write(*sys.argv[1:]) if sys.argv[2:] else own.usage(__doc__)
