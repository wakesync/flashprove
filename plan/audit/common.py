# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Constants, marks and small readers of lines that all parts of the audit share."""

from collections import namedtuple
from math import ceil, prod
from pathlib import Path
from secrets import randbits
from types import SimpleNamespace

PRIME = 2**128 - 9 * 2**32 + 1
# Tests on random numbers go modulo a prime that is drawn anew.
SMALL = next(n for n in iter(lambda: 2**30 + randbits(30), 0) if all(n % d for d in range(2, 2**16)))
LATE_COINS, LATE_PRIMES = 2**125, 2**117.8
TOY_DISTANCE = 816  # pretended
SLACK = 1024
FIXED, LONG = (Path(__file__).parents[1] / name for name in ("fixed.txt", "long/own.py"))  # The second may be missing.
MOST_WORK = 28  # bits
TARGETS = 128, 119.5  # a round, and all rounds, with their work


Mark = namedtuple("Mark", "kind name time")  # what an entry depends on, and the line that made it
TOLD = Mark("told", "", 0)
COINS = "rule", "pair", "vector"
ADVICE = "advice.", "tails."
FRESH, SEALED, IN_G, SPENT = range(
    4
)  # Clients learn sealed masks, and columns show some of the rows g' and g''.
ONLY_READ = {
    "in",
    "tail",
    "parts",
    "pieces",
    "planes",
    "masks",
    "pads",
    "values",
    "at",
    "verdicts",
    "dims",
    "s",
    "data",
}
OPEN = {
    *"const zero sum copy index eq bitweights powers spread unroll windows weigh at clear transpose coins coinbits draw bytes matrix"
    " forward planes layout prime spell words pick scatter hot exponents order power tobits".split()
}
SCHEDULE = (
    "batch layout work send commit given open bitcommit bitfold bitopen bitend foldcommit foldopen foldweigh prime once tie sumcheck lanes handover check"
    " input reveal".split()
)
TESTED = "bits work rounds blocks count stacks n t cell tails points rows first keep stack start woven cosets kind spans vocabulary marked prompt least more used total".split()
CHAIN, RING = (2**-8 + 2**-10 + 2**-11) ** 16, 2**-121.9  # the errors of PROTOCOL.md, section 6's tests


def small(c):
    """The verifier's number nearest to 0, modulo SMALL."""
    return ((int(c) + PRIME // 2) % PRIME - PRIME // 2) % SMALL


def pad(tails):
    return max(16, tails // 256)


def need(condition, complaint):
    if not condition:
        raise AssertionError(complaint)


def sides(op):
    return [None] if op == "buf" else ["v", "pv", "c", *"p" * (op not in (*SCHEDULE, "clear", "bind", "tapes", "order"))]


def unescaped(path):
    """The machines and Python read escapes and carriage returns in unlike ways."""
    with open(path, "rb") as file:
        return b"\r" not in next(file) and not any(b"\\" in x or b"\r" in x for x in iter(lambda: file.read(2**24), b""))


def keyed_once(pairs):
    need(len(found := dict(pairs)) == len(pairs), "a key comes twice")
    return found


def kept(method):
    """A cache that goes with its object."""

    def call(self, *args):
        known = vars(self).setdefault(method.__qualname__, {})
        if args not in known:
            known[args] = method(self, *args)
        return known[args]

    return call


def written(x):
    """Any buffer that a line may write is among these."""
    if isinstance(x, dict):
        x = (
            [x["bufs"][role] for role in x["writes"]]
            if x.get("op") == "call"
            else [x[key] for key in x.keys() - ONLY_READ]
        )
    return [name for y in x for name in written(y)] if isinstance(x, list) else [x]


def factors(line):
    return (
        line["in"]
        if line["op"] == "sum"
        else [x for s in line.get("summands", ()) for x in s["in"] if not x.get("secret")]
    )


def plain(line, views, zeros, coins):
    """No factor of the verifier's is 0, and no coin is spread out."""
    op = line["op"]
    if line["who"] != "p":
        offset = op == "sum" and line["add"] and line["tag"].endswith("advice") and not views[1:]
        need(
            not any(x["b"] in zeros for x in views)
            and (op != "sum" or not views or int(line["scale"]) % PRIME or offset),
            "a factor is 0",
        )
        need(
            op != "copy" or line["in"]["b"] not in coins or any(line["in"]["s"]) or prod(line["dims"]) == 1,
            "a coin is repeated",
        )
    zeros -= {x for x in written(line) if isinstance(x, str)} if zeros else set()
    if op == "zero" and not line["out"].startswith(("phi.", "weights.", "nothing.", "owed.")):
        zeros.add(line["out"])


def numbering(line):
    """How a line numbers its tables' places. No number may have two."""
    block, count = line["block"], 0
    tables = [[t[key] for key in ("first", "J1", "A", "J2")] for t in line["tables"]]
    for first, J1, A, J2 in sorted(tables):
        need(first == count, "the tables' numbers don't follow one another")
        count += J1 * J2 * ceil(A / block) * block
    need(count <= (numbers := line["numbers"]), "a table passes its tick's numbers")
    return SimpleNamespace(
        block=block, tables=tables, count=numbers, ragged=numbers > sum(J1 * A * J2 for _, J1, A, J2 in tables)
    )


def named(x):
    return (
        [name for key, y in (x.items() if isinstance(x, dict) else enumerate(x)) if key != "data" for name in named(y)]
        if isinstance(x, (dict, list))
        else [x]
    )


def spots(x):
    """The views in a line, and its other words as views."""
    if isinstance(x, dict):
        return [x] * ("b" in x) + [y for key, z in x.items() if key not in ("b", "data") for y in spots(z)]
    return [y for z in x for y in spots(z)] if isinstance(x, list) else [{"b": x}] * isinstance(x, str)


def heard(x, trees, sizes={}):
    """What a thin program must repeat. An honest yes can't show that it asks for less."""
    if x["op"] == "turns":
        return [("turns", x["fill"], x["work"])] * x["n"]
    if x["op"] == "lateturns":
        return [("turns", n, x["work"]) for count, n, _ in x["turns"] for _ in range(count)]
    if x["op"] == "latetape":
        x = {"op": "check", "who": "v", "n": sizes[x["outs"][0]]}
    named = [trees.setdefault(y["tree"], len(trees)) for y in (x, *x.get("roots", ())) if "tree" in y]
    return (
        [(x["op"], named, x["who"].strip("p"), *(str(x.get(key)) for key in TESTED))]
        if x["op"] in SCHEDULE
        else []
    )
