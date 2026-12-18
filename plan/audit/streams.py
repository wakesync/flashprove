# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Follows every entry of the prover's secret streams to the one thing that it hides (spec/SECURITY.md, section 6)."""

from math import inf, prod

import numpy as np

from plan.audit import common
from plan.audit.common import FRESH, IN_G, SEALED, SPENT, named, need, written

FACTORS = "coins.", "powers ahead.", "weights."


def others_read(x):
    """What a line reads where no masks belong."""
    if not isinstance(x, dict):
        return [name for y in x for name in others_read(y)] if isinstance(x, list) else []
    keys = "values", "at", "in" * (x.get("op") != "send"), "parts" * (x.get("op") not in ("commit", "open"))
    return [name for key in x.keys() - {"data"} for name in (named if key in keys else others_read)(x[key])]


class Secrets:
    """Masks, tails, salts and filler are independent if no two of them share an entry of a stream, and nothing changes one."""

    def __init__(self, cards, buffers):
        self.cards, self.buffers = cards, buffers
        self.users = {(True, 0): "filler"}
        self.states, self.labels = (
            {},
            {},
        )  # by buffer: of a proof's own entries, on (card, entry); of the streams that serve many proofs
        self.pads, self.answered = (
            {},
            [],
        )  # the streams and sizes of a copy's pads, by buffer, and as its answers read them
        self.sums = {}  # buffer -> the lines that have written it since it got masks
        self.made, self.changed = {}, set()  # what has masks and is neither committed nor sent -> the places of copies
        self.read, self.rows, self.begun = set(), set(), False  # streams that sums have read; those in commitments
        self.drawn = set()  # copies of coins

    def claim(self, own, label, user):
        """A stream of the proof's own key, or of the weights' keys."""
        need(
            type(label) is int and 0 <= label < 2**53 and self.users.setdefault((own, label), user) == user,
            "a secret stream is used twice",
        )

    def blank(self, name, value):
        return np.full((self.cards if self.buffers[name].get("each") else 1, self.buffers[name]["n"]), value, np.int8)

    def step(self, view):
        """From one card's entries to the next's."""
        return view.get("c", 0) + self.buffers[view["b"]]["n"] * self.buffers[view["b"]].get("each", False)

    def entries(self, view, dims, cards):
        card, *index = np.indices([cards, *dims], sparse=True)
        at = view.get("o", 0) + sum(s * i for s, i in zip(view.get("s", [1]), index, strict=True))
        own = at + view.get("c", 0) * card
        need(
            "l" not in view and (own >= 0).all() and (own < self.buffers[view["b"]]["n"]).all(),
            "masks may lie outside their buffer",
        )
        return (at + self.step(view) * card).ravel()

    def take(self, view, dims, cards, before=(FRESH,), after=SPENT):
        need(view["b"] in self.states, "a mask or tail isn't drawn for this proof")
        state, at = self.states[view["b"]].ravel(), self.entries(view, dims, cards)
        need(np.isin(state[at], before).all() and np.diff(np.sort(at)).all(), "a mask or tail is used twice")
        state[at] = after

    def for_rounds(self, view, n):
        need(not self.step(view), "the masks of a sum-check differ by card")
        self.take(view, [n], 1)

    def span(self, view, dims):
        steps = [s * (n - 1) for s, n in zip([*view.get("s", [1]), view.get("c", 0)], [*dims, self.cards])]
        first = view.get("o", 0) + sum(s for s in steps if s < 0)
        return (0, inf) if "l" in view else (first, first + sum(map(abs, steps)) + 1)

    def watch(self, line):
        """Masks reach a seal, a commitment or a message as they are. Only tails and g meet factors, behind their roots."""
        op, out, copied = line["op"], line.get("out"), False
        if op in ("sum", "copy", "unpack"):
            inputs = [x["b"] for x in (line["in"] if op == "sum" else [line["in"]])]
            own, made = ([x for x in inputs if x in kind] for kind in (self.states, self.made))
            self.drawn |= {out["b"]} if op == "copy" and inputs[0].startswith("coins.") else set()
            if own or made:
                copied, others = len(inputs) == 1, [x for x in inputs if x not in self.rows]
                need(
                    line.get("scale", 1) == 1
                    and "prime" not in line
                    and (copied or len(inputs) == 2 == 2 * len(others) and (others[0].startswith(FACTORS) or others[0] in self.drawn))
                    and not (self.begun and (copied and line.get("add") or made and (self.made[made[0]] or made[0][:5] != "rest."))),
                    "masks are read in another way",
                )
                self.read.update(own)
                self.made.setdefault(out["b"], [])
                self.changed |= set() if others else {out["b"]}  # Only a message takes committed rows.
        else:
            read = [x for role, x in line["bufs"].items() if role not in line["writes"]] if op == "call" else others_read(line)
            need(not any(x in self.states or x in self.made for x in read), "masks are read in another way")
        sizes = {"sum": line.get("dims"), "copy": line.get("dims"), "spread": [line.get("n")], "unpack": [128 * line.get("n", 0)]}
        for name in self.made.keys() & {x for x in written(line) if isinstance(x, str)}:
            first, end = self.span(out, sizes[op]) if op in sizes else (0, inf)
            self.changed |= {name} if any(a < end and first < b for a, b in self.made[name]) else set()
            self.made[name] += [(first, end)] * copied
        if op in ("batch", "commit", "bitcommit", "send"):
            for name in self.made.keys() & {*named(line)}:
                need(op == "send" or name not in self.changed, "masks change on their way")
                del self.made[name]
        if op == "commit":
            rows = self.states.keys() & {*named([line["parts"], line["tail"]])}
            need(self.read.isdisjoint(rows), "a tail is read ahead of its root")
            self.rows |= rows
        self.begun |= op in ("batch", "once")

    def follow(self, line):
        """Any line of the prover's."""
        op = line["op"]
        if op == "copy" and line["out"]["b"] in self.states:  # Sealed masks join a pool.
            cards = self.cards if self.step(line["in"]) or self.step(line["out"]) else 1
            self.take(line["in"], line["dims"], cards, [SEALED])
            return self.take(line["out"], line["dims"], cards, after=SEALED)
        self.watch(line)
        if op == "copy" and (name := line["out"]["b"]).startswith(("pad.", "tails.")):
            return self.pads.setdefault(name, []).append((self.labels.get(line["in"]["b"]), prod(line["dims"])))
        if op == "evaluate" and line["tails"]:
            name, rows = line["tail"]["b"], sum(part["rows"] for part in line["parts"])
            own = self.pads.pop(name, [(self.labels.get(name), rows * line["tails"])])
            need([n for _, n in own] == [rows * min(common.pad(line["tails"]), line["tails"])], "a row has no pad")
            self.answered += own
        if op == "tie":
            need(
                [*map(sorted, self.pads.values())] == [sorted(self.answered)]
                and len(dict(self.answered)) == len(self.answered),
                "the tie commits other pads than its answers read",
            )
        for name in written(line):
            need(name not in self.pads, "masks or tails are overwritten")
            need(name not in self.states and name not in self.labels, "masks or tails are overwritten")
            if op not in ("sum", "copy"):
                self.sums.pop(name, None)
        if op in ("sum", "copy") and ((pad := self.pad(line)) or line["out"]["b"] in self.sums):
            self.sums.setdefault(line["out"]["b"], []).append((line, pad))

        if op == "random" and line["key"] != "proof":
            self.labels[line["out"]] = line["label"]
        elif op in ("random", "bitcommit"):
            self.claim(True, line["label"], object())
            self.states |= {line["out"]: self.blank(line["out"], FRESH)} if op == "random" else {}
        elif "salt" in line and op in ("batch", "commit", "given"):
            self.claim(op != "given", line["salt"], ("salts", line["stack"]) if op == "given" else object())

        if op == "batch":
            self.states = {name: np.maximum(state, SEALED) for name, state in self.states.items()}
        elif op == "commit":
            self.commit(line)
        elif "keep" in line and "tail" in line:
            name, n = line["tail"]["b"], line["rows"] * line["tails"]
            need(
                name in self.labels and line["tail"] == {"b": name} and self.step(line["tail"]) == n,
                "the weights' tails aren't their own",
            )
            self.claim(False, self.labels[name], line["keep"])

    def commit(self, line):
        need("keep" not in line and "stack" not in line, "a proof commits with the weights' key")
        start = line["tail"].get("o", 0)
        for part in line["parts"]:
            if is_g := part["len"] and part.get("b") in self.states:
                self.take(part | {"s": [part["stride"], 1]}, [part["rows"], part["len"]], self.cards, after=IN_G)
            self.take(
                line["tail"] | {"o": start},
                [n := part["rows"] * line["tails"]],
                self.cards,
                after=IN_G if is_g else SPENT,
            )
            start += n

    def pad(self, line):
        inputs = [line["in"]] if line["op"] == "copy" else line["in"]
        return (
            len(inputs) == 1
            and inputs[0]["b"] in self.states
            and line.get("scale", 1) == 1
            and "prime" not in line
            and inputs[0]
        )

    def hides(self, send):
        """Whether each element of this message has a mask of its own."""
        hidden, read = self.blank(name := send["in"]["b"], False).ravel(), {}
        for line, pad in self.sums.get(name, ()):
            cards = self.cards if self.step(line["out"]) or pad and self.step(pad) else 1
            for x in (x for x in ([line["in"]] if line["op"] == "copy" else line["in"]) if x["b"] in self.states):
                seen, at = read.setdefault(x["b"], self.blank(x["b"], False).ravel()), self.entries(
                    x, line["dims"], cards
                )
                need(not seen[at].any(), "a mask may be taken off again")
                seen[at] = True
            if pad:
                self.take(pad, line["dims"], cards, [FRESH, SEALED, IN_G])
            if pad or not line.get("add") or "prime" in line:
                hidden[
                    self.entries(line["out"], [n if s else 1 for n, s in zip(line["dims"], line["out"]["s"])], cards)
                ] = bool(pad)
        return hidden[self.entries(send["in"], [send["n"]], self.cards)].all()
