# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Walks a proof along its verifier program, with a transcript of its own, written from lean/Library/Face/Compiler*.lean.
It names the kind of each byte, finds all challenges, and checks works and paths, but no arithmetic."""

import json
from contextlib import suppress
from hashlib import blake2b
from itertools import count

P = 2**128 - 9 * 2**32 + 1
plain = lambda x: blake2b(x).digest()[:32]
H = lambda x, tag: plain(x + (bytes([0, tag + 128]) if len(x) % 2 else bytes([tag])))
little = lambda n, x: (x % 256**n).to_bytes(n, "little")
number = lambda x: int.from_bytes(x, "little")
chained = lambda state, label, x: H(state + little(4, len(label)) + label + x, 2)
string = lambda seed, i: number(H(seed + little(8, i), 8))
passes = lambda state, nonce, bits: number(H(state + little(8, nonce), 44)) % 2**bits == 0
log = lambda n: (n - 1).bit_length()


def name_of(frame, proof):
    """The commitment that a commit proof or link is about."""
    return H(frame + proof[2:34], 7)


class Walk:
    """steps has (how, kind, start, end, bits, state, start of what waits, challenges so far), and seeds the challenges' seeds."""

    def __init__(self, program, proof, heads={}, layout=b""):
        text = program.read_bytes()
        self.header, *self.lines = map(json.loads, text.splitlines())
        self.proof, self.heads, self.cards = proof, heads, self.header["cards"]
        self.at, self.waits, self.state, self.steps, self.seeds = 0, 0, bytes(32), [], []
        self.roots, self.buffers, self.done = {}, {}, set()
        bound, seal = program.with_suffix(".bound"), program.with_suffix(".seal")
        self.ahead = self.header.get("plan", "").encode() or (
            bound.read_bytes().strip() if bound.exists() else (self.header.get("written", H(text, 9).hex()) + self.header.get("texts", "")).encode()
        )
        if "index" in self.header:
            self.roots["index"] = (seal := seal.read_bytes())[:32]
            self.ahead += H(self.frame("index") + H(seal, 9), 7) + seal[32:64]
        self.ahead += layout
        for x in self.lines:
            if x["op"] == "buf":
                self.buffers[x["name"]] = x
            elif x["who"] == "v":
                getattr(self, "on_" + x["op"], id)(x)
        assert self.at == self.waits == len(proof), "bytes are left, or sent behind the last hash"

    def frame(self, stack):
        return self.header.get("model" if stack == "weights" else stack, "").encode()

    def read(self, how, kind, n, bits=0):
        self.steps.append((how, kind, self.at, self.at + n, bits, self.state, self.waits, len(self.seeds)))
        self.at += n
        assert self.at <= len(self.proof), "the proof is short"
        if how in ("root", "nonce", "toss"):
            self.state = self.turn(self.steps[-1], self.proof, self.state, self.waits, self.seeds)
        elif how != "message":
            assert self.waits == self.at - n
        self.waits = self.waits if how == "message" else self.at
        return self.proof[self.at - n : self.at]

    def turn(self, step, proof, state, waits, seeds, least=None):
        """Takes in what waits, then root or nonce, and draws. With least it lays the first nonce from there that passes."""
        how, _, start, end, bits = step[:5]
        state = chained(state, b"m", proof[waits:start]) if waits < start else state
        if bits and least is not None:
            proof[start:end] = little(8, next(x for x in count(least) if passes(state, x, bits)))
        assert not bits or passes(state, number(proof[start:end]), bits), "a work fails"
        seeds.append(chained(state, b"c" if bits else b"root", proof[start:end]) if end > start else state)
        return chained(seeds[-1], b"drawn", b"")

    def changed(self, i, at, bit, most):
        """The proof with this bit of step i changed (of a nonce with no bit: the next that passes), with new nonces for up to three challenges, and their seeds. The first work may have most bits."""
        proof, seeds, (how, _, start, end, _, state, waits, _) = bytearray(self.proof), [], self.steps[i]
        proof[at] ^= bit
        while how == "nonce" and bit and self.works(self.steps[i], proof):
            proof[start] = (proof[start] + 1) % 256
        if how == "first":
            state, waits = self.first(proof), None
        for step in self.steps[i : i + 99] * (how in ("first", "message", "root") or not bit):
            if step[0] == "opened" or step[4] > (16 if seeds else most) or len(seeds) == 3:
                break
            if step[0] in ("first", "aside"):
                waits = step[3]
            elif step[0] != "message":
                least = number(proof[start:end]) + 1 if step[2] == start else 0
                state, waits = self.turn(step, proof, state, waits, seeds, least), step[3]
        return bytes(proof), seeds

    def works(self, step, proof):
        with suppress(AssertionError):
            return self.turn(step, proof, *step[5:7], [])

    def S(self, i):
        return string(self.seeds[-1], i)

    def send(self, kind, n):
        n and self.read("message", kind, 16 * n)

    def work(self, bits):
        self.read("nonce", "nonce", 8, bits) if bits else self.read("toss", "", 0)

    def climb(self, kind, width, known, root):
        while width > 1:
            known |= {p ^ 1: self.read("opened", kind, 32) for p in list(known) if p ^ 1 < width and p ^ 1 not in known}
            known = {p // 2: plain(known[p & ~1] + known[p | 1]) if p | 1 < width else known[p] for p in known}
            width = (width + 1) // 2
        assert known == {0: root}, "a path misses its root"

    def cells(self, x):
        n, cell, swaps, out = x["n"], x["cell"], {}, []
        for q in range(x["t"]):
            v = self.S(int(x["first"]) + q) % (n - q * cell)
            swaps[q + v // cell], swaps[q] = swaps.get(q, q), swaps.get(q + v // cell, q + v // cell)
            out.append(cell * swaps[q] + v % cell)
        return out

    def on_batch(self, x):
        told = b""
        for stack in (y for y in x["stacks"] if y != "index"):
            rows = self.cards * next(y["total"] for y in self.lines if y["op"] == "given" and y["stack"] == stack)
            head, names = self.heads[stack]
            self.roots[stack] = names[4:]
            told += name_of(self.frame(stack), head) + H(head[: 98 + 32 * rows], 9) + H(names, 9)
        told = told.ljust(192, b"\0")
        self.first = lambda proof: chained(bytes(32), b"batch", self.ahead + told[:96] + proof[:66] + told[96:])
        for how, kind, n in ("option", "option", 1), ("option", "attempt", 1), ("first", "root of requests", 32), ("first", "spare", 32):
            self.read(how, kind, n)
        self.state = self.first(self.proof)

    def on_once(self, x):
        stack, rows = x["stack"], self.cards * next(y["total"] for y in self.lines if y["op"] == "tie")
        label = b"link" + b"2" * (stack != "weights") if self.header.get("link") else stack.encode()
        self.first = lambda proof: chained(bytes(32), label, self.ahead + self.frame(stack) + proof[:66])
        for how, kind, n in ("option", "option", 1), ("option", "attempt", 1), ("option", "record's hash", 32), ("first", "root of copies", 32):
            self.read(how, kind, n)
        self.read("aside", "head, to be sent again", 32 + 32 * rows)
        salt, root, *rest = (self.read("aside", "record's " + y, n) for y, n in dict(salt=32, root=32, sample=32, answers=32 * rows).items())
        assert self.proof[2:34] == H(root + b"".join(rest) + salt + bytes(6), 1)
        self.state, self.roots["master/" + stack] = self.first(self.proof), root

    def on_tie(self, x):
        self.send("tie", 2 * x["total"] * self.cards)

    def on_work(self, x):
        self.work(x["bits"])

    def on_send(self, x):
        self.send("send", x["n"] * (self.cards if self.buffers[x["in"]["b"]].get("each") or x["in"].get("c") else 1))

    def on_turns(self, x):
        self.on_lateturns(x | {"turns": [(x["n"], x["fill"], 0)]})

    def on_lateturns(self, x):
        for turns, n, _ in x["turns"]:
            for _ in range(turns):
                self.send(x["op"], n), self.work(x["work"])

    def on_sumcheck(self, x):
        k, masked, found = x["rounds"], "maskw" in x, []
        for summand in x["summands"]:
            all = []
            for y in summand["in"]:
                has = [d for d, step in enumerate(y.get("s", [])) if step] if "b" in y else y.get("has", [])
                each = self.buffers[y["b"]].get("each") or y.get("c") if "b" in y else y.get("each")
                dims = [summand["dims"][d] for d in has] + [{"at": k - log(self.cards), "n": self.cards}] * bool(each)
                all.append(({a for d in dims for a in range(d["at"], d["at"] + log(d["n"]))}, y.get("pow", 1), y.get("secret")))
            found.append((all, [y for y in all if y[2]] * (sum(y[1] for y in all if y[2]) != 1)))
        degree = lambda a: max(
            max(1, sum(y[1] for y in all if a in y[0])) + (a + 1 == k and masked) * sum(y[1] * (2 - (a in y[0])) for y in ends)
            for all, ends in found
        )
        d = max(map(degree, range(k - ("last" in x))), default=1)
        field = self.buffers[x["phi"]["b"] if type(x["phi"]) is dict else x["phi"]]["kind"] + " bare" * (not masked)
        parts = [("sum", masked)] + [("round", d)] * (k - 1) + [("last round", x.get("last", d)), ("ends", sum(len(y[1]) for y in found))]
        for kind, n in parts:
            n and (self.send(f"sum-check {field}, {kind}", n), self.work(x["work"]))

    def on_commit(self, x, n=None):
        self.roots[x["tree"]] = self.read("root", x["op"] + " root", 32)
        rows = n or x.get("points", 2) * sum(y["rows"] for y in x["parts"]) * (1 if x.get("woven") else self.cards)
        self.send(x["op"] + " answers", rows)

    def on_bitcommit(self, x):
        self.on_commit(x, 64 * x["points"])

    def on_foldcommit(self, x):
        self.on_commit(x, 7)

    def on_bitfold(self, x):
        for n in [1] + [26] * x.get("blocks", 2):
            self.send(f"{x['op']} {n}", n), self.work(x["work"])

    on_bitend = on_bitfold

    def on_open(self, x):
        if (tree := (stack := x.get("stack")) or x["tree"]) in self.done:
            return
        self.done.add(tree)
        places = [self.S(int(x["first"]) + q) % int(x["n"]) for q in range(x["t"])]
        mark = (0 if stack == "index" else 2 - stack.startswith("master/")) if stack else 3 * ("salt" in x)
        rows, known = x["total"] * self.cards if stack else x["rows"] * (1 if x.get("woven") else self.cards), {}
        for p in (p for i, p in enumerate(places) if p not in places[i + 1 :]):
            salt = mark and self.read("opened", f"open {stack or 'own'}, salt", 32)
            column = self.read("opened", f"open {stack or 'own'}, column", 16 * rows)
            known[p] = H(column + salt + little(4, p) + little(2, mark + 256 * (p >> 32)), 1) if mark else plain(column)
        self.climb(f"open {stack or 'own'}, path", int(x["n"]), known, self.roots[tree])

    def on_bitopen(self, x):
        known = {p: plain(self.read("opened", "bitopen, leaf", 512)) for p in self.cells(x)}
        four = lambda p: range(p & ~3, (p | 3) + 1)
        known |= {q: self.read("opened", "bitopen, neighbour", 32) for p in list(known) for q in four(p) if q not in known}
        self.climb("bitopen, path", x["n"] // 4, {p // 4: plain(b"".join(map(known.get, four(p)))) for p in known}, self.roots[x["tree"]])
        self.work(x["work"])

    def on_foldopen(self, x):
        places = self.cells(x)
        for y in x["trees"]:
            self.climb("foldopen, path", x["n"], {p: plain(self.read("opened", "foldopen, leaf", 128)) for p in places}, self.roots[y["tree"]])
