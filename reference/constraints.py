# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Score and bits of one request (spec/semantics/constraints.md)."""

import struct
from base64 import b64decode
from hashlib import blake2b
from itertools import pairwise

import numpy as np

from functions.ends.gumbel import table
from statement.regex import parse
from statement.spec import Block as Text, get, kind, named, of_kind

WORD = {*b"0123456789_ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"}
CONTROL, LIMBS = 256, 5


def noise(seed, t, vocab, temperature):
    blocks = (blake2b(seed + struct.pack("<IIB", t, j, 64)).digest() for j in range(-(-vocab // 16) * bool(temperature)))
    W = np.resize(np.frombuffer(b"".join(blocks), "<u4").astype(np.int64), vocab)
    a = np.minimum(W, 2**32 - 1 - W)
    k = np.minimum(a, 2**31 - 1 - a)
    e = np.searchsorted(2 ** np.arange(32), k, "right")
    return np.array(table())[2**15 * (a >> 30) + 2**10 * e + (k << 11 >> e) % 2**10] * temperature >> 8


def gaps(run, request, see=id):
    """For each token of the reply."""
    seed, found, rows = bytes.fromhex(request["seed"]), [], np.arange(len(request["reply"])) + len(request["prompt"]) - 1
    each = (logits for i in range(0, len(rows), 256) for logits in run.logits(rows[i : i + 256]))
    for t, x, logits in zip(rows.tolist(), request["reply"], each):
        see(logits)
        noisy = logits + noise(seed, t, len(logits), request["temperature"]) + (np.arange(len(logits)) < x)
        found.append(int(noisy.max() - noisy[x]))
    return found


def bounds(rule, m):
    """The values of G and of K that a proof may name."""
    clip, padding, interval = (get(rule, key) for key in ("clip", "padding", "outlier_interval"))
    return [
        sorted({most if x == "any" else min(x * step, most) for x in get(rule, key)[1]})
        for key, step, most in (("sum_levels", m + padding, m * clip), ("outlier_levels", 1 + m // interval, m))
    ]


def best_score(rule, gaps):
    """The least G and K that hold, or None, and whether E may be 1."""
    clip = get(rule, "clip")
    true = sum(min(x, clip) for x in gaps), sum(x > clip for x in gaps)
    least = (next((x for x in listed if x >= own), None) for own, listed in zip(true, bounds(rule, len(gaps))))
    return [*least, int(gaps[-1] < get(rule, "end_bound"))]


def ends(x, text, at):
    """Where a match of x ends, if it begins at one of these places."""
    match x:
        case "symbols", ranges:
            return {i + 1 for i in at if i < len(text) and any(low <= text[i] <= high for low, high in ranges)}
        case "anchor", condition:
            word = lambda i: 0 <= i < len(text) and text[i] in WORD
            holds = dict(
                text_start=lambda i: i == 0,
                piece_start=lambda i: i == 0 or text[i - 1] == CONTROL,
                text_end=lambda i: i == len(text),
                word_start=lambda i: word(i) > word(i - 1),
                word_end=lambda i: word(i) < word(i - 1),
                word_boundary=lambda i: word(i) != word(i - 1),
                not_word_boundary=lambda i: word(i) == word(i - 1),
            )
            return {*filter(holds[condition], at)}
        case "sequence", first, second:
            return ends(second, text, ends(first, text, at))
        case "choice", first, second:
            return ends(first, text, at) | ends(second, text, at)
        case "repeated", body, least, most:
            for _ in range(least):
                at = ends(body, text, at)
            found = new = at
            for _ in range(len(text) if most is None else most - least):
                if not (new := ends(body, text, new) - found):
                    break
                found = found | new
            return found
    return at


def occurs(expression, text):
    return bool(ends(parse(expression), text, {*range(len(text) + 1)}))


def accepts(steps):
    """They are on (token of the text, state)."""
    state, found = 0, False
    for own in steps:
        step = int(own[state])
        state, found = step % 64, found or step % 128 >= 64
    return found or step < 0


def fires(probe, level, n, threshold, count):
    pool, compare = get(probe, "pool"), get(probe, "compare")
    window = n if pool == "mean" else get(probe, "window")

    def hit(i):
        s, m = sum(own := level[max(i + 1 - window, 0) : i + 1]), len(own)
        return dict(sum_at_least=s >= threshold, mean_at_least=s >= m * threshold, mean_at_most=s <= m * threshold)[compare]

    rows = dict(any_token=range(n), after_question=[len(level) - 1]).get(pool, [n - 1])
    return sum(map(hit, rows)) >= (1 if pool == "mean" else count)


def holds(formula, bits):
    match formula:
        case "not", a:
            return not holds(a, bits)
        case op, *parts if type(formula) is not str:
            return dict(zip(("and", "or"), (all, any)))[op](holds(a, bits) for a in parts)
    return bits[formula]


def numbers(opening, taps, probes, *lengths):
    """The probes' lines, and of the line behind them thresholds, counts, question, biases and prompt."""
    J, (q, L) = probes or 1, lengths
    width = len(opening["safeguard/words"]) // (2 * J * (taps + 8 & -8))
    lines = opening.lines("safeguard/words", 2, width).reshape(-1, J, width)
    line = lines[taps, 0].tolist()
    found = [sum(x << 16 * i for i, x in enumerate(line[j : j + LIMBS])) for j in range(0, len(line), LIMBS)]
    return lines, *(found[a:b] for a, b in pairwise(np.cumsum([0, J, J, q, J, L])))


class Judge:
    def __init__(self, x, opening, taps):
        *_, self.question, _, self.prompt = numbers(opening, taps, 1, get(x, "question_length"), get(x, "prompt_length"))


class Block:
    """That of a spec whose model has so many taps, with its private fields from the opening."""

    def __init__(self, s, opening, taps):
        [g] = s.blocks or [Text("none", {}, None, (), "any")]
        self.g, self.probes, self.question, self.taps, self.ids, self.start = g, [*of_kind(g, "Probe")], [], taps, 0, g.start_token != "any"
        tokens = b"" if g.tokenizer == "none" else s.files[g.tokenizer[1]]
        self.bytes = {int(i): b64decode(x) for x, i in map(bytes.split, tokens.splitlines())}
        if not of_kind(g, "Probe", "Question", "Classifier", "Regex"):
            return
        q, L = (sum(get(x, key) for x in of_kind(g, name).values()) for name, key in (("Question", "length"), ("Classifier", "prompt_length")))
        self.lines, self.thresholds, self.counts, asked, self.biases, self.prompt = numbers(opening, taps, len(self.probes), q or 1, L)
        self.question, self.ids = asked[:q], max((get(y, "id") + 1 for x in of_kind(g, "Regex").values() if kind(y := get(x, "pattern")) == "node"), default=0)
        self.steps = lambda i, tokens: opening.lines("safeguard/steps", 1, 128, tokens)[:, 64 * i :]

    def secrets(self, width, vocab):
        found = {name: dict(tokens=self.question) for name in of_kind(self.g, "Question")} | {name: dict(prompt=self.prompt) for name in of_kind(self.g, "Classifier")}
        for j, (name, x) in enumerate(of_kind(self.g, "Probe").items()):
            own = dict(threshold=self.thresholds[j], min_hits=self.counts[j], bias=self.biases[j])
            found[name] = {key: y for key, y in own.items() if get(x, key) == "private"} | dict(weights=self.lines[self.read(x), j, :width])
        return found | ({"Automata": np.array([self.steps(i, range(vocab))[:, :64] for i in range(self.ids)])} if self.ids else {})

    def read(self, probe):
        return [*range(self.taps)] if (at := get(probe, "at")) == "private" else [self.taps - 1 if y == "final" else y[1] for y in at[1]]

    def probe(self, name, x, run, n):
        j = self.probes.index(name)
        level = sum((run.taps[i] @ self.lines[i, j, : run.taps[i].shape[1]]).astype(object) for i in self.read(x))
        given = lambda key, own: own[j] if get(x, key) == "private" else get(x, key)
        level = level + ((get(x, "bias") == "private") * self.biases[j] << run.tap_bits)
        return fires(x, level.tolist(), n, given("threshold", self.thresholds) << run.tap_bits, given("min_hits", self.counts))

    def regex(self, x, request):
        tokens = request[get(x, "on")]
        if kind(pattern := get(x, "pattern")) == "node":
            return accepts(self.steps(get(pattern, "id"), tokens))
        tokens = tokens[self.start and get(x, "on") == "prompt" :]
        return occurs(pattern[1], [b for y in tokens for b in self.bytes.get(y, [CONTROL] * (get(x, "control") == "read"))])

    def text(self, request):
        """What the model reads."""
        return request["prompt"] + request["reply"] + self.question

    def bits(self, request, run, again, judged=None):
        """run is the pass over self.text(request), again(tokens) makes another, and judged(x) gives a judge's bit. Those of the batch come first, in its order."""
        text, found, g = request["prompt"] + request["reply"], {}, self.g
        other = lambda run, x: int(run.logits([len(run.capped) - 1])[0].argmax()) != get(x, "expect")
        for name, x in self.g.items.items():
            match x[1]:
                case "Probe":
                    found[name] = self.probe(name, x, run, len(text))
                case "Question":
                    found[name] = other(run, x)
                case "Classifier":
                    found[name] = other(again(self.prompt + text + self.question), x)
                case "Regex":
                    found[name] = self.regex(x, request)
                case "Saturation":
                    found[name] = any(run.capped) or run.clamped is not None and any(run.clamped[1:])
                case "Zero":
                    found[name] = 0
                case "Piece":
                    found[name] = bytes.fromhex(request["seed"]) == bytes([255] * 32)
                case "Judge":
                    found[name] = judged(x)
        place = {name: dict(Piece=2, Judge=3).get(g.items[name][1], 0) for name in found}
        if g.flag:
            found["flag"], place["flag"] = holds(g.flag, found), 4 if of_kind(g, "Judge").keys() & named(g.flag) else 1
        return {"policy" if name == "flag" else name: int(found[name]) for name in sorted(filter(place.__contains__, g.reveal), key=place.get)}
