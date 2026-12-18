# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a program takes. A client needs this without the planner. See spec/ENDS.md, section 1."""

import json
import re

PIECE = "f" * 64  # the seed of a piece of a longer text
SIDES = "prompt", "output"
TAKEN = {*"clear policy true false none not and or".split()}  # by the verifier's lines
EVERY, UNBOUNDED = 2**42 - 1, 2**20  # masks of grades: all, and the one that says nothing


def usual_names(probes, patterns, logits, classifier):
    return [
        *(f"probe_{j}" for j in range(probes)),
        "unclear",
        "saturated",
        *(f"pattern_{i}_{side}" for i in range(patterns) for side in SIDES),
        *(f"logit_{i}" for i in range(logits)),
        *["classified"] * bool(classifier),
        "piece",
    ]


def named_bits(frame):
    """Those of a verdict, from the lowest, as the spec names them."""
    if not (found := re.search(r"pools ([a-z ]+), .*?, patterns (\d+)", frame)):
        return []
    probes, shown = len(found[1].split()), re.search(r", shown (\[.*?\])", frame)
    names = usual_names(
        probes,
        int(found[2]),
        frame.partition(", logits [[")[2].partition("]]")[0].count("at_"),
        ", classifier " in frame,
    )
    for name, i in re.findall(r"\[(\w+), (\d+)", frame.partition(", names ")[2].partition("]]")[0]):
        names[int(i)] = name
    told = [names[i] for i in json.loads(shown[1])] if shown else names[:-1]
    return [*told, *["policy"] * (", policy [" in frame), names[-1]]


class Shape:
    def __init__(self, program):
        with open(program) as file:
            header = json.loads(next(file))
            question = re.search(r", question (\d+)", header.get("guards", ""))
            lines = {
                found[1]: json.loads(line)
                for line in file
                if (found := re.match('{"op":"(batch|layout|input|foldopen)"', line))
            }
        self.ahead, self.judge = (
            int(*re.findall(rf", {key} (\d+)", header.get("guards", ""))[:1]) for key in ("classifier", "judge")
        )
        self.bits = named_bits(header.get("guards", ""))
        requests, client, least = lines["batch"], lines["input"], lines.get("layout", {}).get("least", [0])
        self.rows, self.vocabulary, self.start = client["rows"], client["vocabulary"], client.get("start")
        self.extra, self.spans = int(question[1]) if question else 0, client.get("spans", 1)
        self.slots, self.longest = requests["count"] // self.spans, least.count(0)
        self.cards, self.nests, self.config = header["cards"], "depths" in client, header.get("config")
        self.grades, self.hottest = header["listed"]
        self.score = header["score"] * (not self.narrow())  # the version of its rule, if clients have bars for these grades
        spared = not self.extra and self.longest == self.spans  # A last token at the slot's end needs no row.
        self.most = self.rows // self.spans * self.longest - self.extra - self.ahead + spared - header.get("shut", 0)
        self.most = min(self.most, header.get("reads", 2**40) - self.extra)  # of a judge
        self.__dict__["class"] = header["name"] == "menu" or header.get("form", "").startswith("hybrid ")
        self.far = header["name"] == "exact" and "foldopen" in lines  # It has a chain.
        self.filler = {
            "prompt": [self.start or 0, *[0] * self.judge],
            "reply": [0],
            "seed": "0" * 64,
            "temperature": 0,
        }  # An unshared slot needs a request.

    def length(self):
        """The rows of the longest request."""
        return self.rows // self.spans * self.longest

    def narrow(self):
        """Whether an honest reply can lack a listed score, or a usual temperature is refused."""
        return not self.judge and (self.grades != EVERY or self.hottest < 256)

    def lists(self, r, grades=None):
        """Whether the receipt's score is listed (spec/ENDS.md, section 3)."""
        m = len(r["reply"])
        sums, far = [min(2816 * m, (m + 128) * x) for x in (0, 4, 8, 16, 32, 64, 2816)], [0, 1 + m // 1024, m]
        return any((grades or self.grades) >> i & 1 and r["score"] == [sums[i % 7], far[i // 7 % 3], i // 21] for i in range(42))

    def real(self, r):
        return any(r[key][:1] != x[:1] if key == "prompt" else r[key] != x for key, x in self.filler.items()) or any(
            r["prompt"][1:]
        )

    def firsts(self, layout):
        """The numbers at which requests may begin, by the layout's file."""
        if self.spans == 1:
            return [*range(self.slots >> bool(self.ahead))]
        n, entries = self.slots // self.cards * self.spans, memoryview(layout.read_bytes()).cast("I")
        return sorted(
            (j % n // self.spans * self.cards + j // n) * self.spans + x % 2**16
            for j, x in enumerate(entries)
            if x % 2**16 == j % self.spans
        )

    def judged(self, r, start):
        """A judge's request for the text of another program's, whose start token this is; nothing if it has no room."""
        first, *text, last = r["prompt"] + r["reply"]
        own = self.filler | {
            "prompt": [*self.filler["prompt"][:-1], first if None in (start, self.start) else self.start, *text],
            "reply": [last],
        }
        return own if self.pieces(own) == [own] else None

    def pieces(self, r, widest=0):
        """The request itself if it can be proved, or else what the safeguard sees of it (spec/ENDS.md section 6), or nothing."""
        match r:
            case {"prompt": [first, *_], "reply": [*reply]}:
                tokens, seed, temperature = r["prompt"] + reply, r.get("seed"), r.get("temperature")
            case _:
                return []
        if not all(type(x) is int and 0 <= x < self.vocabulary for x in tokens):
            return []
        most, hottest, start = self.most, self.hottest, first if self.start is None else self.start
        sampled = (
            type(seed) is str
            and re.fullmatch("[0-9a-f]{64}", seed)
            and type(temperature) is int
            and 0 <= temperature <= hottest
        )
        sampled = (
            sampled
            and type(stops := r.get("stops", [])) is list
            and all(type(x) is int and 0 <= x < self.vocabulary for x in stops)
        )
        if sampled and seed != PIECE and reply and first == start and len(tokens) <= most:
            return [r]

        prompt, pieces, width = r["prompt"][first == start :], [], most - 1
        text = prompt + (reply or [0])
        last = max(len(text) - width, 0)
        for at in [*range(0, last, 3 * width // 4), last] if self.extra and (not last or most >= widest) else ():
            window, cut = text[at : at + width], min(max(len(prompt) - at, 0), width - 1)
            pieces.append(
                {
                    "prompt": [start, *window[:cut]],
                    "reply": window[cut:] if at + cut >= len(prompt) else [0],
                    "temperature": 0,
                    "seed": PIECE if last else "0" * 64,
                }
            )
        return pieces


def widest(rooms):
    """Of the programs of one plan, only the one that takes so many tokens cuts texts."""
    return max((x.most for x in map(Shape, rooms)), default=0)
