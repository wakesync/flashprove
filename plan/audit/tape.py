# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The tape, public files and sets (spec/PROTOCOL.md, sections 12 and 13)."""

import re
from math import inf
from types import SimpleNamespace

import numpy as np

from plan.audit.common import COINS, Mark, named, need


class Tape:
    # The tape (PROTOCOL.md, section 12)

    def on_handover(self, line):
        need(not self.tape, "two hand-overs")
        form, firsts = self.header["tape"], np.cumsum([0, *(out["n"] for out in line["outs"])]).tolist()
        need(firsts[-1] < form["outputs"], "the outputs overlap")
        self.tape = SimpleNamespace(
            line=line,
            outs=dict(zip(firsts, line["outs"])),
            cells=sum(form["blocks"]) << form["unit"],
            sheet=None,
            rule=None,
            read=None,
            terms=[],
            free=set(),
            before=max(t for name, t in self.committed.items() if name.startswith("values.")),
            gates=sum(f * n for f, n in zip((16, 2, 1), form["blocks"])) << form["unit"],
            x=Mark("samples", line["x"], self.time),
        )
        self.write({self.tape.x}, {"b": line["x"]}, n=inf)
        self.write({Mark("index", line["addresses"], 0)}, {"b": line["addresses"]}, n=inf)
        self.open.add(line["addresses"])

    def on_pick(self, line):
        if self.tape and self.tape.line["cells"] in named(line):
            need(self.tape.line["addresses"] in named(line), "gates read other addresses")
            self.tape.read = line["out"]["b"]
        self.write(
            set().union(*(self.read({"b": name}, n=inf) for name in {*named(line)} & self.buffers.keys())),
            line["out"],
            n=inf,
        )

    on_scatter = on_hot = on_pick

    def taped(self, public, secrets, dims):
        """An output's cells stand for the weights that were handed over."""
        tape = self.tape
        if len(secrets) == 2 and secrets[0]["b"] == tape.sheet:
            out = tape.outs.pop(secrets[0].get("o", 0) - tape.first)
            need(
                not public and dims == [out["n"]] == [self.buffers[secrets[1]["b"]]["n"]], "an output meets other words"
            )
            tape.free.add(secrets[1]["b"])
            # Rows' values that met their row weights before the hand-over are joined already.
            mixes = self.all_mixes() | self.own_coins
            late = lambda x: min((m.time for m in self.read(x)), default=0) > self.committed[secrets[1]["b"]]
            joined = {}
            for coin, mix, area in self.spent["weighed by", out["spot"]["b"]]:
                names = {mix["b"], self.copied.get(mix["b"], {"in": mix})["in"]["b"]}
                joined |= {area: names} if names & mixes and late(mix) and self.read(coin) else {}
            self.spent["joined ahead"] += joined.values()
            self.values[secrets[1]["b"]] = [x for x in self.values[secrets[1]["b"]] if x not in joined]
            return [out["spot"] | {"s": [1]}], secrets[1:]
        if (name := secrets[0]["b"]) in tape.free:
            tape.free.remove(name)
            for start, end in self.values[name]:
                need(
                    any(
                        m.name in self.coins or m.kind == "rule"
                        for m in self.read({"b": public[0]["b"], "o": start}, n=end - start)
                    ),
                    "values that were handed over are free",
                )
        if secrets[0]["b"] == tape.read:
            marks = set().union(*(self.read(x, dims) for x in public))
            need(
                dims == [tape.gates] and [x.get("o", 0) for x in secrets] == [0, tape.gates], "some gates are left out"
            )
            need(
                min(m.time for m in marks) > self.committed[tape.sheet],
                "the cells' rule has coins from before their root",
            )
            [tape.rule] = (m for m in marks if m.kind == "rule")
        return public, secrets

    # Public files (PROTOCOL.md, section 13)

    def on_tapes(self, line):
        """The verifier weighs a file of bytes under fresh coins."""
        marks = [self.read(x, n=3) for x in (line["card"], line["high"], line["low"], *line["tables"])]
        need(
            self.once and "tape" not in self.header and all(any(m.kind == "vector" for m in own) for own in marks),
            "a file is weighed without coins",
        )
        [made] = self.makers[line["tables"][0]["b"]]
        byte, values = made["in"]
        need(
            made["op"] == "sum"
            and made["dims"] == [4, 256]
            and [x.get("o", 0) for x in line["tables"]] == [0, 256, 512, 768]
            and len({x["b"] for x in line["tables"]}) == 1
            and [byte["s"], values["s"], made["out"]["s"]] == [[1, 0], [0, 1], [256, 1]]
            and values["b"] in self.counting - self.makers.keys() - self.closed
            and values.keys() == {"b", "s"},
            "a file isn't weighed as bytes",
        )
        views = [
            x | {"s": [int(i == d) for d in range(4)]}
            for i, x in enumerate((line["card"], byte, line["high"], line["low"]))
        ]
        need(
            (self.apart(views, [self.cards, 4, 2 * line["gates"] // line["run"], line["run"]], False) or "00")[1] is True,
            "entries of a file share a weight",
        )
        self.filed[tuple(line["files"])] = {m for own in marks for m in own if m.kind == "vector"}
        self.listed.append(mark := Mark("samples", tuple(line["files"]), self.time))
        self.write({mark}, line["out"], n=len(line["files"]))

    def follow_steps(self, line):
        """With a tape the file lies in the index. The weights of its claim are made just before it is first read."""
        if line["op"] == "sum" and "v" in line["who"]:
            self.last_sums.append(line["out"]["b"])
        if line["op"] != "call" or "tape" not in self.header or not line["bufs"].get("out", "").startswith("bytes."):
            return
        name, file = line["bufs"]["out"], line["args"].get("file", "")
        need(
            self.once
            and line["name"] in ("fetch", "await")
            and [*line["bufs"]] == ["out"]
            and re.fullmatch(r"tapes/\w{64}", file),
            "the index shows a secret",
        )
        self.keyless.add(name)
        self.index_tensors["index/steps"] = [name]
        if not self.steps_file:
            _, col, row = self.last_sums
            height, width = self.buffers[row]["n"], self.buffers[col]["n"]
            need(
                (self.apart([{"b": row, "s": [1, 0]}, {"b": col, "s": [0, 1]}], [height, width], True) or "00")[1] is True,
                "entries of a file share a weight",
            )
            self.on_steps = {m for x in (row, col) for m in self.read({"b": x}, n=inf) if m.kind in COINS}
            self.steps_file, self.steps_width = [(file[6:], height * width)], width
        need(self.steps_file == [(file[6:], self.buffers[name]["n"])], "the index holds another file")
        self.placed[name] = name, 0, self.steps_width

    def check_listed(self):
        need(
            not any(x.keep and x.keep.endswith("/tape") and x.keep != "index/tape" for x in self.trees.values()),
            "a secret stack has a tape",
        )
        need(
            all(
                self.joined[x]
                and self.joined[x] - {x} | self.filed[x.name] <= {*self.weighing["weights", "master/safeguard"]}
                for x in self.listed
            )
            and all(
                self.on_steps <= {*self.weighing["weights", keep]}
                for keep in ("master/safeguard", "index/steps") * len(self.steps_file)
            ),
            "the file isn't compared",
        )

    def check_tape(self):
        tape = self.tape
        need(
            not tape.outs and tape.rule.name not in self.spent["shares"],
            "an output isn't joined, or the cells take a share's coin",
        )
        need(
            tape.rule in self.joined[tape.x] and any(tape.rule in marks for marks in tape.terms),
            "the cells aren't held to gates and inputs",
        )

    # Sets (PROTOCOL.md, section 13). Their points err far less than a join is counted for.

    def on_count(self, line):
        self.counts.add(line["out"]["b"])
        self.spent["counts"].append(line["out"]["b"])

    def on_products(self, line):
        if line["x"]["b"] in self.coins:
            time = self.coins[line["x"]["b"]][0]
            need(
                all(self.committed.get(name, inf) < time for name in ("advice", *self.counts)),
                "a set's points come before the counts or the advice",
            )
            self.points[str(line["in"]), line["n"] * line["run"]][line["x"]["b"], line["x"].get("o", 0)] += 1

    def check_sets(self):
        pairs = {*map(frozenset, self.points.values())}
        need(
            all(len(x) == 2 for x in pairs)
            and len(set().union(*pairs)) == 2 * len(pairs)
            and all(len({*x.values()}) == 1 for x in self.points.values()),
            "a set lacks two points",
        )
        need(self.member or len(pairs) == len({*self.spent["counts"]}), "two sets share their points")
        need(not pairs or 0 < sum(self.spent["degree"]) < 2**60, "the sets' degree is too high")
