# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The rule that committed rows are a public file, where a public mask is 1 (plan/filed.py)."""

from plan.moves.syntax import ONE, Claim, Leaf, define, product, tie, variables, veil

TAPE = 6


class Files:
    files = ()  # those in the index

    def on_filed(self, f, on, c, w, masks, of_row):
        W, real = self.leaf(w), len(of_row)
        _, rows, _, width = W.shape
        k, r, low, byte, v = variables(card=self.cards, file_row=f.rows, low=f.length // 4, byte=4, value=256)
        row, line, place, run, at = variables(
            row=rows, line=real // rows, place=f.length // width, run=width // 32, at=8
        )
        digits = [Leaf(f"byte {b} of a file", (self.cards * r.size * low.size, v.size), shown=True) for b in range(4)]
        data = {D: ("digit", TAPE, 8 * b, 8) for b, D in enumerate(digits)}
        if c:
            data[numbers := Leaf("numbers", [v.size], shown=True)] = "dense", f.numbers
            for leaf, leaf.data in data.items():
                self.index.leaves.append(veil(leaf))
        else:
            self.data |= data
            numbers = self.numbers(f.numbers)
        file = [-(tie(byte, b) * numbers(v) * D((k, r, low), v)).sum(v) for b, D in enumerate(digits)]
        kinds = [
            (
                self.numbers(1 * (of_row == i))((row, line)) if len(masks) > 1 else ONE,
                self.numbers(1 - kind)((place, run)) if kind.any() else ONE,
            )
            for i, kind in enumerate(masks)
        ]
        own, fine = [a * b * W(k, row, (line, place), (run, at, byte)) for a, b in kinds], {
            r: (row, line),
            low: (place, run, at),
        }
        ties = product(tie(*pair) for pair in fine.items()).sum(row, line, place, run, at)
        claim, rule = Claim([*(t.inside(ties) for t in own), *file]), Claim([*own, *(t.at(fine) for t in file)])
        spare = [Claim(t.at({r: real}) for t in file)] * (r.size - real)  # A last row of zeros makes their number even.
        for goal, values in (rule, fine), *((x, {r: real}) for x in spare):
            self.goals[self.show(goal, adding=[(claim, -ONE, values)])] = None
        self.holds(
            claim,
            adding=[
                (rule, -ties),
                *((x, -tie(r, real)) for x in spare),
                *((self.in_ranges(r, [real, 1]), -t) for t in file if spare),
            ],
        )

        on = [self.array(a, card=k, row=r, low=low, byte=byte) for a in on]
        terms = self.join(claim, *on)
        if c:
            laid = self.weight(c, 0)
            same = self.of_index(Claim([entry := laid(k, r, (low, byte)), *file]))
            self.files += ((laid, (k, r, low, byte), same),)
            old = self.trade(terms[-4:], [(-product(on) * entry).sum(k, r, low, byte)], by=[same])
            self.claim_rows(c, 0, -product(on[:2]), product(on[2:]), old, (k, r, (low, byte)))
        else:
            value = define("value of a file", [], *((-product(on) * t).sum(k, r, low, byte) for t in file))
            self.trade(terms[-4:], [-value()], by=[value])
        for (a, b), term in zip(kinds, terms):
            self.claim_rows(
                w.commitment.handle,
                w.part,
                a * product(on[:2]).at(fine),
                b * product(on[2:]).at(fine),
                [term],
                (k, (row, line), (place, run, at, byte)),
                line.size,
                by=[W],
            )
