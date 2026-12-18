# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The setup, and the part of a one-time proof that ties a copy of the weights to their master (spec/PROTOCOL.md, section 13)."""

from functools import partial

from plan.commitments import PlainWords, padded, weight_tail


def members(program, makers):
    """For Program.commit_stack. 'makers' has for each commitment a function that makes its parts in a program."""

    def make(c):
        return padded(makers[c](program), own_tail(program, c), c.all_rows)

    return {c.keep.removeprefix("master/"): (c.all_rows, partial(make, c)) for c in makers}


def own_tail(program, c):
    return weight_tail(program, c.keep.removeprefix("master/"), c.all_rows, c.code.tails)


def commit_stacks(program, makers):
    for stack, code in sorted({c.stack: c.code for c in makers}.items()):
        program.commit_stack(
            stack.removeprefix("master/"),
            members(program, {c: make for c, make in makers.items() if c.stack == stack}),
            code,
        )


class Tie:
    """Commits the copy's pads, and sends its rows' answers at two points. Make it before any row weights are drawn."""

    def __init__(self, engine, makers):
        e, p = self.e, self.p = engine, engine.p
        makers = {c: make for c, make in makers.items() if c.stack != "index"}
        self.commitments = sorted(makers, key=lambda c: c.keep)
        [(stack, code)] = {c.stack: c.code for c in makers}.items()
        with p.tag("tie"):
            self.words = PlainWords(e.largest(sum(c.rows for c in makers)), code.tails - code.skip)
            own_code = e.cut_words([self.words])
            self.tails = e.commit("the copy's pads", self.lay(), own_code)
            self.tails.words = [self.words]
            e.packed.append(p.note("words", self.tails))
            self.z = e.running.coins(point=2)  # the same in all branches
            self.answers = p.answer("tie", stack.removeprefix("master/"), members(p, makers), code, self.z)
            p.note("tie", self.words, z=self.z)
        e.tie = self

    def lay(self):
        p, words, start = self.p, self.words, 0
        words.array = p.zero(p.field("tails", True, row=words.rows, place=words.run, word=words.width))
        for c in self.commitments:
            p.copy(
                words.array.reshape(row=words.rows * words.run, col=words.width).slice("row", start, c.rows),
                own_tail(p, c).slice("col", c.code.skip, words.width),
            )
            start += c.rows
        return [words.array.reshape(row=words.rows, col=words.run * words.width)]

    def join(self, body, length):
        """Joins that the values are right, under the weights of the first fold. 'body' is a card's run of that fold, past its tail."""
        e, p, words, start = self.e, self.p, self.words, 0
        with p.tag("tie"):
            on_points, tails = e.coins(point=self.z.size), self.commitments[0].code.tails
            p.note("tied", words, coins=on_points)
            sample = p.powers(p.field("sample", word=tails), on_points, x=self.z)
            on_rows = e.word_term(words, p.const(1), sample.slice("word", tails - words.width, words.width), each=True)
            for c in self.commitments:
                p.copy(on_rows.slice("place", start, c.rows), c.mix.at(fold=0).rename(row="place"))
                start += c.rows
            e.constant(on_rows.rename(place="row"), on_points, self.answers, scale=-1)
            powers = p.field("powers", col=tails + p.cards * body.size)
            p.powers(powers, on_points, x=self.z, share=tails)
            p.clear(powers.slice("col", tails + length, -length % p.cards))
            e.term(body, powers.slice("col", tails, p.cards * body.size).share("col", p.cards).reshape(**body.axes))
            self.tails.parts, words.done = (
                self.lay(),
                True,
            )  # They are made again, so that they hold no memory until now.
