# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What the chain asks of the engine (spec/LONG.md): parking, roots that wait, and steps beside a tick's."""

import math
from contextlib import contextmanager, nullcontext
from dataclasses import astuple
from functools import cache
from types import SimpleNamespace

from plan import binary, onefold, program
from plan.advice import Advice, Page
from plan.indexed import Index
from plan.matrices import Matrix

FOLD_BITS = 132  # of a round that folds binary roots, with its work


@cache
def fold_error(code):
    """As the audit counts it, which trades errors of positions for those of folds."""
    n, k, t = code.n, round(code.rate * code.n), code.t
    folds = lambda miss: onefold.errors(
        n, k, miss ** (1 / t), binary.TOSSES, binary.COINS, code.points * math.log2(binary.COINS / k)
    )[1]
    return max(
        folds(min((math.sqrt(k / n) ** t * 2 ** (i / 16) for i in range(1, 64)), key=lambda x: x + sum(folds(x))))
    )


def weigh_columns(root, piece, start, term, reads, own=()):
    """Gives a binary root a term on the columns of a piece from 'start' on."""
    [at], [words] = root.at[piece], [cut[1] for cut in root.message["cuts"] if root.pieces[cut[0]] is piece]
    assert words % 64 == 0
    root.terms.append(term | at | {"R": 2 * words // at["shape"][1], "start": start})
    root.late.append({key: x for key, x in root.terms[-1].items() if key != "sums"})
    root.reads += reads
    root.late_reads += reads
    root.own_reads += own


class Program(program.Program):
    @contextmanager
    def at_once(self, thin):
        """For lines that a thin program runs where they stand."""
        start = len(self.lines)
        with self.clear_lines() if thin else nullcontext():
            yield
        for line in (
            x
            for x in self.lines[start:]
            if thin and x.op not in ("buf", "const") and x.fields and x.fields.get("clear")
        ):
            line.fields["~now"] = True

    def call(self, name, *args, **more):
        late, self.is_late = self.is_late, self.is_late and name not in (
            "park",
            "unpark",
            "await",
        )  # These need no prime.
        super().call(name, *args, **more)
        self.is_late = late

    def emit(self, op, *args, **more):
        super().emit(op, *args, **more)
        if op in ("exponents", "foldopen", "foldweigh"):
            self.note("toss_line", self.lines[-1])

    def assign(self):
        lines, written = super().assign(), set()
        for line in lines:
            early = [
                b
                for side in line.who
                for b in line.reads[side]
                if b.kind in ("list", "field", "g127") and b not in written and b not in line.writes
            ]
            assert not early, f"{line.op} reads {early[0].name} before it is written"
            written.update(line.writes)
        return lines

    def flips(self, /, **axes):
        """A list of 0s and 1s."""
        out = self.new("list", "flips", **axes)
        self.emit("coinbits", {"out": out.buffer.name, "first": self.first()}, (), [out])
        return out

    def draw(self, n, /, **axes):
        out = self.new("list", "drawn", **axes)
        assert out.size <= n
        self.emit("draw", {"out": out.buffer.name, "n": n, "first": self.first()}, (), [out])
        return out

    def bring(self, *arrays):
        """Marks a use, so that what was dropped comes back here."""
        self.emit("drop", {"buffer": None}, arrays, must="p")

    def park(self, array):
        """A later reader brings it back, and drop lets it go again."""
        self.call("park", key := {"key": "parked " + array.buffer.name}, {"in": array})
        with self.recipe():
            self.call("unpark", key, writes={"out": array})


INDEX = (  # All lengths pick from these matrices. Programs without a tape commit all, and so share one index.
    (2097152, ((9, 228), (8, 416), (8, 416)), 143, 16, 23, 2, 11),
    (4194304, ((9, 228), (9, 228), (9, 228)), 143, 32, 23, 2, 11),
    (11870208, ((10, 324), (10, 324), (10, 324)), 101, 32, 24, 2, 11),
    (15843328, ((10, 188), (10, 188), (10, 188)), 175, 64, 24, 2, 9),
    (17776640, ((10, 232), (10, 232), (10, 232)), 141, 64, 24, 2, 10),
    (28229632, ((10, 344), (11, 188), (11, 188)), 87, 64, 24, 2, 10),
)


class OneIndex(Index):
    @property
    def fixed(self):
        return [Matrix(*x) for x in INDEX]

    def pick(self, pick, places, rows, *more, **_):
        return next(x for x in self.fixed if x.slots >= places and (rows <= 256 or x.dealings[1][0] <= 10))

    def close(self):
        self.closing = True
        super().close()
        self.closing = False


class TwoPages(Advice):
    """A tick's second page waits for the held tables, under their root. One check ends both tests."""

    def __init__(self, engine):
        super().__init__(engine)
        self.slow, self.lefts = Page(engine), []

    @property
    def pending(self):
        return super().pending or self.slow.sections

    def lay_slow(self):
        if not self.slow.sections or self.slow in self.hashed:
            return []
        self.p.waiting.join()
        self.hashed.append(self.slow)
        self.slow.last = math.inf
        with self.p.tag("advice"):
            return [self.slow.lay()]

    def before_root_A(self):
        if (
            self.slow.sections and self.slow not in self.hashed
        ):  # No held table is hashed now, so it takes a root of its own.
            self.e.hash([])
        return super().before_root_A()

    def after_root_A(self):
        slow, self.slow = self.slow, Page(self.e)
        self.tests = 1 + bool(slow.late)
        super().after_root_A()
        if slow.late:
            self.page, new = slow, self.page
            super().after_root_A()
            self.page = new

    def check(self, left):
        if self.tests == 1:
            return super().check(left)
        self.lefts.append(left)
        if len(self.lefts) == 2:
            both = self.p.field("tests", i=2)
            for i, x in enumerate(self.lefts):
                self.p.sum(both.at(i=i), x)
            self.lefts = super().check(both) or []


class Engine(binary.Binary):
    holds = False  # whether the next tables to be hashed wait for the run

    def hash(self, tables, riders=False):
        if self.holds:
            self.long_held.update(tables)
        if self.advice and (self.holds or not tables):
            tables = [*tables, *self.advice.lay_slow()]
        self.holds = False
        super().hash(tables, riders)

    def united(self, sizes):
        return (
            {*map(astuple, self.index.fixed)}
            if getattr(self.index, "closing", False) and not self.settings.tape
            else super().united(sizes)
        )

    def __init__(self, *args, **settings):
        super().__init__(*args, **settings)
        if not self.p.toy and self.cards == 8 and not self.settings.index_list:
            self.index = OneIndex(self)
        self.with_C, self.after_C, self.kept, self.ends, self.long_held = [], [], [], [], set()

    def open_weights(self, c):
        if c:  # A region closes like weights, but has no commitment.
            super().open_weights(c)

    def move(self, table, planes):
        """A hashed table's planes are now in this buffer."""
        if table.words.planes.buffer is table.planes.buffer:
            root, old, new = table.words.root, table.planes.buffer, planes.buffer
            root.pieces, root.at[new] = [new if b is old else b for b in root.pieces], root.at[old]
            root.message["pieces"] = [b.name for b in root.pieces]
            table.words.planes = planes
        table.planes = planes

    def waiting_root(self, tables, pieces):
        """A root over these tables and further pieces. It isn't folded before its .wait is done.
        One with tables also takes the folded rows of earlier roots, whose tables can then die."""
        root = self.commit_root(
            [(t.planes.buffer, *t.shape[1:], t.R) for t in tables]
            + [(b, b.n * (4 if b.kind == "g127" else 1) // 128, 1, 128) for b in pieces],
            self.fold_roots() if tables else [],
        )
        root.wait = SimpleNamespace(done=False)
        for t in tables:
            t.words = binary.BinaryWords(root, t.planes)
        self.roots[root] += [root.wait, *(t.words for t in tables)]
        self.waiting.update(tables)
        return root

    closings = 3

    def work_to_fold(self, roots):
        if self.p.toy:
            return super().work_to_fold(roots)
        return max(binary.FOLD_WORK, math.ceil(FOLD_BITS + math.log2(sum(fold_error(root.code) for root in roots))))

    def fill_sheet_C(self, tick):
        """A step in with_C lays arrays in the sheet, which then stays open. It returns a step that follows the root."""
        super().fill_sheet_C(tick)
        self.kept += [self.sheet_C] * bool(self.with_C)
        self.after_C, self.with_C = [lay(self.sheet_C) for lay in self.with_C], []

    def fix_readings(self, sheet, grams):
        super().fix_readings(sheet, grams)
        while self.after_C:
            self.after_C.pop()()

    def awaits_terms(self, sheet):
        return super().awaits_terms(sheet) or sheet in self.kept

    def end_equation(self):
        while self.ends:
            self.ends.pop()()
        super().end_equation()
