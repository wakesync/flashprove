# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes a program's schedule for the kernel. README.md says how far planner and folder are trusted.

With the setting "moves" the planner logs its steps by Program.note(event, thing, ...). Once it has finished, each goes to the
method on_event here, which takes the same step on named terms. A method may yield (event, thing) to wait for that note and
get its fields, or a Summand to wait for the end of its sum-check.
"""

from bisect import bisect
import atexit
import gc
import os
from collections import defaultdict
from contextlib import ExitStack
from functools import cache
from hashlib import blake2b, file_digest
from inspect import isgenerator
from itertools import count
from pathlib import Path

from plan.extra import mixins
from plan.moves.classed import Classed
from plan.moves.clients import Clients
from plan.moves.closing import Closing
from plan.moves.filed import Files
from plan.moves.fingerprints import Fingerprints
from plan import thin
from plan.moves.indexed import FIRST, Indexed, below
from plan.moves import samples
from plan.moves.once import Once
from plan.moves.openings import Openings
from plan.moves.ordering import Ordering
from plan.moves.pages import Pages
from plan.moves.plans import Noting, Plans
from plan.moves.rooms import Rooms
from plan.moves.schedule import Schedule
from plan.moves.shares import write_lines
from plan.moves.large import Large
from plan.moves.later import Later
from plan.moves.sieves import Sieves
from plan.moves.algebra import Work
from plan.moves.charts import Charts
from plan.moves.strings import Strings
from plan.moves.sumchecks import Sumchecks, eq_leaf
from plan.moves.syntax import WORDS, Gap, Leaf, Var, Writer, aff, coin, define, in_field, props, tie, vec
from plan.moves.tape import Taped
from plan.moves.tiles import Tiled
from plan.moves.ticks import Ticks
from plan.moves.wholes import Wholes
from plan.moves.twins import Twins
from plan.moves.fill import Fills
from plan.moves.tenants import Tenants  # hybrid
from plan.program import PRIME, strings
from plan.progress import forked, left_over, spare, told

# The order of these imports fixes the numbers of variables, and so the schedules' bytes. The chain's come last, and make no variables.
FAR, PAIRS = (mixins(f"plan.moves.chain.{x}") for x in ("far_clients.FarClients", "pairs.Pairs"))
CHAIN = mixins(*(f"plan.moves.chain.{x}" for x in ("run.Chain", "links.Links", "carry.Carry")))

IN_FOURS = 16  # the kernel's mark for the tree of a binary root


class Replay(Schedule):
    plans, promised = False, {}
    late = field = None  # While a tick's late equation runs, it takes the notes (late.py).

    def __init__(self, F, *side):
        super().__init__(*side)
        self.branches = [self]
        self.F, self.p, self.cards = F, F.program, F.program.cards
        self.parts, self.trace, self.sleeping = {}, [], defaultdict(list)
        self.leaves = {}  # buffer -> a leaf on its entries, with the card first if each has its own
        self.lines, self.within_label = (
            {},
            {},
        )  # by buffer, the line that reads its coins and its round; by line, where its strings lie
        self.fed, self.piles = {}, defaultdict(dict)  # buffer of coins -> {array: its label}
        for array, _ in self.notes("coins"):
            self.piles[array.buffer][array] = None
        self.singles = {
            array: None for array, _ in self.notes("singles")
        }  # Each of their coins has a label, so that they can be a point.

    def notes(self, event):
        """All of them, past and to come."""
        return [(thing, fields) for name, _, thing, fields in self.p.log if name == event]

    def run(self):
        self.ahead = told("schedule, step 1 of 5: reasons", self.p.log)
        self.taped
        Later.on = True
        return self.go_on()

    def go_on(self):
        """Up to the hand-over or the end."""
        for event, tag, thing, fields in self.ahead:
            self.where = Later.where = f"{event} at {tag}, round {self.now}"
            try:
                with in_field((moves := self.late or self).field):
                    if method := getattr(moves, "on_" + event, None):
                        moves.resume(method(thing, **fields))
                    moves.signal((event, thing), fields)
            except Exception as error:
                error.add_note(self.where)
                raise
            if event == "handover":
                break
        return self

    def resume(self, steps, value=None):
        if isgenerator(steps) and (key := next_key(steps, value)) is not None:
            self.sleeping[identity(key)].append(steps)

    def signal(self, key, value=None):
        for steps in self.sleeping.pop(identity(key), ()):
            self.resume(steps, value)

    # Coins and arrays

    def on_line(self, line):
        if "fixed" in line.fields:
            return
        if line.op == "work":
            return self.draw(line.fields["bits"])
        if line.op == "turns":
            self.message("filler", line.fields["n"] * line.fields["fill"], line.fields["fill"], line.fields["work"])
            for _ in range(self.p.reserved[line] * (not self.taped)):
                self.label(1, self.now)
            return self.draw(line.fields["work"])
        self.lines[buffer := line.writes[0]] = line, self.now - 1
        for i, (array, end) in enumerate(
            zip(self.piles[buffer], [*(a.offset for a in self.piles[buffer]), buffer.n][1:])
        ):
            key = line.fields["first"], i
            if array in self.singles:
                self.singles[array] = tuple(
                    self.label(1, self.now - 1, key + (j,) * bool(j)) for j in range(array.size)
                )
            else:
                self.piles[buffer][array] = self.label((end - array.offset) * self.copies_of(buffer), self.now - 1, key)

    def point(self, r):
        """The names of a run of single coins."""
        whole = self.all_coins(r)
        return self.singles[whole][r.offset - whole.offset :][: r.size]

    def on_eq(self, array):
        self.leaves[array.buffer] = eq_leaf(self.point(array.r), array.buffer.n)

    def copies_of(self, buffer):
        return self.cards if buffer.each else 1

    def strings(self, *outputs):
        """One label for the lines that drew these bits, lists or matrices, one after the other."""
        (head, round), end = self.lines[outputs[0].buffers()[0]], 0
        for buffer in (x.buffers()[0] for x in outputs):
            line, same = self.lines[buffer]
            assert same == round
            self.within_label[line], end = (head.fields["first"], end), end + strings(line) * self.copies_of(buffer)
        return self.label(end, round, (head.fields["first"], 0))

    def number_strings(self):
        """Until now a line's first string was only a name, the same for lines that share their strings."""
        for line, round in self.lines.values():
            name, offset = self.within_label.get(line, (line.fields["first"], 0))
            if (label := self.common.get((round, (name, 0)))) is not None:
                line.fields["first"] = sum(self.rounds[round].counts[:label]) + offset

    def feeds(self, buffer, leaf):
        """The thin verifier may feed this buffer to the tape. The leaf lies like it, with the card first if each has its own."""
        self.fed[buffer.name] = leaf
        return leaf

    def coin_name(self, array):
        return self.piles[array.buffer][self.all_coins(array)]

    def all_coins(self, array):
        wholes = self.in_order(array.buffer)
        return wholes[bisect(wholes, array.offset, key=lambda whole: whole.offset) - 1]

    @cache
    def in_order(self, buffer):
        return sorted(self.piles[buffer], key=lambda whole: whole.offset)

    def array(self, array, index={}, /, **more):
        """An entry of a view of coins, or of a buffer in self.leaves. Its axes and "card" take what aff() does."""
        buffer, index = array.buffer, index | more
        card = aff(index["card"] if array.per_card and self.cards > 1 else 0)
        assert not array.picks and all(axis in index for axis, n in array.axes.items() if n > 1), f"{array} at {index}"
        at = sum(
            (aff(index.get(axis, 0)) * stride for axis, stride in array.strides.items()),
            array.offset + card * array.card,
        ).normal()
        if run := getattr(buffer, "words", None):
            return self.run_of_words(*run)(at)
        if buffer in self.leaves:
            return self.leaves[buffer](*[card] * buffer.each, at)
        whole = self.all_coins(array)
        at = (at._replace(c=at.c - whole.offset) + card * (buffer.each * whole.size)).normal()
        if ks := self.singles.get(whole):
            return coin(ks[at.c]) if at.most == at.c else listed_coins(ks)(at)
        return coin(self.coin_name(array)) if at.most == 0 else vec(self.coin_name(array), at)

    def public(self, name, shape, form, values):
        """Data of the statement: "dense", or "pick" for a one-hot in the last index."""
        self.data[leaf := Leaf(name, shape, shown=True)] = form, list(values)
        return leaf

    # The file

    @property
    def unfilled(self):
        """Data of the index that no file has."""
        return [leaf for n, leaf in self.index.named.items() if n in (0, 5, 6)]

    @property
    def carries(self):
        return bool(self.index.leaves and not self.p.once)

    def writer(self, file, reserved):
        first, listed, named = self.branches[0], self.index.leaves, self.index.named
        writer, carries = Writer(file, reserved), self.carries
        writer.words_seen |= {i: i for i in range(8) if carries}
        writer.skipped = 2**20 * self.p.header.get("link", False) + 4096 * bool(
            carries and first.tie
        )  # These run beside other data.
        if named:
            under = below([named[1]])[:0:-1]  # Equal indexes get equal numbers, also for their variables.
            own = {leaf: FIRST + n for n, leaf in named.items()} | dict(zip([*listed, *under], count(FIRST + (2**16 if first.p.once else 8))))
            writer.ids, writer.skipped = writer.ids | own, writer.skipped - len(own)
            first.p.once or writer.put([leaf.move for leaf in (*under, *map(named.get, (1, 2, 3)))])  # There the rules come first.
            writer.numbers = {kind: Gap() for kind in writer.numbers}
        return writer

    def head(self, file, reserved, moves):
        first, listed, writer = self.branches[0], self.index.leaves, self.writer(file, reserved)
        shapes = (
            [(leaf, leaf.tops) for leaf in leaves] for leaves in ([*self.unfilled * (not first.p.once), *listed, *self.data], self.own[1:])
        )
        # Writes nothing; their leaves and variables get the first numbers.
        writer.put((shapes := tuple(shapes), [props(x.goals | x.promised) for x in self.branches], list(self.tables)))
        writer.numbers = {kind: Gap() for kind in writer.numbers}
        writer.line((PRIME, first.code, first.rows, first.tails, first.slots, first.classes, self.own[0].tops))
        near = ("near", first.third.word.rows, first.third.word.code) if first.p.once and first.third else ()
        writer.line((*shapes, list(self.tables), list(self.laws), [props(x.goals) for x in self.branches], *near))
        writer.line(
            (
                self.certs,
                [
                    IN_FOURS if move[1].narrow and not hasattr(move[1], "in_twos") else 1
                    for move in moves
                    if move[0] == "commit" and not first.tie
                ],
            )
        )
        writer.line([*((leaf, leaf.data) for leaf in listed if hasattr(leaf, "data")), *self.data.items()])
        return writer

    def head_ahead(self, reserved):
        """The variable HEAD names a file for the lines that the tapes rest on (plan/taped.py)."""

        def write():
            with open(f"{path}.part", "w") as file:
                self.head(file, reserved, ())
            if left_over() > 2e9 + 70 * os.path.getsize(file.name):  # for the kernel's program
                os.replace(file.name, path)

        if (path := os.environ.get("HEAD")) and self.branches[0].taped:
            return forked(write)

    def write(self, path):
        Later.on and not self.looked and self.look_ahead()
        self.end_waiting()
        for leaf in (leaf for leaf in self.data if hasattr(leaf, "large")):  # Clients read the layout.
            leaf.shown = True
        first, listed = self.branches[0], self.index.leaves
        third, carries = first.third, self.carries
        third and first.define_index()
        reserved = self.all_reserved = (
            first.reserved
            + [Leaf("unused", ()) for _ in range(13 - len(first.reserved)) if carries]
            + listed * (not third)
        )
        child = self.head_ahead(reserved)
        ordering = (Noting if self.plans else Ordering)(
            self, self.branches, given := [*reserved, *self.unfilled, *listed, *self.data, *self.own]
        )
        assert not (left := ordering.left()), "\n".join([f"{len(left)} things stay open:", *left[:8]])
        child and os.waitpid(child, 0)
        plans = self.plans and Plans(self, ordering, given)
        for x in () if self.p.header.keys() & {"tape", "thin"} else {self, *self.branches}:
            x.number_strings()
        if (bare := len(self.notes("one_slot"))) or self.own[1:]:
            with open(f"{path}.ends", "w") as file:
                print(*(3, -1, 0) if bare else first.ends.for_clients(), file=file)
        if guard := first.guard:
            with open(f"{path}.guard", "w") as file:  # The verdict is the last leaf that the kernel starts with.
                print(
                    *guard.word.code,
                    guard.word.rows,
                    guard.tails,
                    *(
                        [bare or first.ends.safeguard.verdicts, len(reserved) + len(self.data) + len(self.own) - 2]
                        if bare or first.reads
                        else [0, 0]
                    ),
                    file=file,
                )
        with open(path, "w") as file, open(f"{path}.names", "w") as names, ExitStack() as files:
            writer = self.head(file, reserved, ordering.moves)
            writer.line(self.kinds)
            writer.line(len(moves := plans.moves if plans else list(ordering.with_forgetting())))
            files.callback(write_lines(writer, moves, "schedule, step 4 of 5: writing moves"))
            if third and not first.p.once:
                with open(f"{path}.index", "w") as writer.file:
                    first.write_index(writer, [side for move in moves for side in ordering.owners.get(id(move), ())])
            if first.tie:
                with open(f"{path}.tie", "w") as writer.file:
                    writer.line(first.tie)
            with open(f"{path}.named", "w") as writer.file:
                for line in (line for x in self.branches if x.goals for line in x.named()):
                    writer.line(line)
            if plans:
                plans.write(path, writer, files)
            for leaf, number in writer.ids.items():
                print("leaf", number, leaf, leaf.shape, file=names)
            for word, number in WORDS.items():
                print("variable", writer.words_seen.get(number), word, file=names)
            for where, ks, public, coefs in (item for x in self.branches for item in x.trace):
                print(
                    f"{where}: from round {ks[0][0]}, -phi {writer.ids[public.of]}, coefs",
                    *(writer.ids.get(x.of) for x in coefs),
                    file=names,
                )
        with open(path, "rb") as file, open(f"{path}.texts", "w") as texts:
            self.p.header["plan"] = file_digest(file, lambda: blake2b(digest_size=32)).hexdigest()
            print(
                self.p.header.get("model", ""),
                self.p.header["plan"],
                *[self.p.header.get("safeguard")] * bool(guard),
                sep="\n",
                file=texts,
            )
        first.p.once and not third or thin.keyed(path, self.p.header)
        if first.tie:
            with open(f"{path}.bound", "w") as file:
                print(self.p.header["plan"].encode().hex(), file=file)
        for end in ("", ".ends", ".guard", ".index", ".tie", ".named", ".fill", ".texts", ".keyed", ".bound") * Path(
            f"{path}.real.plans"
        ).exists():
            if Path(path + end).exists() and not (link := Path(f"{path}.real{end}")).exists():
                link.symlink_to(Path(path + end).name)


class Moves(
    Tenants,  # hybrid
    Twins,
    Files,
    Pages,
    Rooms,
    Classed,
    Tiled,
    *CHAIN,
    Large,
    Taped,
    Fills,
    Indexed,
    Closing,
    Fingerprints,
    Once,
    *FAR,
    Clients,
    *PAIRS,
    Charts,
    Sieves,
    Ticks,
    Wholes,
    Openings,
    Sumchecks,
    Replay,
):
    pass


def replay(F, *side):
    """The setting moves="plans" adds the honest prover's plans."""
    from plan.moves.honest_once import Planned

    gc.disable()  # Nearly all that a replay makes stays alive.
    gc.freeze()
    atexit.register(gc.freeze)
    return (Planned if F.engine.settings.moves == "plans" else Moves)(F, *side)


def write_taped(functions, path, write, meanwhile=None):
    """write() writes the program, whose thin form then numbers strings and inputs.
    meanwhile(path, functions) starts work on these files, and returns what waits for its result."""
    common, Work.standing = {}, {}
    first, *_ = branches = [replay(F, side, common).run() for side, F in enumerate(functions)]
    strings = Strings(first.close(branches).branches if first.taped else branches)
    rooms = {b: (b.n, b.digits) for line in first.p.lines for b in line.writes} if first.p.nothing else {}
    first.plans and first.writers
    first.look_ahead()
    write()
    for b, sizes in rooms.items():  # The model's program has live sizes by now.
        b.n, b.digits = sizes
    places = thin.write(path, strings)
    gc.freeze()
    result = (
        meanwhile(path, functions) if meanwhile and not (rooms and (first.p.once or spare(1 / 3) < 0)) else lambda: None
    )  # A class's one-time schedule changes its frames.
    if first.taped:
        first.with_inputs(strings.inputs(*places))
    first.write(f"{path}.moves")
    found = result()
    thin.seal(path)
    return found


@cache
def listed_coins(ks):
    i = Var("i", len(ks))
    return define("coins", [i], *(tie(i, j) * coin(k) for j, k in enumerate(ks)))


def identity(key):
    return (key[0], id(key[1])) if isinstance(key, tuple) else id(key)


def next_key(steps, value):
    try:
        return steps.send(value)
    except StopIteration:
        return None
