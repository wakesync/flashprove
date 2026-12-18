# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A function's declarations and steps (README.md)."""

import gc
import os
import sys
from contextlib import nullcontext
from dataclasses import replace
from functools import partial
from hashlib import blake2b
from numbers import Integral
from math import prod
from pathlib import Path
from types import SimpleNamespace

from plan import bounds, engine, thin
from plan.advice import Advice
from plan.audit import aside, audit, certify, findings
from plan.codes import SLACK, for_weights
from plan.commitments import LongRows
from plan.copies import Copy
from plan.exact import mask_table
from plan.formulas import formula, unpack
from plan.indexed import rehearsed
from plan.late import LateTerms
from plan.moves.layout import ask_late, end_frames
from plan.progress import forked, spare
from plan.moves.replay import replay, write_taped
from plan.named import name_frames
from plan.paged_copies import PagedCopy
from plan.pages import Pages
from plan.program import Program, round_up, row_major
from plan.rooms import is_roomy, masks_of, solid
from plan.secret import join_secret_forms
from plan.binary import Binary
from plan.short import Short
from plan.size import size as proof_size
from plan.tenants import Tenants  # hybrid
from plan.tensors import Axis, Leaf, Map, Part, Public, Table, Told, Virtual, Weight, among, flat, size, sizes
from plan.terms import Terms
from plan.tie import commit_stacks
from plan.tiles import Tiles
from plan.words import DIGITS, Words

sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))

RUNNING = (
    "weight_running",
    "across",
    "limbs",
    "second_running",
    "second_rate_bits",
)  # the settings that links take from a setup


def running(settings):
    """For a setup's header."""
    return {key: getattr(settings, key) for key in RUNNING}


def axes(**named):
    made = tuple(Axis(name, n) for name, n in named.items())
    return made if len(made) > 1 else made[0]


# names of buffers by which the audit goes
READ = "nothing advice tails phi weights hidden coins coef powers told listed theta bits fold pushed padded".split()
READ += "signs", "zeros", "long rows", "addresses", "sample", "pad", "numbers", "spelled", "const"
READ += ["late numbers", "row values", "on features", "G and z", *"piece starts counts G U Y r z".split()]
READ += "owed tenants vacant folds pages".split()


def own_name(name):
    if name.partition(".")[0] in READ or name.startswith(("house of ", "drawn on side")):
        raise ValueError(f"the planner keeps the name {name}")


def new_array(program, kind, name, axes, digits=None):
    """A buffer on these axes. The cards hold it if the first is theirs."""
    own_name(name)
    each = bool(axes) and axes[0].is_card
    if each and axes[0].size != program.cards:
        raise ValueError(f"the cards can't hold {axes[0]}")
    return program.new(kind, name, each, digits, **sizes(axes[each:]))


class Ended(list):
    def append(self, *_):
        raise ValueError("a rule came after the end")

    extend = insert = remove = pop = clear = __iadd__ = __setitem__ = __delitem__ = append


class Weights(dict):
    """One commitment's tensors, by key."""

    __hash__, __eq__, __ne__ = object.__hash__, object.__eq__, object.__ne__
    padded = False  # whether honest files are 0 past the masks under which rules read them

    def __init__(self, program, name, shapes, shape=0, settings=None, least=0):
        self.program, self.name, self.shapes, self.shape, self.settings = program, name, dict(shapes), shape, settings
        name, self.least = name.partition("+")[0], least
        for part, (key, (rows, columns, digits)) in enumerate(shapes.items()):
            path = key if "/" in key else f"{name}/{key}"
            file = new_array(program, "int", path, flat((rows, columns)), digits)
            self[key] = Weight(path, self, part, flat(rows), flat(columns), file)
            self[key].file = file
        if shape and settings.tiled and name not in ("safeguard", "words"):
            self.long_rows = Tiles(program, self.name, self.values(), settings, settings.tiles)
            self.across, self.parts = self.long_rows.across, [self.long_rows.dealt()]
            return
        if settings is False:  # Nothing is planned.
            self.long_rows, self.across, self.parts = 0, 0, []
            return
        plain = lambda w, n: int(n) if type(w.file.buffer.n) is int else n  # It fills its rooms.
        parts = [
            w.file.reshape(row=plain(w, w.file.size // size(w.columns)), col=plain(w, size(w.columns)))
            for w in self.values()
        ]
        parts = [
            part.but(axes={a: solid(n) for a, n in part.axes.items()}, strides=None) if is_roomy(part.size) else part
            for part in parts
        ]
        parts = [part if part.per_card else part.share("row", program.cards) for part in parts]
        step = 2**13 if name == "safeguard" and not program.toy else 1  # Lean's verifier reads its steps so.
        self.long_rows = shape and LongRows(program, parts, shape, settings, across=True, least=least, step=step)
        self.across = shape and self.long_rows.across
        for w in self.values() if self.across and not program.once else ():
            w.shorten_line(self.long_rows.width, max(least, 16 * self.long_rows.width))
        self.parts = [self.long_rows.dealt()] if self.across else self.long_rows.parts if shape else parts

    def __repr__(self):
        return self.name

    def layout(self):
        """Where each tensor lies in the committed rows. The sizes in a head don't fix this."""
        long = self.long_rows
        if isinstance(long, Tiles):
            return self.name, long.layout(), self.across
        tensors = [
            (w.name, size(w.rows), size(w.columns), long and (*long.where[long.tensors[w.part]], long.width))
            for w in self.values()
        ]
        return self.name, tensors, [part.axes for part in (long or self).parts], self.across

    def fetched(self, program, deal=True):
        """The commitment's parts, in new buffers."""
        w = Weights(program, self.name, self.shapes, self.shape, self.settings, self.least)
        upload("fetch", [w])
        upload("await", [w])
        parts = w.long_rows.fill() if w.long_rows else w.parts
        return [program.deal(w.parts[0], parts)] if w.across and deal else parts

    def fetch_again(self):
        """Moves the tensors to new buffers, so that they hold no memory from their last use until now."""
        new = Weights(self.program, self.name, self.shapes, self.shape, self.settings, self.least)
        for key, w in self.items():
            w.array, w.file = new[key].array, new[key].file
        self.handle.parts, self.handle.long_rows = new.parts, new.long_rows
        upload("fetch", [self])
        upload("await", [self])


def upload(step, things):
    for thing in things:
        for w in thing.values() if isinstance(thing, dict) else [thing]:
            w.commitment.program.call(step, {"file": w.name}, writes={"out": w.file})


class Function:
    """With plan=False it only records rules and calls, for plan.check. With may_wrap, for timing, rules that may wrap
    make the yes say UNCERTIFIED in place of being refused. words_of is a program whose words it starts from. Other settings go to the engine.
    """

    def __init__(
        self,
        name,
        cards=1,
        toy=True,
        config=None,
        plan=True,
        balance=False,
        may_wrap=False,
        writers=None,
        terms=Terms,
        exact=False,
        words_of=None,
        **settings,
    ):
        if plan and not toy:
            gc.disable()  # Nearly all that a plan makes stays alive.
        settings = rehearsed(toy or not plan, settings)
        writers = writers or (Program, Short if settings.get("once") else Binary)
        if settings.get("pages"):
            writers = writers[0], type("Paged", (Pages, writers[1]), {})
        if settings.get("tenants") and not settings.get("once"):  # hybrid
            writers = writers[0], type("Shared", (Tenants, writers[1]), {})  # hybrid
        self.program = writers[0](name, cards, toy, config)
        self.tag = self.program.tag
        self.card = Axis("card", cards, is_card=True, kept=True)
        self.plan = plan
        if plan:
            self.engine = writers[1](self.program, **settings)
            self.engine.whole_bits = lambda: self.whole_bits
            self.engine.advice = exact and self.engine.settings.advice and Advice(self.engine)
            self.terms = terms(self.program, self.engine, balance)
        self.tables, self.commitments, self.stores, self.calls, self.joined = [], [], [], [], []
        self.waiting, self.latest = (
            [],
            {},
        )  # (rule, its bits if it says "whole"); by rule, a table whose tick it won't outwait
        self.may_wrap = may_wrap
        self.before_tick = lambda tables: ([], [])  # It returns further tables to tick, and to hash under root A.
        self.late, self.exact_rules, self.exact_copies, self.parts = plan and LateTerms(self, balance), set(), [], []
        self.lead = (
            lambda terms, tables, rules: rules
        )  # It may join a tick's exact rules and move their terms, and returns the others.
        self.weight_size = lambda w: 256**w.array.buffer.digits  # which the one-time program must prove
        self.bit_weights = ()  # the ends of the names of bf16 weights that the one-time program shows to be 0 or 1
        self.facts, self.compared = (
            [],
            [],
        )  # see known(); (tensor, the size of what a client or a rule's case equates it with)
        self.usual_rules = set()  # those that joined modulo the fixed prime
        self.reaches = []  # whole tensors, and their reach when they joined
        self.in_field = set()  # rules and whole tensors that need only hold modulo the prime
        self.lineup = ""  # Names the function for the kernel's side.
        self.part_of = {}  # a switch -> one that is on if it is
        self.stated_masks = []  # The schedule has their rules, also if nothing reads them.
        self.laid_like = {}  # by name, the weights of a batch, if these have other axes; the layout's text takes theirs
        self.ahead = False  # see write_ahead()
        self.further = None  # writes a file from the written program, and returns whether it fails
        self.whole_bits = 92  # The kernel's schedule says that whole tensors are no larger.
        self.multiples = {}  # a rule -> a power of two that other rules make it a multiple of
        self.copies, self.past, self.closed, self.ticked = [], [], set(), []
        self.unhashed, self.after_hash = [], []  # see hash_soon()
        self.words, self.program.told = None, Words(words_of, settings.get("follows"))
        if room := plan and self.engine.settings.words:
            width = self.engine.settings.running_width
            row, place, word = (
                Axis(f"words_{name}", n, kept=True)
                for name, n in dict(
                    row=max(room // cards // width // 64, 1), place=min(room // cards // width, 64), word=width
                ).items()
            )
            self.weights("words", {"all": ((self.card, row, place), word, DIGITS)})
            self.words, self.program.told.room, self.program.told.share = self.commitments.pop(), room, room // cards
        self.once = None  # the facts of a one-time program (once.py)
        self.lasting = set()  # tables and weights for whose end no advice should wait

    # Declarations

    def another_card(self, name):
        return Axis(name, self.card.size, is_card=True)

    def table(self, name, place, slots, lanes, fields, chunk=(), hashed=False, align=4, rows=0):
        own_name(name)
        t = Table(name, self.card, place, slots, lanes, fields, chunk, hashed, align)
        assert size(t.place) % self.card.size == 0, f"the places of {name} don't divide among the cards"
        t.fill_places(rows)
        t.planes = self.program.planes(name, prod(t.shape), round_up(t.abreast * t.width, align))
        self.tables.append(t)
        return t

    def code_bits(self, t, forms):
        """Under binary roots, only these forms of the hashed table are committed. The entry rules must make each 0 or 1, and leave one setting for them."""
        assert t.hashed and not any(form.c0 for form in forms)
        if self.plan and isinstance(self.engine, Binary):
            planes = self.program.planes(t.name + "/codes", prod(t.shape), round_up(t.abreast * len(forms), 4))
            t.coded = SimpleNamespace(
                coefs=[[int(form.coefs.get(i, 0)) for i in range(t.width)] for form in forms], planes=planes
            )

    def unread(self):
        """The weights that no rule reads."""
        rules = [a for a, _ in self.joined + self.waiting] + [
            a for t in self.tables for a in t.rules + [a for a, _ in t.wholes]
        ]
        rules, read = rules + [t.varying.coefs for t in self.tables if t.varying], set()
        while rules:
            new = {leaf for term in rules.pop().terms for leaf, _ in term.factors} - read
            read |= new
            rules += [leaf.definition for leaf in new if isinstance(leaf, Virtual)]
        return [w for commitment in self.commitments for w in commitment.values() if w not in read]

    def weights(self, name, shapes, shape=0, least=0, tiles=None):
        settings = self.plan and replace(self.engine.settings_for(name), **{} if tiles is None else {"tiles": tiles})
        w = Weights(
            self.program, name, shapes, self.plan and (shape or self.engine.settings.weight_shape), settings, least
        )
        if self.plan:
            handle = self.engine.weights(name, w.parts)
            w.handle, handle.long_rows, handle.fetch = handle, w.long_rows, partial(w.fetched, self.program, deal=False)
        self.commitments.append(w)
        return w

    def public(self, axes, data):
        return Public(flat(axes), data)

    def told(self, name, axes, data, most):
        """A model's words (spec/HIDING.md, section 6). data fills the rooms."""
        own_name(name)
        self.program.told.axes[name] = {a: int(a.size) for a in flat(axes)}
        return Told(name, flat(axes), data, most)

    def local(self, a, *axes):
        """The stored tensor a, but only where these axes are live."""
        among(a.axes, axes := flat(axes))
        axes = tuple({b: b for b in axes}.get(x, x) for x in a.axes)
        public = isinstance(a, (Public, Virtual)) and not a.reads
        if public and any(masks_of(x.size) - masks_of(b.size) for x, b in zip(a.axes, axes)):
            raise ValueError(f"{a} would lose its mask")
        return Virtual(a.name + "/local", a, axes, a.array.but(axes=a.array.axes | sizes(axes[a.array.per_card :])))

    def map(self, source, target, data):
        return Map(flat(source), flat(target), data)

    def stored(self, name, a, axes, digits):
        if digits == "late":
            self.parts.append(Part(name, a, flat(axes), new_array(self.program, "field", name, flat(axes))))
            return self.parts[-1]
        self.stores.append(Virtual(name, a, flat(axes), new_array(self.program, "int", name, flat(axes), digits)))
        return self.stores[-1]

    def buffer(self, name, kind, axes, each=True, digits=None):
        if isinstance(axes, Integral):
            own_name(name)
            return self.program.new(kind, name, each, digits, i=axes if isinstance(axes, int) else int(axes))
        return new_array(self.program, kind, name, flat(axes), digits)

    def rule(self, a, by=None, on=()):
        """With rooms it holds where all its terms are live, or on these axes."""
        assert a.reads, "a rule must read a table or weights"
        a.becomes_rule(flat(on))
        self.program.frozen.update(x.array.buffer for t in a.terms for x, _ in t.factors if x.array and not x.reads)
        self.latest[a] = by
        self.waiting.append((a, None))

    def exact(self, a, by=None):
        if self.program.once:
            raise ValueError("a one-time program has no exact rules")
        self.rule(a, by)
        self.exact_rules.add(a)

    def whole(self, a, bits):
        assert isinstance(a, Virtual) and a.array, "only a stored tensor can be shown whole"
        if self.program.once:
            raise ValueError("a one-time program has no test of whole numbers")
        self.waiting.append((a, bits))

    def known(self, a, most):
        """States that the product a is at most so large, once the rules that fix its factors hold in the integers.
        plan.bounds trusts this, so give the reason beside it. The proof itself doesn't change."""
        self.facts.append((a, most))

    # Steps

    def arrays(self, things):
        return {
            role: x.planes if isinstance(x, Table) else x.load(self.program) if isinstance(x, Leaf) else x
            for role, x in (things or {}).items()
        }

    def call(self, name, args=None, reads=None, writes=None):
        self.calls.append((name, args, self.arrays(reads), self.arrays(writes)))
        if self.plan:
            self.terms.last_call = len(self.program.lines)
        self.program.call(*self.calls[-1])

    def fetch(self, *weights):
        upload("fetch", weights)

    def wait(self, *weights):
        upload("await", weights)

    def hash(self, *tables):
        self.freeze_hashed(tables)
        if self.plan:
            self.engine.hash([t.handle for t in tables])

    def hash_lasting(self, *tables):
        """For tables that stay open all through the proof. A long code's tree would hold too much memory."""
        if not self.plan:
            return self.hash(*tables)
        settings = self.engine.settings
        self.engine.settings = replace(settings, byte_price=min(settings.byte_price, 10_000))
        self.hash(*tables)
        self.engine.settings = settings

    def hash_soon(self, *tables, then=lambda: None):
        """Hashes the tables and takes a further step. With the setting few_roots, both wait for the next root A."""
        if self.plan and self.engine.settings.few_roots:
            self.unhashed += tables
            self.after_hash.append(then)
        else:
            self.hash(*tables)
            then()

    def freeze_hashed(self, tables):
        for t in tables:
            assert t.hashed and not t.fixed, f"{t} isn't waiting to be hashed"
            self.freeze(t)

    def drop(self, *tensors, cost=3, now=True):
        """Stored forms hold no memory from their last use. Each is unpacked again for its next, and may be dropped at other times too, or with now=False only at those."""
        for a in tensors if self.plan else ():
            with self.program.recipe(cost, bool(a.finish)):
                a.unpack() if a.unpack else unpack(self.program, a)
                if a.finish:
                    a.finish()
            if now:
                self.program.drop(a.array)

    def save_memory(self, room):
        """Stored tensors that their table can give again may be dropped for a while, until all buffers fit in so many bytes."""
        self.program.room = room
        for a in (a for a in self.stores if formula(a) and a.array.buffer not in self.program.recipes):
            factors, plus, shift = formula(a)
            reads = 2 * (len(factors) + bool(plus.coefs)) if factors[1:] or shift else 1
            cost = (
                reads * (0.3 + factors[0].table.width / 8 / a.array.buffer.digits)
                if self.program.thrifty
                else 3 * len(factors)
            )
            with self.program.recipe(cost):
                unpack(self.program, a)

    def settle(self, *tensors):
        self.past += tensors

    def tick(self, *tables, open=(), hash=(), fetch=(), sooner=(), soonest=()):
        """Uploads start behind the tick's reads of its tables, or 'sooner' ahead of them, or 'soonest' ahead of its sum-checks."""
        more, laid = self.before_tick(tables)
        tables, hash, steps = (
            tuple(dict.fromkeys((*tables, *more))),
            list(dict.fromkeys([*hash, *self.unhashed, *laid])),
            self.after_hash,
        )
        self.unhashed, self.after_hash = [], []
        self.freeze_hashed(hash)
        closing = {*tables, *open}
        self.fix(closing)
        for t in tables:
            early = (self.closed | closing) & t.sources()
            assert not early, f"the rules of {t} read {early}, which must close in a later tick"
        due = self.take_rules(closing)
        self.ticked.append(tables)
        if not self.plan:
            self.fetch(*soonest, *sooner, *fetch)
            return self.closed.update(closing)
        self.program.note("due", list(tables), copies=self.copies, due=due)
        for t in (t for t in tables if t.on_copy):  # Its own rules are looser than its copy's.
            waiting = (leaf for terms in self.terms.terms.values() for term in terms for leaf, _ in term.factors)
            assert not t.handle.claims and not any(
                t in leaf.reads for leaf in waiting
            ), f"a term reaches {t} before its planes are fixed"
        ticking = [*tables, *self.copies]
        exact = [a for t in ticking for a in t.exact_rules] + [a for a, _ in due if a in self.exact_rules]
        for t in ticking:
            t.exact_rules = Ended(t.exact_rules)
        if exact and self.program.once:
            raise ValueError("a one-time program has no exact rules")
        if any(getattr(a, "holds", ()) for a in exact):
            raise ValueError("an exact rule came twice")
        self.fix({x for a in exact for x in a.reads if x not in self.copies})
        if self.engine.advice:
            self.engine.advice.lasting = {x.name for x in self.lasting - closing}.union(self.engine.kept)
        masks = [mask_table(self.engine)] if exact or self.late.due(closing) else []
        self.engine.begin_tick([t.handle for t in tables] + masks, hash=[t.handle for t in hash] + masks)
        for step in steps:
            step()
        self.closed |= closing
        self.fetch(*soonest)
        with self.tag("late"):
            late = masks and self.late.tick(*masks, ticking, open, exact)
        self.join(ticking, [rule for rule in due if rule[0] not in self.exact_rules], open, self.past, late)
        sources = {t.handle: t for t in tables}
        self.fetch(*sooner)
        drawn = self.engine.end_tick(lambda: join_secret_forms(self.terms, ticking), lambda: self.fetch(*fetch))
        self.copies = [
            (PagedCopy if hasattr(copy, "region") else Copy)(sources[copy.source], copy, self.program) for copy in drawn
        ]
        for copy in self.copies:
            copy.fixed, copy.rules, copy.wholes = True, tuple(copy.rules), tuple(copy.wholes)
        for copy in (copy for copy in self.copies if copy.source.on_copy):
            copy.source.on_copy(copy)
            self.exact_copies.append(copy)
        self.past = []

    def take_rules(self, closing):
        due = [(a, bits) for a, bits in self.waiting if a.reads & closing or self.latest.get(a) in closing]
        self.waiting = [rule for rule in self.waiting if rule not in due]
        for a, _ in due:
            self.fix(a.reads)
        self.joined += due
        return due

    def join(self, tables, due, open, past, late=None):
        assert not any(a in self.exact_rules for a, _ in due), "exact rules join only in ticks"
        rules = [a for t in tables for a in t.rules] + [a for a, bits in due if bits is None]
        wholes = [w for t in tables for w in t.wholes] + [w for w in due if w[1] is not None]
        self.usual_rules.update(rules)
        self.reaches += ((a, a.reach) for a, _ in wholes)
        with late.closing() if late else nullcontext():
            self.terms.settle(tables, list(open), rules, wholes, past)
        for w in open:
            self.engine.open_weights(w.handle)

    def fix(self, reads):
        """Makes sure that these tables and weights are open and that their references can't change any more."""
        for x in sorted(reads, key=repr):
            assert x not in self.closed, f"{x} has closed"
            if isinstance(x, Table) and not x.fixed:
                assert not x.hashed, f"{x} must be hashed first"
                self.freeze(x)
                self.fix(x.sources())

    def freeze(self, t):
        """Ends the table's rules and hands it to the engine."""
        if t not in self.tables:
            raise ValueError(f"{t} isn't a table of this function")
        if not all(0 <= i < t.width for pair in t.entry_rules for f in pair for i in f.coefs):
            raise ValueError(f"an entry rule has a plane past those of {t}")
        own = [tuple(f.coefs | {None: f.c0} for f in pair) for pair in sorted(t.entry_rules, key=len)]
        t.fixed, t.rules, t.wholes, t.entry_rules = True, Ended(t.rules), Ended(t.wholes), Ended(t.entry_rules)
        t.handle = self.plan and engine.Table(
            self.program, t.name, t.shape, t.abreast, t.width, own, planes=t.planes, align=t.align, coded=t.coded
        )
        if self.plan:
            t.handle.keeps_chunks, t.handle.aside = bool(t.varying and t.varying.axes[2:]), t.aside
            t.handle.tenancy = getattr(t, "tenancy", None)
            self.engine.table_made(t.handle)
            self.program.note("table", t)

    # What the ends of a model need

    def given(self, axes, array):
        axes = flat(axes)
        self.program.frozen.add(array.buffer)
        if array.per_card and axes[0].size != self.card.size:
            raise ValueError(f"the cards can't hold {axes[0]}")
        if any(
            a in axes and array.strides[a] != size(axes[axes.index(a) + 1 :]) for a, n in array.axes.items() if n > 1
        ):
            raise ValueError(f"{array} isn't laid out on {axes}")
        placed = lambda on: {(m, int(s)) for a, s in row_major(on).items() for m in masks_of(on[a])}
        if placed(array.axes) - placed(sizes(axes)):
            raise ValueError(f"{array} would lose its mask")
        return Public(axes, array=array.reshape(**sizes(axes[array.per_card :])))

    def coins(self, axes):
        return self.given(axes, self.engine.coins(i=size(flat(axes))).reshape(**sizes(flat(axes))))

    def masks(self, axes, sealed=None):
        """Committed random words on these axes, the first of which is the card: (their values, their weights).
        'sealed' has the values, if the batch began with them."""
        axes = sizes(flat(axes)[1:])
        return self.engine.sealed_masks(sealed, **axes) if sealed else self.engine.masks(each=True, **axes)

    def tell(self, a, masks, values=None):
        """Sends the tensor a plus the masks, and joins that as a rule. values, if given, is a field array
        that holds a already. Returns the array that was sent."""
        masks, weights = masks
        p, axes = self.program, (self.card, *masks.axes)
        among(axes, [x for x in a.axes if x.size > 1 or x in axes])
        self.fix(a.reads)
        sent = p.sum(axes[1:], masks)
        p.sum(sent, values or self.terms.evaluate(a, axes), add=True)
        p.note("tell", p.send(sent), a=a, masks=masks, axes=axes)
        for coins in (vectors := [self.coins(axis) for axis in axes]):
            a = a * coins
        p.note("told", sent, vectors=vectors)
        self.terms.add(a.sum(axes).terms)
        vectors = [vectors[0].array.by_card(self.card), *(coins.array for coins in vectors[1:])]
        p.sum(weights, *vectors, add=True)
        self.engine.constant(sent, *vectors, scale=-1)
        return sent

    def tie_words(self):
        """States that the words which the verifier reads are the committed ones. Returns their commitment."""
        if self.words and self.words not in self.commitments:
            w = self.words["all"]
            self.commitments.append(self.words)
            if self.engine.settings.tape:  # Only the closing can tie them.
                self.closed.add(self.words)
                self.engine.model_words = SimpleNamespace(
                    every=partial(self.program.words, None, None, i=size(w.axes)),
                    fetch=lambda: self.fetch(w) or self.wait(w) or self.words.handle,
                )
                return self.words
            self.fetch(w)
            self.wait(w)
            self.rule(
                rule := w - self.given(w.axes, self.program.words(None, None, **sizes(w.axes)).by_card(self.card))
            )
            self.in_field.add(rule)
        return self.words

    # The files

    def finish(self, path=None, setup=None):
        """Ticks and opens whatever is left, and writes the proof's program and the one that commits the weights."""
        if self.once and not self.once.shut:
            raise ValueError("facts on weights weren't proved")
        self.tie_words()
        tables = [t for t in self.tables if t not in self.closed]
        assert all(t.hashed for t in tables), f"not all of {tables} can wait for the last tick"
        weights = [w for w in self.commitments if w not in self.closed]
        if self.plan:  # Narrow riders make the last tick's plain words fewer.
            self.engine.settings = replace(self.engine.settings, widest_rider=60)
        if tables or weights or self.copies:
            with self.tag("last"):
                if any(t.varying for t in tables):  # Their claims leave terms on the weights.
                    self.tick(*tables)
                    tables = []
                self.tick(*tables, open=weights)
        assert not self.waiting, "a rule came after all that it reads had closed"
        self.waiting = Ended()
        if any(a.reach != reach for a, reach in self.reaches):
            raise ValueError("a reach was set after its test")
        if wraps := bounds.wraps(self):
            if not self.may_wrap:
                raise ValueError("\n".join(["these rules may wrap around the prime:", *wraps]))
            self.program.header["uncertified"] = True
        if self.plan:
            assert not self.late.carried, "a carried number never returns"
            if any(most is not False and most < self.weight_size(w) for w, most in self.late.sized.items()):
                raise ValueError("weights grew after an exact rule")
            with self.tag("large"):
                self.terms.large.close()
            assert not any(self.terms.terms.values()), "a term came after all that it reads had closed"
            self.engine.finish()
            assert not any([*self.terms.terms.values(), *self.late.terms.values()]), "a term is left over"
            header = self.program.header
            name_frames(header, self.engine.settings.states)
            self.engine.settings.laid and end_frames(self.program, [self])
            for key in (
                () if self.engine.settings.laid else ("model", *header.keys() & {"safeguard"})
            ):  # Each has an ID of its own.
                layouts = sorted(
                    w.layout() for w in self.commitments if (w.name == "safeguard") == (key == "safeguard")
                )
                if key == "safeguard":
                    own = [
                        (c.keep, c.rows, c.code.n, c.code.tails, c.code.length, c.code.skip, c.code.points)
                        for c in self.engine.given.values()
                        if c.stack == key
                    ]
                    layouts += getattr(self, "guarded", False), sorted(own)
                else:
                    code = for_weights(self.engine.settings.weight_running, self.engine.settings)
                    layouts += self.program.cards, code.n // code.cosets, code.tails, code.skip, code.points
                layouts.append(SLACK)
                header[key] = (
                    f"{header.get(key, '')}, laid as {blake2b(repr(layouts).encode(), digest_size=32).hexdigest()}"
                )
        if self.plan and path:
            self.write(path)
        if setup:
            self.setup().write(setup)
        ask_late()

    def write(self, path):
        found = None
        if self.words and not self.program.once and self.engine.settings.follows:
            self.program.told.ahead(path)
        if self.program.log and "tape" in self.program.header:
            found = write_taped([self], path, partial(self.program.write, path), self.meanwhile)
        elif self.program.log and self.ahead:
            self.write_ahead(path)
        else:
            if self.program.log:
                replay(self).run().write(f"{path}.moves")
            Path(f"{path}.class").unlink(missing_ok=True)  # It may be a link to another model's.
            self.program.write(path)
            thin.adopt(path, other) if (other := self.engine.settings.follows) else thin.write(path)
            if other:
                (self.found,) = found = [findings(path, self)]
        self.path, self.audited = path, not self.program.toy and certify(path, self, found=found)
        "FAILS" in (self.audited or "") and thin.own_follows(path)

    def meanwhile(self, path, functions):
        """Other processes work on the program while its schedule is written."""

        def further():
            failed = self.further()
            os._exit(sys.stdout.flush() or 2 + failed)

        child = self.further and spare(1 / 3) >= 0 and (sys.stdout.flush() or forked(further, 0))
        found = (lambda: None) if self.program.toy else aside(path, functions)

        def result():
            if child:
                code = os.waitstatus_to_exitcode(os.waitpid(child, 0)[1]) - 2
                assert code in (0, 1), "a further file broke off"
                self.further = lambda: code
            return found()

        return result

    def write_ahead(self, path):
        """The program doesn't wait for its schedule, which another process writes. The plan is then the header's, or else the program's own digest."""
        (moves := replay(self).run()).number_strings()
        self.program.write(path)
        plan = self.program.header.get("plan") or thin.digest(Path(path).read_bytes())
        if child := os.fork():  # The child goes on, and soon gives its memory back.
            moves.write(f"{path}.moves", plan)
            os._exit(bool(os.waitpid(child, 0)[1]))

    def setup(self, makers=None):
        """'makers' has for each commitment a function that makes its parts."""
        header = self.program.header
        program = Program(header["name"] + "/setup", header["cards"], header["toy"], header["config"])
        if self.engine.settings.rooms:
            program.with_rooms()
        program.header |= {"model": header.get("model", ""), "running": running(self.engine.settings)}
        if "safeguard" in header:
            program.header |= {"safeguard": header["safeguard"], "guarded": getattr(self, "guarded", False)}
        program.header |= self.engine.index.header | {key: header[key] for key in ("index", "form", "guards") if key in header}
        makers = makers or self.makers()
        if self.program.once:  # Its index has a setup of its own (indexer.py).
            program.header.pop("index", None)
            makers = {c: make for c, make in makers.items() if c.stack != "index"}
        commit_stacks(program, makers)
        return program

    def makers(self):
        return {w.handle: w.fetched for w in self.commitments} | self.engine.index.makers

    def report(self):
        return f"{self.terms.report()}\n{self.engine.report()}\n{proof_size(self.path)}\n{self.audited or audit(self.path, self)}"
