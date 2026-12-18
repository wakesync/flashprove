# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The length keys of a running service (run/service.py): what waits is dealt key by key, and these are proved one after another."""

import json
import os
import sys
from collections import Counter
from contextlib import nullcontext
from itertools import count, takewhile

from run import cache, fill, rooms
from run.ask import lines
from run.keeps import Kept
from run.shift import Site

SPARE, EMPTY = (
    0.03,
    0.1,
)  # A room is full with so many replies beyond it for each slot, and no more than this share left to fillers.


class Hall:
    def __init__(self, site, batches, lengths=()):
        self.rooms, self.judged = rooms.of_site(site), any(site.glob("private/kit/judge-*"))
        if self.rooms[0].shape.judge:
            sys.exit("A judge serves through the site that names it.")
        self.counts = rooms.counts(self.rooms, batches)
        self.closed = {room for room in self.rooms if not (room.first / "filler").exists()}
        self.counts |= dict.fromkeys(self.closed, 0)
        if not any(self.counts.values()):
            sys.exit(
                f"No length key is both open and served. Open: {[room.name for room in self.rooms if room not in self.closed]}; --batches {batches}"
            )
        self.alike = rooms.edge(site / "private/kit", "ties.txt", 0)
        self.alike *= rooms.by_length(site / "private/kit")
        self.alike *= all(x.shape.spans == 1 and not (x.shape.ahead or x.shape.far) for x in self.rooms)
        for room in filter(self.counts.get, self.rooms):
            [room.filler] = lines(room.first / "filler")
            tied = room.most <= self.alike
            lower = [x.most for x in self.rooms if x.most < room.most and (self.counts[x] or not tied)]
            below = max(lower, default=0) - rooms.LIMIT * (not tied)
            own = [n for n in lengths if below < n <= room.most or not room.name]  # Those that may be booked here.
            room.places = fill.layout(room.shape, room.filler, own, max(below, 0))
        self.served = served = [*filter(self.counts.get, self.rooms)]
        if unfit := [
            x.name
            for x in served
            if x.name
            and len(x.fits) < 2
            and not (x.long or json.loads((site / "private/site.json").read_text())["plain"])
        ]:
            sys.exit(f"The length keys {unfit} lack their fits: call run/long/fit.py, plain and with --slow.")
        self.alone = (
            None if served[1:] or served[0].name and not served[0].stays else served[0]
        )  # Its prover stays, asleep between turns.
        self.tight = {room.name for room in served if not room.beside}  # vLLM ends ahead of these.

    def book(self, prompt, limit):
        """A room that proves nothing takes nothing."""
        return room if (room := rooms.book(self.rooms, prompt, limit)) and self.counts[room] else None

    def why(self, prompt, limit):
        """Why no room takes the prompt, in words for the client."""
        if room := rooms.book(self.rooms, prompt, limit):
            return f"length key {room.name} " + (
                "isn't open on this site" if room in self.closed else "takes nothing in this run"
            )
        return f"no length key holds a prompt of {len(prompt):,} tokens"

    def span(self, prompt, booked, stays=False):
        """The rooms in which the request may be proved."""
        lower = booked.most <= self.alike and not stays
        return tuple(x.name for x in self.served if x == booked or lower and len(prompt) < x.most < booked.most)

    def seat(self, r):
        """The least of these that holds prompt and reply. Nothing but their length is read."""
        return next(
            (
                x.name
                for x in self.served
                if x.name in r["span"] and len(r["prompt"]) + len(r["reply"]) <= x.most and x.shape.pieces(r) == [r]
            ),
            None,
        )

    def dealt(self, room, waiting, number):
        own = [{key: x for key, x in r.items() if key != "room"} for r in waiting if r["room"] == room.name]
        batches, left = fill.deal(own, room.places, number, room.shape, room.filler)
        return batches, [r | {"room": room.name} for r in left]

    def full(self, waiting):
        """The rooms that can take no more. Replies that wait for the large places don't keep others from the small ones."""

        def is_full(room, n):
            batches, left = self.dealt(room, waiting, n)
            size = {number: spans for spans, number in room.places}
            empty = sum(size[r["number"]] for batch in batches for r in batch if r["seed"] == room.filler["seed"])
            return len(left) >= SPARE * n * room.shape.slots and empty <= EMPTY * n * sum(size.values())

        return {
            room.name
            for room, n in self.counts.items()
            if n and len(waiting) >= n * min(room.shape.slots, len(room.places)) and is_full(room, n)
        }

    def places(self):
        return {room.name: n and n * len(room.places) for room, n in self.counts.items()}

    def ahead(self, waiting):
        """Accounts and rooms where one account's replies alone outnumber the places."""
        places = self.places()
        return {
            lane
            for lane, n in Counter((r["account"], r["room"]) for r in waiting).items()
            if n >= 1.1 * places[lane[1]]
        }

    def deal(self, waiting, fixed, more=0, ahead=()):
        """Each room's batches, and the requests that are left. With 'fixed' the counts don't follow the load. AHEAD names the rooms of proofs that wait to leave."""
        if room := self.alone:
            most = max(self.counts[room] + more * (not self.judged), 0)
            return next(x for n in count(most * fixed) if not (x := self.dealt(room, waiting, n))[1] or n == most)
        turn, left = [], []
        for room, most in filter(lambda x: x[1], self.counts.items()):
            most = max(most - ahead.count(room.name), 0)
            batches, over = next(
                x for n in count(most * fixed) if not (x := self.dealt(room, waiting, n))[1] or n == most
            )
            turn, left = turn + [(room, batches)] * bool(batches), left + over
        return turn, left

    def shift(self, site, work, words, *more, **named):
        from run.judge import Judged

        if (room := self.alone) and room.name:
            return Alone(
                site, work, [*(words or room.words), "--late", "--sleeps"], self.rooms, *more, room=room, **named
            )
        if room:
            return (
                Judged(site, work, words or room.words, *more, **named)
                if self.judged
                else Site(site, work, [*(words or room.words), "--late", "--sleeps"], *more, **named)
            )
        return Seats(
            site,
            work,
            words,
            self.rooms,
            *more,
            room=next((room for room in self.served if room.beside), self.served[0]),
            homes=[room for room in self.served if room.stays],
            **named,
        )


class Alone(Kept, Site):
    """The one room that a call serves."""

    def __init__(self, site, work, words, all_rooms, *more, **named):
        self.paths = [x.path for room in all_rooms for x in (room, room.total) if x]
        super().__init__(site, work, words, *more, **named)

    def release(self, folder, *more):
        (folder / "room").write_text(self.room.name)
        self.room.program == "total" and (folder / "total").touch()
        super().release(folder, *more)


class Seats(Alone):
    """One prover at a time. That of the room at home sleeps between turns: of those that may stay, the one with batches in most turns. It ends ahead of the others, which start for their batches and end behind them."""

    stays, stopped = False, ()  # The service's. What the other rooms hold waits for the next call.

    def __init__(self, site, work, words, all_rooms, *more, homes=(), **named):
        self.given, self.met, self.usual, self.due = words, Counter(homes), named["room"], True
        super().__init__(site, work, [], all_rooms, *more, **named)

    def start(self, keep=None, *more):
        return super().start(keep, *more) if keep else self.ready()

    def ready(self):
        """vLLM pins memory at its first sleep. A prover reads its files ahead of that."""
        if not self.due or self.stopped or self.at or self.owes() or self.untested or not self.copy(renew=False):
            return
        self.due, room = False, self.home or self.usual
        if self.warm(room) if self.met else "PROVE_BESIDE" in os.environ and not self.pins():
            self.sit(room, late=True)
            super().start()

    @property
    def home(self):
        return max(self.met, key=self.met.get, default=None)

    def pins(self):
        """Whether vLLM holds its pins. The service knows."""

    def prove(self, turn):
        self.due = True
        self.met.update(room for room, _ in turn if room in self.met)
        if self.owes() or self.at and turn:
            turn = [(self.room, dict(turn).get(self.room, [])), *(x for x in turn if x[0] is not self.room)]
        for room, batches in takewhile(lambda _: not self.stopped, turn):
            self.behind()
            self.stays = room is turn[-1][0] is self.home
            if self.site.get("total"):
                self.take(room.total, batches)
                continue
            earlier = len(self.lost)  # What earlier rooms lost isn't this room's to prove.
            self.take(
                room, batches
            )  # A batch with a row that the first program refuses goes whole to the one that refuses none, so only its count shows.
            rare = [batch for batch, _ in self.refused or ()]
            if room.total:
                rare, self.lost = rare + [batch for batch, _ in self.lost[earlier:]], self.lost[:earlier]
                rare and self.take(room.total, rare)
        self.at or self.behind()

    def behind(self):
        """The service may hand out what a room has released."""

    def take(self, room, batches):
        self.at or self.warm(room) or self.clear()
        with nullcontext() if room.beside else self.whole():
            self.sit(room, self.stays)
            if self.at:
                self.at.sleeps &= self.stays
            super().prove(batches)
            self.stays or self.leave()

    def warm(self, room):
        """Behind vLLM's pins a prover may pin only files that are in the cache."""
        if self.pins() and any(cache.warm(self.private / "weights") < 0.97 * x["weights"] for x in room.fits[:1]):
            return print("The weights have left the file cache, so vLLM ends ahead of the next load.", flush=True)
        return True

    def walk(self, keep=None):
        keep or self.sit(self.room)
        super().walk(keep)

    def sit(self, room, late=False):
        self.refused = [] if room.total else None
        self.enter(room)
        self.read(room.path)
        self.words = [*(self.given or room.words), *["--late", "--sleeps"] * late] * (not self.plain)
