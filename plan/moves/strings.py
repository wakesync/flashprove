# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Numbers the strings of a program with a tape. Branches share strings where they cut them alike, and coins over the prime come first. See
spec/MACHINE.md, section 17."""

from functools import reduce
from itertools import accumulate, zip_longest

from plan.moves.syntax import ONE, Label, Var, coin, vec, volume
from plan.program import PRIME
from plan.thin import HEAD, OF_CHAIN


def fits(old, new):
    """The cuts that serve both, if there are any. The last run of either may grow."""
    n = min(len(old), len(new)) - 1
    if old[:n] == new[:n] and (len(old) == len(new) or max(old, new, key=len)[n] >= min(old, new, key=len)[n]):
        return list(map(max, zip_longest(old, new, fillvalue=0)))


class Strings:
    def __init__(self, branches):
        self.branches, self.rounds = branches, branches[0].rounds
        self.lines = {
            buffer.name: (b, line) for b in branches for buffer, (line, _) in b.lines.items() if buffer is not line
        }

    def labels(self, round, x):
        """Those of a line, and where it begins in the first."""
        b, line = self.lines.get(x["op"] not in OF_CHAIN and x["~w"][0], (None, None))
        name, offset = (
            b.within_label.get(line, (line.fields["first"], 0))
            if b
            else (x["first"] if x["op"] in OF_CHAIN else None, 0)
        )
        return [k for k in round.labels if k.key and k.key[0] == name], offset

    def __call__(self, tosses, before):
        pools, self.pooled = [], []
        for toss, (round, wishes) in enumerate(
            zip((x for x in self.rounds if x.work is not None), tosses, strict=True)
        ):
            own, points = [k for k in round.labels if not k.key], {
                k: leaf for leaf, k, how in round.made if how == ("points",)
            }  # which stand for their coins
            slots = [([round.counts[k] for k in own], [own], [])]
            slots[0][0].extend(n for n in [max(x[0] for x in wishes) - sum(slots[0][0])] if n > 0)
            for same in zip(*(x[1] for x in wishes), strict=True):
                users = [ks for x in same if (ks := self.labels(round, x)[0])]
                slots.append((cuts := reduce(fits, ([round.counts[k] for k in ks] for ks in users)), users, same))
                assert cuts, f"the branches cut common coins apart at {same[0]['tag']}"
            shared = len(slots)
            for _, _, others, _ in wishes:
                free = slots[shared:]
                for x, ks in sorted(
                    ((x, self.labels(round, x)[0]) for x in others),
                    key=lambda item: -sum(round.counts[k] for k in item[1]),
                ):
                    cuts = [round.counts[k] for k in ks]
                    slot = next((s for s in slots[shared:] if ks in s[1]), None) or next(
                        (s for s in free if fits(s[0], cuts) and points.keys().isdisjoint(ks + s[1][0])), None
                    )
                    if not slot:
                        slots.append(slot := (cuts, [], []))
                    free = [s for s in free if s is not slot]
                    slot[0][:] = fits(slot[0], cuts)
                    slot[1].append(ks)
                    slot[2].append(x)
            if not any(cuts for cuts, *_ in slots):
                slots[0][0].append(1)
            self.pooled.append((pooled := [n for cuts, *_ in slots for n in cuts], points))
            pools += [[toss, sum(pooled)]] * (sum(pooled) > 1 and toss < before)
            placed = {k for _, users, _ in slots for ks in users for k in ks}
            slots += [([round.counts[k]], [[k]], []) for k in round.labels if k not in placed]
            counts = []
            for cuts, users, lines in slots:
                for ks in users:
                    for n, k in enumerate(ks):
                        k.final = len(counts) + n
                for x in lines:
                    x["first"] = sum(counts)
                counts += cuts
            names = {
                x["first"]: sum(counts[: ks[0].final]) + offset
                for *_, rest in wishes
                for x in rest
                for ks, offset in [self.labels(round, x)]
                if ks
            }
            for x in (x for *_, rest in wishes for x in rest):
                x["first"] = names[x["first"]]
            round.counts[:] = counts
        return pools

    def inputs(self, feeds, bases, total):
        """The pieces of x, each with its place. 'feeds' has (place, buffer), and 'bases' the place of each toss's first coin."""

        def whole(leaf):
            return leaf(*(Var(f"index {n}", size) for n, size in enumerate(leaf.shape)))

        fed = {name: leaf for b in self.branches[::-1] for name, leaf in b.fed.items()}
        known = {}
        for at, name in (feed for feed in feeds if feed[1] in fed):  # A branch that only stands in has none.
            assert known.setdefault(at, whole(fed[name])) == whole(fed[name]), f"the branches feed {name} apart"
        assert not (unknown := [name for at, name in feeds if at not in known]), f"nothing feeds {unknown}"
        for r, (base, (pooled, points)) in enumerate(zip(bases, self.pooled)):
            ks = [(r, Label([], final=k)) for k in range(len(pooled))]
            known |= {base - 1: coin(ks[0], PRIME - 2)} | {
                base + at: vec(k, Var("i", n)) for k, at, n in zip(ks, accumulate(pooled, initial=0), pooled)
            }
            known |= {base + sum(pooled[: k.final]): whole(leaf) for k, leaf in points.items() if k.final < len(pooled)}
        sent = (
            whole(x[2])
            for round in self.rounds
            for x in round.entries
            if x[1] == "fix" and x[3][0] == "send" and not x[2].narrow
        )
        pieces, at = (
            list(enumerate(n * ONE for n in (*range(256), *(sign * 256**i for sign in (1, -1) for i in range(16))))),
            HEAD,
        )
        while at < total:
            pieces.append((at, term := known.pop(at, None) or next(sent)))
            at += volume(term.free)
        assert at == total and not known, "the inputs differ"
        return pieces[1:]
