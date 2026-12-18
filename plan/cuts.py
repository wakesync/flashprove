# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Chooses the indices S of each sum-check (PROTOCOL.md, section 3). Any choice is sound; these are cheap.

A term's secret factors come first, and if there is only one, its variables are its own axes.
Times are our prices, for one card.
"""

from functools import cache, lru_cache
from itertools import combinations, product
from math import inf

from plan.folds import digits, expanded, fold_time, is_vector, live, local_size, substitute, variables_of
from plan.tensors import Form, Implicit, Map, Term, Virtual, Weight, flat, size, union

SUMCHECK, ENTRY = 7e8, 60  # the price of a small sum-check with its bytes, and of each entry of a large one


def secrets_of(factors):
    return tuple([f for f in factors if f[0].reads])


def with_secrets(terms):
    return [(term, {leaf for leaf, _ in secrets_of(term.factors)}) for term in terms]


def canonical(term):
    """The term with its secret factors first, and each variable named after the axis where it first stands."""
    for (leaf, a), (other, b) in combinations([f for f in term.factors if isinstance(f[0], Map)], 2):
        if (
            leaf is other and a != b and a[: len(leaf.source)] == b[: len(leaf.source)]
        ):  # The same entry of a map, twice.
            once = Term(term.coef, [f for f in term.factors if f != (leaf, b)]).renamed(dict(zip(b, a)))
            if all(len(set(variables)) == len(variables) for _, variables in once.factors):
                if any(y != x and y in a for x, y in zip(a, b)):
                    raise ValueError(f"a map is read at {a} and at {b}, which would tie its own axes")
                return canonical(once)
    factors = sorted(term.factors, key=lambda f: -size(f[1]) if f[0].reads else 0)
    names, used = {}, {}
    cards = [(leaf.card, variables[0]) for leaf, variables in factors if leaf.reads and leaf.card]
    for axis, v in cards + [pair for leaf, variables in factors for pair in zip(leaf.axes, variables)]:
        if v not in names:
            used[axis.base] = used.get(axis.base, -1) + 1
            names[v] = axis.prime(used[axis.base])
    return Term(term.coef, factors).renamed(names)


def split(factors, cut):
    """The factors in groups that share only variables of the cut."""
    groups = []
    for i, (_, variables) in enumerate(factors):
        loose, members = set(live(variables)).difference(cut), [i]
        for group in [g for g in groups if g[0] & loose]:
            groups.remove(group)
            loose, members = loose | group[0], group[1] + members
        groups.append((loose, members))
    return [tuple(factors[i] for i in sorted(members)) for _, members in groups]


def weights_of(term, more=()):
    """The public factors as a product of weights: (the secret factors' variables that it has, its factors)."""
    secrets = secrets_of(term.factors)
    outer = frozenset(variables_of(secrets) + more)
    return [(outer.intersection(variables_of(group)), group) for group in split(term.factors[len(secrets) :], outer)]


def listed(claim):
    """The variables that public lists read off the tensor's own, such as a drawn place's position."""
    maps = [(vs[: len(leaf.source)], vs[len(leaf.source) :]) for leaf, vs in claim.factors[1:] if isinstance(leaf, Map)]
    known = own = claim.factors[0][1]
    for source, target in maps * len(maps):
        if source and set(source) <= set(known):
            known = union(known, target)
    return live(known[len(own) :])


def classes(variables, key):
    found = {}
    for v in variables:
        found.setdefault(key(v), []).append(v)
    return list(found.values())


def unions(parts):
    return [union(*chosen) for n in range(len(parts) + 1) for chosen in combinations(parts, n)]


def stride(v, axes):
    return size(axes[axes.index(v) + 1 :])


@cache
def blocks(leaf):
    """A label for each axis. A claim goes on cheaply if none of its weights has axes with different labels."""
    if isinstance(leaf, Form):
        return {a: (a in leaf.table.along, a in leaf.table.lanes) for a in leaf.axes}
    if isinstance(leaf, Weight):
        return {a: a in leaf.line for a in leaf.axes}
    if isinstance(leaf, Implicit):
        return {a: group for group in leaf.groups for a in group}
    labels = {a: (a.is_card,) for a in leaf.axes}
    for term in leaf.expand(leaf.axes):
        secrets = secrets_of(term.factors)
        for inner, variables in secrets:
            direct = len(secrets) == 1 and 4 * local_size(inner.axes) >= local_size(leaf.axes)
            theirs = {v: direct and blocks(inner)[a] for a, v in zip(inner.axes, variables)}
            labels = {a: (*label, theirs.get(a)) for a, label in labels.items()}
        if sum(set(variables) == set(leaf.axes) for _, variables in secrets) > 1:
            labels = {a: (*label, stride(a, leaf.axes) < 32) for a, label in labels.items()}
    return labels


def straddles(variables, leaf):
    return len({blocks(leaf)[v] for v in variables}) > 1


@lru_cache(4096)
def awkward(claim):
    return [variables for variables, _ in weights_of(claim) if straddles(variables, claim.factors[0][0])]


def last_fold(leaf):
    """Whether a claim that goes on from here can take no further sum-check."""
    return not isinstance(leaf, Virtual) or any(
        isinstance(x, Form) and x.varying
        for part in leaf.definition.terms
        for term in expanded(part, leaf.axes)
        for x, _ in term.factors
    )


def drawn_cut(claim, hidden):
    """It leaves a claim with no hidden weight."""
    tied = set().union(*(has for has, factors in weights_of(claim) if hidden(factors)))
    return tuple(v for v in claim.factors[0][1] if v in tied or v == claim.factors[0][0].card)


def paired(groups, cut):
    """Of three large folds all but one become a single fold, which a later move parts."""
    full = [g for g in groups if g[0][0].reads and set(live(cut)) <= set(variables_of(g))]
    if len(full) < 3 or local_size(cut) < 2**21:
        return groups
    return [full[0], sum(full[1:], ()), *(g for g in groups if g not in full)]


def thinned(groups, cut):
    """Two small groups that share the variable of a large round of degree 4 become one fold."""

    def span(pair):
        return local_size(v for v in cut if v in variables_of(groups[pair[0]] + groups[pair[1]]))

    early = [v for i, v in enumerate(cut) if not v.is_card and local_size(cut[: i + 1]) >= 2**16]
    crowds = [
        [
            [i for i, g in enumerate(groups) if v in variables_of(g) and bool(g[0][0].reads) == secret]
            for secret in (True, False)
        ]
        for v in early
    ]
    for secrets, publics in sorted(crowds, key=lambda crowd: -len(crowd[0])):
        pairs = combinations(secrets, 2) if len(secrets) > 3 else product(secrets, publics) if len(secrets) == 3 else ()
        if (pair := min(pairs, key=span, default=None)) and 4 * span(pair) <= local_size(cut):
            return thinned(
                [g for i, g in enumerate(groups) if i not in pair] + [groups[pair[0]] + groups[pair[1]]], cut
            )
    return groups


def move_time(term, cut, reuse=lambda factors, cut: factors):
    """The time of the folds and the rounds."""
    groups = split(term.factors, cut)
    folds = [g for g in groups if g[0][0].reads]
    bare = [g for g in folds if len(g) == 1 and digits(g[0][0]) and set(live(g[0][1])) == set(cut)]
    # An entrywise product of integers has the low price, unless one weight varies both within its lanes and from row to row.
    steps = [
        [stride(v, bare[0][0][1]) for v in variables_of(g) if v in cut] or [1] for g in groups if bare and g not in bare
    ]
    fast = len(bare) == 2 and not any(min(s) < 32 and max(s) >= 2**14 for s in steps)
    rounds = local_size(cut) * (ENTRY if not fast else 5 if bare[0][0][0].lazy else 10)
    return rounds + sum(fold_time(reuse(g, cut), cut) for g in dict.fromkeys(groups) if not all(map(is_vector, g)))


@cache
def kind(leaf):
    """All that the times of a leaf's folds depend on."""
    if isinstance(leaf, Virtual) and not leaf.array:
        more = tuple(outline(term.factors, leaf.axes) for term in leaf.definition.terms)
    elif isinstance(leaf, Form):
        more = len(leaf.coefs), leaf.where and leaf.where[0]
    else:
        more = isinstance(leaf, Map) and leaf.target
    return (
        tuple(a.size for a in leaf.axes),
        bool(leaf.reads),
        bool(leaf.card),
        leaf.sparse,
        leaf.lazy,
        digits(leaf),
        more,
    )


def outline(factors, free=()):
    variables = union(free, *(vs for _, vs in factors))
    return tuple((kind(leaf), tuple(map(variables.index, vs))) for leaf, vs in factors)


def product_cut(factors, together=False, found={}):
    """The cheapest way to part a term's secret factors: (the time until all are apart, the first cut).
    With 'together', that cut leaves two lazy forms in a fold of their own."""
    secrets, large = secrets_of(factors), tuple(f for f in factors if not is_vector(f))
    if asked := flat(secrets[0][0].cuts.get(len(secrets), ())):
        cut = live(v for a, v in zip(secrets[0][0].axes, secrets[0][1]) if a in asked)
        return move_time(Term(1, large), cut), cut
    key = outline(large), variables_of(large), together
    if key not in found:
        cards = union(vs[:1] for _, vs in secrets if vs and vs[0].is_card) or [()]  # One joins the cut for free.
        shared = [v for v in variables_of(large) if (v,) not in cards and sum(v in vs for _, vs in large) > 1]
        options = []
        for card, chosen in product(cards, unions(classes(shared, lambda v: tuple(v in vs for _, vs in large)))):
            folds = [g for g in split(large, card + chosen) if g[0][0].reads]
            if together and [True, True] not in ([leaf.lazy for leaf, _ in secrets_of(g)] for g in folds):
                continue
            if len(folds) > 1 and all(sum(v in variables_of(g) for g in folds) > 1 for v in chosen):
                later = sum(SUMCHECK / 2 + product_cut(g)[0] for g in folds if len(secrets_of(g)) > 1)
                options.append((move_time(Term(1, large), card + chosen) + later, card + chosen))
        found[key] = min(options, default=(inf, None))
    return found[key]


def with_lanes(term, cut):
    """A product along the places of a table whose call folds cheaply ends at a whole point of that table."""
    leaf, variables = term.factors[0]
    t = leaf.folded_by and leaf.folded_by[0]
    return cut + t.lanes if t and variables == t.axes and set(cut) == set(live((t.card, *t.along))) else cut


@cache
def below(leaf):
    """The other secret tensors that a claim on this one can reach."""
    inner = (
        [x for term in leaf.definition.terms for x, _ in secrets_of(term.factors)] if isinstance(leaf, Virtual) else []
    )
    return frozenset(inner).union(*map(below, inner))


@cache
def is_last(leaf):
    """Whether a claim on this tensor goes to the engine with no product on the way."""
    terms = [secrets_of(term.factors) for term in leaf.definition.terms] if isinstance(leaf, Virtual) else []
    return all(len(secrets) < 2 and all(isinstance(x, Form) for x, _ in secrets) for secrets in terms)


def rides_along(leaf):
    """Whether even two more moves of its claims will find sum-checks to share."""
    return is_last(leaf) and all(getattr(getattr(t, "source", t), "long_ticks", False) for t in leaf.reads)


def round_time(leaf):
    """The time of a sum-check on claims. If nothing waits for it, it can mostly share another's rounds."""
    return SUMCHECK / (6 if rides_along(leaf) else 3 if is_last(leaf) else 1)


def read_time(leaf):
    return fold_time([(leaf, leaf.axes)], leaf.axes[:1])


def mend_time(claim):
    leaf = claim.factors[0][0]
    return sum(round_time(leaf) + read_time(leaf) + ENTRY * local_size(variables) for variables in awkward(claim))


def memory_time(leaf, at_hand):
    """What it costs, through a smaller batch, to read a stored tensor that would have been freed before the last pass."""
    return 2 * digits(leaf) * local_size(leaf.axes) * (isinstance(leaf, Virtual) and leaf.array.buffer not in at_hand)


def point_time(table):
    """What a tick pays for each different weighing of a table's places and lanes."""
    return 0.042 * local_size(table.axes) * table.width


@cache
def home(leaf):
    """The table, if any, of which a form is added entry by entry in a stored tensor's definition."""
    for term in expanded(Term(1, ((Virtual("", leaf.definition, leaf.axes), leaf.axes),)), leaf.axes):
        (form, variables), *others = secrets_of(term.factors) or [(None, ())]
        if isinstance(form, Form) and not others and variables == form.axes and set(variables) <= set(leaf.axes):
            # Features count too, unless they would have to wait for copies' claims on a hashed table.
            if set(variables) == set(leaf.axes) or is_last(leaf) and not form.table.hashed:
                return form.table


def claims_cut(claims, reuse):
    """The next step toward one claim on each of some tensors, all at one point and none awkward: (time, cut).
    Weights within the cut become the same eq. The cut None says that claims are ready to be added."""
    leaves = union(claim.factors[0][0] for claim in claims)
    leaf, reads = min(leaves, key=lambda x: len(x.axes)), SUMCHECK / (6 if all(map(rides_along, leaves)) else 1) + sum(
        map(read_time, leaves)
    )
    more = listed(claims[0]) if len(set(map(listed, claims))) == 1 else ()
    weights = [weights_of(claim, more) for claim in claims]
    # Here only one tensor's claims must agree.
    chunk = (
        {*home(leaf).chunk, *home(leaf).slots, *(a for x in leaves for a in x.axes if a not in leaf.axes)}
        if leaves[1:]
        else set()
    )
    unlike = [
        w[0]
        for a, own in zip(claims, weights)
        for w in own
        if w[0]
        and not all(
            w in other or w[0] <= chunk and (a.factors[0] != b.factors[0] or is_last(a.factors[0][0]))
            for b, other in zip(claims, weights)
        )
    ]
    card = leaf.axes[:1] if leaf.card else ()
    unlike += [
        w
        for w, factors in weights[0]
        if w.intersection(more) and w.difference(more) and not any(isinstance(x, Map) for x, _ in factors)
    ]
    unlike = union(unlike or awkward(claims[0]))

    def role(v):
        return v in more or (blocks(leaf)[v], stride(v, leaf.axes) >= 1024), *(v in w for w in unlike if len(w) > 1)

    def afterwards(cut):
        left = frozenset().union(*(w for w in unlike if not w.issubset(cut)))
        left = left.union(*(w for w, _ in weights[0] if w & left.intersection(more))).difference(more)
        again = bool(left and leaves[1:] or straddles(left, leaf))
        return 30 * (len(claims) - len(leaves)) * local_size(left) + again * (reads + ENTRY * local_size(left))

    best = afterwards(()) if len(claims) > len(leaves) and not (unlike and leaves[1:]) else inf, None
    movable = [v for v in leaf.axes + more if v not in card and any(v in w for w in unlike)]
    cuts = [card + chosen for chosen in unions(classes(movable, role))]
    for least, cut in sorted(
        (round_time(leaf) + afterwards(cut), cut) for cut in cuts if any(w.issubset(cut) for w in unlike)
    ):
        if least + ENTRY * len(claims) * local_size(cut) < best[0]:
            time = least + sum(move_time(claim, cut, reuse) for claim in claims)
            best = (time, cut) if time < best[0] else best
    return best


def onward_time(claim, at_hand):
    """What a claim on a stored tensor will cost next if the tensor gives way to its definition now,
    apart from a point on its home table."""
    if claim.factors[0][0].onward:
        return 1e12 * (1 + len(awkward(claim)))
    total = 0
    for term in (canonical(t) for part in substitute(claim, 0) for t in expanded(part)):
        secrets = secrets_of(term.factors)
        if any(isinstance(leaf, Virtual) and leaf.jointly for leaf, _ in secrets):
            total += 1e12 * (1 + len(awkward(claim)))
        elif len(secrets) > 1:
            total += product_cut(term.factors)[0]
            mends = any(local_size(variables) > 2**16 for variables in awkward(claim))
            for leaf in (
                leaf for leaf, _ in secrets if isinstance(leaf, Virtual) and home(leaf)
            ):  # Each is left a claim.
                total += min(point_time(home(leaf)), read_time(leaf)) + mends * read_time(leaf)
        elif secrets:
            leaf, mending = secrets[0][0], mend_time(term)
            if isinstance(leaf, Form):
                total += mending + point_time(leaf.table) * (leaf.table is not home(claim.factors[0][0]))
            else:
                merging = mending + round_time(leaf) + read_time(leaf) + memory_time(leaf, at_hand)
                total += min(merging, onward_time(term, at_hand) if isinstance(leaf, Virtual) else inf)
    return total


def savings(claims, at_hand):
    """For claims on stored tensors with one home: the time saved further on by merging them all, and
    those that are worth mending by themselves."""
    total, mend = 0, []
    for own in classes(claims, lambda claim: claim.factors[0]):
        leaf = own[0].factors[0][0]
        plain = onward_time(Term(1, own[0].factors[:1]), at_hand) + memory_time(leaf, at_hand)
        total -= plain
        for claim in own:
            direct, mended = onward_time(claim, at_hand), plain + (mend_time(claim) or inf)
            mend += [claim] * (mended < direct)
            total += min(direct, mended)
    if (table := home(leaf)) and not table.one_point:
        total += (len({point_of(claim, table) for claim in claims}) - 1) * point_time(table)
    return total, mend


def point_of(claim, table):
    return frozenset(
        (has, frozenset(factors)) for has, factors in weights_of(claim) if has & {*table.along, *table.lanes}
    )
