# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Chooses when rules join and terms move within a tick. Any order is sound; this one needs few sum-checks. See spec/PROTOCOL.md, section 11.

Everything goes as early as it can, but waits for like terms that are still to come.
"""

from plan.cuts import (
    awkward,
    below,
    canonical,
    classes,
    home,
    is_last,
    listed,
    mend_time,
    move_time,
    onward_time,
    point_of,
    point_time,
    product_cut,
    rides_along,
    secrets_of,
    split,
)
from plan.folds import LAUNCH, live, local_size
from plan.tensors import Form, Virtual, Weight, flat, size, union


def leaves(terms):
    return union(leaf for term in terms for leaf, _ in secrets_of(term.factors))


def is_claim(term):
    return len(secrets_of(term.factors)) == 1


def on_table(term):
    return is_claim(term) and isinstance(leaves([term])[0], Form)


def table_of(leaf):
    return leaf.table if isinstance(leaf, Form) else isinstance(leaf, Virtual) and home(leaf)


def homes(leaves):
    return {home(leaf) for leaf in leaves if isinstance(leaf, Virtual)} - {None}


def needs_mending(claim):
    """Weights that tie only cards and places are mended on the way to a table's one point."""
    t = table_of(claim.factors[0][0])
    return any(not (t.one_point and w <= {t.card, *t.along}) for w in awkward(claim))


def ready(rules, terms, moving, together=True):
    """The rules that join now, or else the groups of like terms that take their next step. A rule comes with those of
    its terms that this tick needs. Nothing is ready if all that is left waits for the terms that are moving."""

    def largest(terms):
        return max(leaves(terms), key=lambda leaf: (isinstance(leaf, Virtual), size(leaf.axes)))

    def is_plain(rule, own):
        """Such a rule joins last, at a point that its table has by then."""

        def at_a_point(form, variables):
            return all(v in rule.axes or v.size == 1 or a in form.table.chunk for a, v in zip(form.axes, variables))

        return all(on_table(t) and at_a_point(*secrets_of(t.factors)[0]) and not awkward(canonical(t)) for t in own)

    early = [(rule, own) for rule, own in rules if not is_plain(rule, own)]
    groups = classes(terms, lambda term: secrets_of(term.factors))
    products = [group for group in groups if not is_claim(group[0])]
    sources = [*moving, *(group[0] for group in products), *(term for _, own in early for term in own)]
    coming = frozenset().union(*map(below, leaves(sources + terms)))  # New terms may still have these tensors,
    held = coming.union(leaves(sources))  # and new claims these.
    feeds = {leaf: homes(below(leaf)) - {table_of(leaf)} for leaf in leaves(sources + terms)}
    pending = leaves([*moving, *terms])
    unsettled = homes(frozenset(pending).union(*map(below, pending)))

    def gains_a_point(own):
        tables = {form.table for form in leaves(filter(on_table, own)) if point_time(form.table) > 20 * LAUNCH}
        return tables & unsettled - {table_of(largest(own))}

    def is_free(own):
        if after := {leaf.after for leaf in leaves(own)} - {None}:
            return after.isdisjoint(coming.union(pending, leaves(term for term in sources if term not in own)))
        if beside := {leaf.beside for leaf in leaves(own)} - {None}:
            return not any(
                beside <= set(other) and any(isinstance(x, Weight) for x in other)
                for other in (leaves([term]) for term in sources)
            )
        return largest(own).follows or largest(own) not in coming.difference(*map(below, leaves(own)))

    def is_due(group):
        """Products over a table's lanes go together, and with their likes on copies, so that they leave it like points."""
        cut, own = product_cut(group[0].factors)[1], leaves(group)
        if local_size(cut) == 1 or own[0].eager:
            return True
        tables, top = {t for t in homes(own) if t.lanes[-1] in cut}, largest(group)
        alike = {*own, *(named.get(tuple(leaf.name for leaf in own), ()) if tables else ())}
        return not any(top in below(leaf) or together and tables & feeds[leaf] for leaf in feeds if leaf not in alike)

    named = {}  # the products' tensors, by the names of those that go together
    for own in map(leaves, products):
        named.setdefault(tuple(x.name.removesuffix("/copy") for x in own), []).extend(own)

    free = [(rule, own) for rule, own in early if is_free(own)]
    if due := [(rule, own) for rule, own in free if not gains_a_point(own)]:
        return due, []

    found = list(filter(is_due, products))
    found += [group for group in groups if on_table(group[0]) and any(map(needs_mending, group))]
    others = [term for term in terms if is_claim(term) and not on_table(term)]
    for group in classes(others, lambda claim: table_of(claim.factors[0][0]) or claim.factors[0][0]):
        # The topmost stored tensors of a table move together, so that they can leave it one point.
        table = table_of(group[0].factors[0][0])
        family = {
            *leaves(group),
            *(leaf for leaf in held if table and isinstance(leaf, Virtual) and home(leaf) is table),
        }
        family = {
            leaf for leaf in family if not leaf.folded_by
        } or family  # Those with folded_by wait to follow the last product.
        tops = family.difference(*map(below, family))
        if not tops & held:
            found.append([claim for claim in group if claim.factors[0][0] in tops])
    if (
        free and not found and all(is_last(leaf) or leaf.folded_by for leaf in pending)
    ):  # A point isn't worth another sum-check.
        return free, []
    if found or moving:
        return [], found
    if early or products or others:  # They wait for one another.
        return (early[:1], []) if early else ([], (products or [g for g in groups if not on_table(g[0])])[:1])
    return (rules, []) if rules else ([], groups)


def followers(moves, terms, at_hand, reuse):
    """Waiting claims that gain by sharing the rounds of these moves, each with its cut."""
    claims, found = [term for term in terms if is_claim(term) and not term.factors[0][0].follows], {}
    led, near = [
        term for term in terms if term.factors[0][0].follows
    ], {}  # the claims' numbers, by tensor and by table
    for i, claim in enumerate(claims):
        for key in claim.factors[0][0], table_of(claim.factors[0][0]):
            near.setdefault(key, []).append(i)
    for host, cut in moves:
        for term in led:
            if own := term.factors[0][0].follows.get(host.factors[0][0].name):
                found[term] = flat(own) if is_claim(term) else product_cut(term.factors)[1]
        hosts = leaves([host])
        for i in sorted({i for x in hosts for key in (x, table_of(x) or x) for i in near.get(key, ())}):
            leaf = (claim := claims[i]).factors[0][0]
            if leaf in hosts and not is_last(leaf) and (own := beside(claim, host, cut, at_hand, reuse)):
                found.setdefault(claim, own)
            elif own := along(claim, host, cut, reuse):
                found.setdefault(claim, own)

    # An entrywise product leaves a point on its factors' table, and the table's other claims may come along.
    factors = [
        leaf for host, cut in moves for leaf, vs in secrets_of(host.factors) if {*live(vs)} <= {*cut} and is_last(leaf)
    ]
    for table in union(filter(None, map(table_of, factors))):
        if table.one_point and any(
            table_of(leaf) is table and not is_last(leaf) for leaf in leaves(host for host, _ in moves)
        ):
            continue
        cut = live((table.card, *table.along, *table.lanes))
        others = [
            c
            for c in claims
            if (leaf := c.factors[0][0]) not in factors
            and table_of(leaf) is table
            and (is_last(leaf) or leaf.folded_by)
        ]
        for alike in classes(others, lambda claim: point_of(claim, table)):
            fits = all(variables.issubset(cut) for variables, _ in point_of(alike[0], table))
            fits &= not any(
                getattr(x := c.factors[0][0], "varying", False) and not x.folded_by for c in alike
            )  # These can't be folded.
            if fits and (table.one_point or sum(move_time(claim, cut) for claim in alike) < point_time(table)):
                found |= dict.fromkeys(alike, cut)
    return found


def along(claim, host, cut, reuse):
    """The host's cut, for a claim that ends on the same table, where that is cheaper than a point of its own."""
    leaf = claim.factors[0][0]
    table = isinstance(leaf, Virtual) and home(leaf)
    for other, variables in secrets_of(host.factors) if table and not table.one_point else ():
        if (
            table_of(other) is table
            and other.axes == leaf.axes
            and other not in below(leaf)
            and leaf not in below(other)
        ):
            same = {a for a, v in zip(leaf.axes, variables) if v in cut}
            same = same.union(*(w for w in awkward(claim) if local_size(w & same) > 1))
            names = {v: w for x, vs in host.factors for y, ws in claim.factors if x is y for v, w in zip(vs, ws)}
            own = tuple(a for a in leaf.axes if a in same) + tuple(
                names[v] for v in cut if names.get(v) in listed(claim)
            )
            shared = fold_of(claim, own, leaf) == fold_of(host, cut, other)
            if 1 < local_size(own) <= 2**22 and (
                shared or move_time(claim, own, reuse) < point_time(table) + mend_time(claim) * (not rides_along(leaf))
            ):
                return own


def fold_of(term, cut, tensor):
    return next({leaf for leaf, _ in group} for group in split(term.factors, cut) if any(x is tensor for x, _ in group))


def beside(claim, host, cut, at_hand, reuse):
    """A cut after which a claim on one of the host's tensors is more like the claim that the host leaves there."""
    tensor = claim.factors[0][0]
    names = {v: w for x, vs in host.factors for y, ws in claim.factors if x is y for v, w in zip(vs, ws)}
    same, card = tuple(names[v] for v in cut if v in names), tensor.axes[: bool(tensor.card)]
    if len(fold_of(host, cut, tensor)) > 1 and fold_of(claim, same, tensor) == fold_of(host, cut, tensor):
        return same
    if variables := frozenset().union(*awkward(claim)):
        close = local_size(variables.intersection(same)) > local_size(variables.difference(same))
        own = union(card, (v for v in tensor.axes if v in variables or v in same and not close))
        return local_size(own) <= 2**24 and move_time(claim, own) < onward_time(claim, at_hand) and own
    return move_time(claim, card, reuse) < 10 * LAUNCH and card
