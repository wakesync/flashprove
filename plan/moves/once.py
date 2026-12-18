# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof: advice, sets, and the tie to the copy (plan/once.py, tie.py)."""

from functools import cache
from math import prod
from types import SimpleNamespace

from plan.limbs import limbs as limbs_of
from plan.moves import rules
from plan.moves.algebra import Work
from plan.moves.folding import FOLD, POINT, defined, johnson
from plan.moves.syntax import (
    ONE,
    Claim,
    Term,
    Var,
    aff,
    define,
    equal,
    numbered,
    product,
    tie,
    tops,
    variables,
    vec,
    volume,
)
from plan.moves.tensors import LIMB, flat_index, in_limbs
from plan.moves.weights import moved_to
from plan.program import log2


class Once:
    all_advice, tie = (), None

    # Advice is read like weights

    def on_advice(self, once):
        self.once, self.all_advice, self.trees, self.js = (
            once,
            once.advice.values(),
            {},
            (POINT, Var("card", self.cards)),
        )

    def weight(self, c, number):
        return self.advice(number) if c.keep == "advice" else super().weight(c, number)

    @cache
    def advice(self, number):
        words = self.once.words[number]
        return define(
            "advice", vs := variables(card=self.cards, row=words.places, col=words.width), self.words(words)(*vs)
        )

    def claim_rows(self, c, number, a, b, old, vs=None, lines=1, on_limb=None, by=()):
        if c.keep != "advice":
            return super().claim_rows(c, number, a, b, old, vs, lines, on_limb, by=by)
        words, (card, row, col) = self.once.words[number], (leaf := self.advice(number)).claim.free
        args = leaf(*vs).fs[0].args
        a, b = define("weights on rows", [card, row], *moved_to(a, [card, row], args[:2])), define(
            "weights on columns", [col], *moved_to(b, [col], args[2:])
        )
        self.word_term(
            words,
            len(self.committed[words].terms),
            a(card, row),
            ONE,
            b(col),
            old,
            (card, row, col),
            by=[a, b, leaf, *by],
        )

    def on_rules(self, due):
        self.goals.update((Claim(self.tensor(self.where_it_holds(a))), None) for a in due)

    # Equal products. A node is a leaf on (point, card, ...), with the debt that it has the product of the factors below it.

    def regrouped(self, n, *words):
        """In a class these rest on tests, and the rule's other results could lead back to what it needs."""
        rule = rules.regroup(*words)
        return self.infer(rule._replace(gives=rule.gives[n : n + 1]))[0] if self.tidied else self.infer(rule)[n]

    def flipped(self, debt):
        return self.regrouped(2, debt, debt)

    def refined(self, debt, *nodes):
        """On the debt's left these nodes give way to their factors."""
        for node in (node for node in nodes if node.debt):
            debt = self.regrouped(0, self.flipped(node.debt), debt)
        return debt

    def halved(self, node):
        *rows, col = map(
            Var,
            ("row", "col")[2 + len(self.js) - len(node.shape) :],
            (*node.shape[len(self.js) : -1], node.shape[-1] // 2),
        )
        leaf = defined(
            "products", [*self.js, *rows, col], lambda x: rules.level(x, node, self.js, rows, [col], [], 2).needs[0]
        )
        leaf.debt = self.refined(*self.infer(rules.level(leaf, node, self.js, rows, [col], [], 2)), node)
        return leaf

    def levels(self, node, depth):
        return [node] + [node := self.halved(node) for _ in range(depth)]

    def in_a_row(self, nodes):
        """Their entries one after the other. Its .layers unfold it to them."""
        if len(nodes) == 1:
            vs = tuple(map(Var, ("row", "col"), nodes[0].shape[len(self.js) :]))
            leaf = define(
                "factors", [*self.js, i := Var("i", volume(vs))], (tie(i, vs) * nodes[0](*self.js, *vs)).sum(*vs)
            )
            rule, leaf.layers = rules.level(*nodes, leaf, self.js, [], vs, [], 1), [leaf]
        else:
            a, b = nodes = self.in_a_row(nodes[: len(nodes) // 2]), self.in_a_row(nodes[len(nodes) // 2 :])
            i, u, v = variables(i=a.shape[-1] + b.shape[-1], u=a.shape[-1], v=b.shape[-1])
            leaf = define(
                "factors",
                [*self.js, i],
                (tie(i, u) * a(*self.js, u)).sum(u),
                (tie(i, u.size + v) * b(*self.js, v)).sum(v),
            )
            rule, leaf.layers = rules.cut(leaf, a, b, self.js, u, v, []), [leaf, *a.layers, *b.layers]
        leaf.debt = self.refined(self.flipped(*self.infer(rule, by=[leaf])), *nodes)
        return leaf

    def whole_tree(self, nodes):
        """Ones fill it up to a power of two."""
        n = sum(prod(node.shape[len(self.js) :]) for node in nodes)
        if more := 2 ** (depth := log2(max(2, n))) - n:
            nodes = [*nodes, ones := define("ones", [*self.js, i := Var("i", more)], ONE)]
            [ones.debt] = self.infer(rules.pair(ones, [], self.js, [i]))
        row = self.in_a_row(nodes)
        row.layers += nodes[-1:] * bool(more)
        return self.levels(row, depth)

    # Sets

    def one_set(self, own, bits, points, members, are_bits):
        (j, card), (k, v) = self.js, variables(bit=bits.axes["bit"], value=len(own.values))
        coins, limbs = self.coin_name(points), LIMB.size * any(map(in_limbs, members))
        x = limbs if self.F.engine.settings.limbs > 1 else self.made("points", [2], coins, ("points",))
        V = (
            self.numbers([n for word in own.values for n in limbs_of(word)], (v.size, limbs))
            if limbs
            else self.numbers(own.values)
        )

        def gap(leaf, *vs):
            at = (limbs + 1) * j
            return vec(coins, at) if x == limbs else x(j), (
                -(vec(coins, at + 1 + LIMB) * leaf(*vs, LIMB)).sum(LIMB) if limbs else -leaf(*vs)
            )

        b = define("bits of counts", [k, card, v], entry := self.array(bits, card=card, bit=k, value=v))
        self.show(rules.is_bit(b(k, card, v)), [b, are_bits or rules.is_bit(entry)])
        c, D = define("counts", [card, v], *(2**i * b(i, card, v) for i in range(k.size))), define(
            "differences", [j, v], *gap(V, v)
        )
        P = define("squares", [j, k, v], *(tie(k, i) * D.power(2**i, j, v) for i in range(k.size)))
        N, parts = define("factors of counts", [j, card, k, v], ONE, b(k, card, v) * P(j, k, v), -b(k, card, v)), []
        for leaf in (self.weight(w.commitment.handle, w.part) for w in members):
            _, *vs = leaf.claim.free[:3]
            parts.append((leaf, define("factors of entries", [j, card, *vs], *gap(leaf, card, *vs)), vs))
        return rules.Joined(parts, V, c, b, x, D, P, N, v)

    def on_own_axes(self, w, among):
        leaf, own, names = among[1], self.leaf(w), self.naming(w.axes)
        (card, row, *rest), i = leaf.claim.free, Var("i", self.cards * leaf.shape[1])
        rows = define("all rows", [i, *rest], (tie(i, (card, row)) * leaf(card, row, *rest)).sum(card, row))
        [among] = self.infer(
            rules.reshaped(rows, [[card, row], *([v] for v in rest)], leaf(card, row, *rest), among), by=[rows]
        )
        entry = rows(*(flat_index(axes, map(names.get, axes)) for axes in (w.rows, w.columns)), *rest[1:])
        return self.infer(rules.reshaped(own, [[v] for v in own.claim.free], entry, among), by=[own, rows])[0]

    def on_sets(self, once, bits, points, coins, sides, depths, turned, horner=None):
        (j, card), sets, levels = self.js, {}, {}
        are_bits = horner and rules.is_bit(
            self.array(
                horner[0], index := dict(zip(("card", "bit", "value"), variables(card=card.size, **horner[0].axes)))
            )
        )
        members = {own: [w for w in depths if once.members[w.commitment][w] is own] for own in bits}
        chunks = [w for w in depths if once.members[w.commitment][w] is None]
        for own in bits:
            s = sets[own] = self.one_set(own, bits[own], points[own], members[own], are_bits)
            levels |= {
                w: self.levels(factors, depths[w]) for w, (_, factors, _) in zip(members[own], s.parts) if not chunks
            }
        found, marked, width = self.starred(sets, members, depths, levels) if chunks else ((), None, s.b.shape[0])
        tops_of, k = {w: self.turned(levels[w][-1]) if w in turned else levels[w][-1] for w in depths}, s.b.claim.free[
            0
        ]
        left, right = self.whole_tree(list(tops_of.values())), (
            self.by_horner(sets.values(), k, horner[1]) if horner else self.whole_tree([s.N for s in sets.values()])
        )
        roots, rule = rules.pair(right[-1], left[-1:], self.js, [Var("col", 1)]), marked or rules.bySets(
            list(sets.values()), j, k, [card]
        )
        fact, listed, names = (
            "sets",
            [(*debt[2:], s.x) for debt, s in zip(rule.gives, sets.values())],
            [self.coin_name(points[own]) for own in sets],
        )
        if self.F.engine.settings.limbs > 1:
            fact, listed, rule = (
                "rowSets",
                list(zip(listed, names)),
                rules.byRows(list(sets.values()), names, j, k, LIMB, [card]),
            )
        for step in self.in_chunks[::-1] if chunks else ():
            left[-1].debt = self.regrouped(0, self.flipped(step), left[-1].debt)
        even = self.flipped(self.refined(self.flipped(*self.infer(roots)), right[-1]))
        self.regrouped(0, self.flipped(left[-1].debt), even, rule.needs[-1][2])
        self.watch(names[0][0], fact, tops([card]), listed, width)
        if chunks:
            self.ranges_of(found, rule, members)
        for own, counted in () if chunks else zip(sets, self.infer(rule)):
            for w, among in zip(members[own], self.infer(rules.from_counts(counted))[1:]):
                self.goals[self.on_own_axes(w, among)] = None

        weight = self.array(coins, card=card, row=j)
        self.show(*roots.needs, adding=[(same := equal(left[-1](j, card, 0), right[-1](j, card, 0)),)])
        whole = horner and (horner[0], index)
        (
            self.equal_marked(found, bits, members, same, whole)
            if chunks
            else self.equal_products(sets, bits, members, rule, same, whole)
        )
        for tree, nodes, sign, held in zip(sides, (left, right), (1, -1), self.join(same, weight)):
            self.trees[tree] = SimpleNamespace(
                levels=nodes, index=[j, card], dims={"row": j}, weights=[sign * weight], held=[held], sign=-sign
            )
        if horner:
            self.join(are_bits, *(self.array(x, index) for x in horner[4][::-1]))
            right = yield from self.join_powers(self.trees[sides[1]], k, *horner[2:4], horner[5])
        yield "tops", once

        x, y = map(self.trees.get, sides)
        self.unfold(y.held, *right[0].layers, *(leaf for s in sets.values() for leaf in (s.N, s.b)))
        first, on_point, on_col = 0, -x.weights[0] * x.weights[1], x.weights[2].fs[0].leaf
        for w in depths:
            row, col = variables(row=levels[w][-1].shape[2], col=levels[w][-1].shape[3])
            weights, first = [
                on_point,
                on_col(first + aff((col, row) if w in turned else (row, col))),
            ], first + row.size * col.size
            held = (product(weights) * levels[w][-1](j, card, row, col)).sum(j, card, row, col)
            self.trees[w] = SimpleNamespace(
                levels=levels[w],
                index=[j, card, row],
                dims={"point": j, "row": row},
                weights=weights,
                held=[held],
                sign=1,
            )
        ones = (
            [(on_point * on_col(first + (i := Var("i", on_col.shape[0] - first)))).sum(j, card, i)]
            if first < on_col.shape[0]
            else []
        )
        self.trade(
            x.held, [self.trees[w].held[0] for w in depths] + ones, by=left[0].layers + [tops_of[w] for w in turned]
        )
        for w in chunks:
            self.take_top(w)

        for own, s in () if horner else sets.items():
            note, entry = (yield "count", own), self.array(bits[own], card=card, bit=k, value=s.v)
            self.join(
                rules.is_bit(entry),
                self.array(note["on_value"], value=s.v),
                self.array(note["on_bit"], card=card, bit=k),
            )

    def turned(self, node):
        row, col = map(Var, ("row", "col"), node.shape[2:])
        leaf = define("turned", [*self.js, col, row], node(*self.js, row, col))
        leaf.debt = self.refined(*self.infer(rules.turn(leaf, node, self.js, row, col)), node)
        return leaf

    def by_horner(self, sets, k, array):
        """The counts' product is a committed word, which comes from a product T for each bit (spec/PROTOCOL.md, section 13)."""
        (j, card), js, n = self.js, self.js, Var("bit", k.size + 1)
        sets = [
            (s, define("factors of bits", [*js, k, s.v], ONE, s.b(k, card, s.v) * s.D(j, s.v), -s.b(k, card, s.v)))
            for s in sets
        ]
        self.js = *js, k
        levels = self.whole_tree([Q for _, Q in sets])
        levels[0].layers += (Q for _, Q in sets)
        self.refined(
            *self.infer(
                rules.level(T := define("T", self.js, levels[-1](*self.js, 0)), levels[-1], self.js, [], [], [], 1)
            ),
            levels[-1],
        )
        self.js, R = js, define("R", [*js, n], self.array(array, card=card, point=j, bit=n))
        first, top = define("product of the counts", js, R(*js, 0)), define(
            "product of the counts", [*js, Var("col", 1)], R(*js, 0)
        )
        [debt] = self.infer(rule := rules.horner(sets, T, R, first, j, k, [card]))
        step = self.flipped(*self.infer(rules.level(first, top, js, [], [], [], 1), by=[first, top]))
        top.debt, top.parts = self.infer(rules.regroup(step, self.flipped(debt)))[1], (levels, T, R, *rule.needs[-4:-2])
        self.true_powers(array, *top.parts[1:])
        return [top]

    def join_powers(self, x, k, first, steps, s):
        """Gives x the tree of T, whose rows are (point, bit). Returns its levels."""
        (j, card), [top], row = self.js, x.levels, Var("row", 2 * k.size)
        (levels, T, R, *claims), steps = top.parts, self.array(steps, card=card, point=j, bit=k)
        ends, step = (Claim(-t for t in claim.terms) for claim in claims)
        for claim, minus in zip(claims, (ends, step)):
            self.show(claim, adding=[(minus,)])
            self.holds(minus, adding=[(claim,)])
        plain, old = self.join(step, steps)
        self.unfold([*x.held, plain, self.join(ends, self.array(first, card=card, point=j))[0]], top, R)
        part = self.summand(
            s,
            dict(card=card, point=j, bit=k),
            [steps],
            [R(j, card, 1 + k), R(j, card, 1 + k), T(j, card, k)],
            old=[old],
        )
        yield s
        self.unfold(part.terms[:1], R)
        x.levels, same = [], []
        for node in levels:
            col, below = Var("col", node.shape[-1]), x.levels[-1:]
            x.levels.append(
                leaf := define(
                    "products by rows",
                    [card, row, col],
                    (
                        product(below[0](card, row, 2 * col + h) for h in range(2))
                        if below
                        else (tie(row, (j, k)) * node(j, card, k, col)).sum(j, k)
                    ),
                )
            )
            same = [
                self.show(equal(leaf(card, (j, k), col), node(j, card, k, col)), [leaf, *same, *[node] * bool(below)])
            ]
        x.levels[0].layers = [x.levels[0], *levels[0].layers]
        on_row = define(
            "weights on rows", [card, row], (tie(row, (j, k)) * part.coefs[1] * part.eq(card, j, k)).sum(j, k)
        )
        x.index, x.dims, x.weights = [card, row], {"row": row}, [on_row(card, row)]
        x.held = self.trade(
            part.terms[1:], [(on_row(card, row) * leaf(card, row, 0)).sum(card, row)], by=[on_row, T, *same]
        )
        return x.levels

    def on_level(self, summands, depth):
        """A sum-check takes each tree's term to its nodes of this depth."""
        card, parts = self.js[1], []
        for tree, s in summands.items():
            x, halves = self.trees[tree], len(s.secret)
            nodes, sign = x.levels[depth], 1 if depth else x.sign
            col, i = variables(col=nodes.shape[-1] // halves), Var("col", nodes.shape[-1])
            secret = [sign * nodes(*x.index, halves * col[0] + half) for half in range(halves)]
            parts.append(
                (
                    x,
                    getattr(x, "chunk", None),
                    self.summand(
                        s,
                        x.dims | {"card": card, "col": col},
                        x.weights,
                        secret,
                        old=x.held,
                        by=x.levels[depth + 1 :][: halves - 1],
                    ),
                    *col,
                    i,
                    sign * nodes(*x.index, i),
                )
            )
        yield s
        for x, chunk, part, col, i, entry in parts:
            both, n = Var("both", i.size), len(part.coefs)
            on_col = define(
                "weights on nodes",
                [both],
                *((tie(both, n * col + half) * coef * part.eq(col)).sum(col) for half, coef in enumerate(part.coefs)),
            )
            *points, row = x.dims.values()
            x.last, x.weights = part, [part.eq(*points, card), part.eq(row) * (chunk.used if chunk else ONE), on_col(i)]
            x.held = self.trade(
                part.terms,
                [(product(x.weights) * entry).sum(*points, card, row, i)],
                by=[on_col, *chunk.kept[depth : depth + 1]] if chunk else [on_col],
            )

    def on_members(self, trees):
        """trees maps each of the planner's trees to its tensor. A large one has a tree for each point."""
        for w in dict.fromkeys(trees.values()):
            own, x = [tree for tree in trees if trees[tree] is w], self.trees[w]
            if len(own) == 1:
                self.trees[own[0]] = x
                continue
            if any(tree.first for tree in own):
                self.by_rows(own, x)
                continue
            term = x.held[0]._replace(bound=x.held[0].bound[1:])
            for n, (tree, held) in enumerate(
                zip(own, self.trade(x.held, [term.at({POINT: n}) for n in range(2)], expand=2))
            ):
                self.trees[tree] = SimpleNamespace(
                    levels=x.levels,
                    index=[n, *x.index[1:]],
                    dims={"row": x.dims["row"]},
                    weights=[t.at({POINT: n}) for t in x.weights],
                    held=[held],
                    sign=1,
                )
        yield "descended", trees
        for tree, w in trees.items():
            if tree is w:
                self.hand_over_chunk(w, self.trees[w])
                continue
            x, leaf = self.trees[tree], self.weight(w.commitment.handle, w.part)
            (on_point, on_row, on_col), points, vs, by = (
                x.weights,
                [*x.dims.values()][:-1],
                leaf.claim.free,
                x.levels[:1],
            )
            if (row := x.dims["row"]) is not vs[1]:
                by = [*by, whole := define("on rows", [vs[1]], (tie(vs[1], x.index[2]) * on_row).sum(row))]
                on_row = whole(vs[1])
            a, on_limb, (point, entry) = (
                -on_point.sum(*points) * on_row,
                None,
                (-t.at({POINT: x.index[0]}) for t in x.levels[0].claim.terms[1:]),
            )
            if LIMB in vs:
                a, on_limb = -x.last.eq(vs[0]) * on_row, (x.last.eq(*points) * Term(fs=entry.fs[:1])).sum(*points)
            new = [
                (a * on_col * (on_limb or ONE) * leaf(*vs)).sum(*vs),
                (product(x.weights) * point).sum(*points, vs[0], row, vs[2]),
            ]
            self.claim_rows(
                w.commitment.handle, w.part, a, on_col, self.trade(x.held, new, by=by)[:1], vs[:3], on_limb=on_limb
            )

    def by_rows(self, own, x):
        """A larger tensor has trees for runs of its rows."""
        [term], row, sizes, new = x.held, x.dims["row"], {tree.first: tree.array.axes["row"] for tree in own}, []
        for n, tree in enumerate(own):
            run, point = Var("row of a run", sizes[tree.first]), [POINT] * (tree.points.size > 1)
            at = {row: tree.first + run} | ({} if point else {POINT: int(n > 0 and own[n - 1].first == tree.first)})
            new.append(term._replace(bound=tuple(v for v in term.bound if v not in at)).at(at).sum(run))
            self.trees[tree] = SimpleNamespace(
                levels=x.levels,
                index=[at.get(POINT, POINT), x.index[1], at[row]],
                dims=dict.fromkeys(["point"] * len(point), POINT) | {"row": run},
                weights=[t.at(at) for t in x.weights],
                sign=1,
            )
        for tree, held in zip(
            own, self.trade(x.held, new, expand=2, adding=[(self.in_ranges(row, list(sizes.values())), -term)])
        ):
            self.trees[tree].held = [held]

    # The tie

    def on_tie(self, words, z):
        self.matrices
        x, (card, place, word) = self.given, variables(card=self.cards, place=words.places, word=words.width)
        col, i, row, point = numbered(self.code.len - 1, 0), *x.weights.claim.free, numbered(1, 2)
        self.committed[words].leaf = self.shared("pads of the copy", lambda: self.words(words))
        tail, skip = self.words(words)(card, place, word), self.code.skip
        body = (tie(col, skip + word) * tie(row, (place, card)) * tail).sum(card, place, word), (
            tie(col, self.tails + i) * x.weights(i, row)
        ).sum(i)
        rows = self.shared("rows of the copy", lambda: define("rows of the copy", [col, row], *body))
        z, copy = self.made("points of the copy", [2], self.coin_name(z), ("points",)), self.reserved[6]
        code = johnson(self.code.n * getattr(self.F.engine, "copy_cosets", 1), self.code.len, skip=skip)
        copy.shape = code.n, self.rows
        self.watch(z.round, "pinned", rows, copy, z, self.rows, code)
        self.watch(z.round, "outside", copy, z, self.rows, code)
        self.tie = rows, (answers := self.send("answers of the copy", 2, self.rows)), z
        self.further_goals += self.show(equal(x.weights(i, row), rows(self.tails + i, row)), [rows]), (
            said := rules.answered(skip, answers, z, rows, point, row, col)
        )

        coins, blocks, total = (yield "tied", words)["coins"], [], None
        for first, j, k in x.fold.blocks:
            blocks.append((Claim(t.at({row: first + j}) for t in said.terms), -tie(row, first + j).sum(j)))
            weighed = self.weigh(blocks[-1][0], vec(k, j), keep=[point])
            total = self.merge(total, weighed, k) if total else weighed
        self.ties(words, said, blocks)
        cover = self.cover(row, sorted((first, j) for first, j, _ in x.fold.blocks))
        self.show(said, adding=blocks + [(cover, -t) for t in said.terms])

        on_rows = define(
            "first fold", [row], *((tie(row, first + j) * vec(k, j)).sum(j) for first, j, k in x.fold.blocks)
        )
        w, weight = x.fold.w, self.array(coins, point=point)
        tested = Claim(
            [
                -(on_rows(row) * answers(point, row)).sum(row),
                (on_rows((place, card)) * tail * z.power(skip + word, point)).sum(card, place, word),
                (w(self.tails + i, 0) * z.power(self.tails + i, point)).sum(i),
            ]
        )
        self.show(total, [rows, on_rows, x.weights, x.fold.true, *x.fold.sums], [(tested,)])
        (_, on_tails, on_body), powers = self.join(tested, weight), define(
            "powers", [col], (weight * z.power(col, point)).sum(point)
        )
        self.word_term(words, 0, on_rows((place, card)), ONE, powers(skip + word), [on_tails], by=[powers])
        self.unfold(self.trade([on_body], [(powers(self.tails + i) * w(self.tails + i, 0)).sum(i)], by=[powers]), w)

    def cover(self, v, runs):
        """The claim that v lies in just one of these runs, each (its start, a variable)."""
        claim, rest = equal(ONE, *(tie(v, first + j).sum(j) for first, j in runs)), Var("rest", v.size)
        work = Work(claim.terms)
        work.copy(cell := work.cells[0], v.aff, rest, ())
        for _, j in runs[:-1]:
            work.cut(cell, *cell.term.bound, j.size)
            cell = work.todo[-1]
        return self.because([], [claim], steps=work.finish().steps)[0]
