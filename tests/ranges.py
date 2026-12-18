# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""reference/ranges against the commit program's facts, with single words, entries and lines moved to both sides of each bound.

    python3 tests/ranges.py [general|transformer|hybrid[:CLASS[:SEED]] ...]

If KLE names Lean's program, it is asked too. Its rules want some helper words, not those of the opening.
"""

import os
import pickle
import re
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from math import isqrt, prod
from multiprocessing import get_context
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np
import torch

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
import reference_general as of_general
import reference_hybrid as of_hybrid
import reference_transformer as of_transformer
from class_numbers import constants, small as text_of
from functions.ints.known import Misfit
from functions.menu import angles, classes, hybrid as menu_hybrid, ranges
from functions.menu.held import Values
from functions.menu.narrowed import Narrowed
from functions.menu.rules import LIMB, Menu
from functions.super.format import FEATURES, WEIGHTS
from plan.rooms import Mask, alive
from plan.tensors import Told
from reference import held, lean
from reference.member import member as member_of
from reference.opening import Opening, joined
from reference.ranges import commit_proof
from reference.ranges.commit_proof import Member

KLE = os.environ.get("KLE")


class Loaded(Opening):
    def __init__(self, folder, words):
        super().__init__(folder, words)
        self.files = {str(x.relative_to(folder)): np.fromfile(x, np.int8) for x in folder.rglob("*") if x.is_file() and not x.suffix}

    def planes(self, name, digits, length, rows=None):
        x = self.files[name].reshape(digits, -1, length)
        return x if rows is None else x[:, rows]


class Program(ranges.Ranges):
    """Its words and files are those of the opening."""

    def __init__(self, c, member, given, opening):
        self.given, self.opening = given, opening
        super().__init__(c, member, None, trial=True, plan=False)

    def told(self, name, on, data, limits):
        word = Menu.told(self, name, on, data if name.endswith(("/low", "/high")) else self.given.get(name), limits)
        if isinstance(word, Told) and name not in self.opening.words:
            self.opening.words[name] = word.data = word.data.astype(object)
            self.opening.told[name] = word
        return word

    def schedule(self):
        self.both, self.once = self.ends(), Values(self.F, self.opening.folder)
        self.once.file = lambda w: self.opening.files[w.name].reshape(-1, *(alive(a.size) for a in w.axes))
        for family in self.families.values():
            family.once = self.once
        self.owners = [family.on("start", "family", family.lives) for family in self.families.values()]
        self.views = [self.layer(i) for i in range(self.settings["layers"])]
        self.narrowed, self.declared = Narrowed(self, self.views, strict=True), self.weights(self.views)

    def admits(self):
        if not all(x.range[0] <= np.min(x.data) and np.max(x.data) <= x.range[1] for x in self.opening.told.values()):
            return False
        try:
            self.once.reads = True
            self.state_model(self.both)
            [m.state(w[m.family]) for views, w in zip(self.views, self.declared) for m in views if m.lives]
            self.state_switches(self.views)
            return True
        except Misfit:
            return False


class Batch(Menu):
    told = Program.told

    def __init__(self, c, member, given, opening):
        self.given, self.opening = given, opening
        super().__init__(c, member, trial=True, plan=False)


def few(member):
    shape = member["settings"]["shape"]
    return shape["width"] * shape["queries"] * shape["key_heads"]


def remembered(step):
    """Most moves leave its inputs as they are."""
    known = {}

    def again(self, *given):
        own = self.opening.files.get(self.at + given[0], np.zeros(0)).tobytes()
        if (key := hash((self.at, own, pickle.dumps(given)))) not in known:
            before, self.broken = self.broken, []
            known[key], self.broken = (step(self, *given), self.broken), before
        self.broken += known[key][1]
        return known[key][0]

    return again


def still(step, typed):
    """Long tables are read once, but where they are turned."""
    again = lambda self, n: step(self, n) if TURNS else TABLES[n] if n in TABLES else TABLES.setdefault(n, step(self, n).max((1, 2), keepdims=True))
    return again, lambda self, name, x: (TURNS or not name.endswith(("/cos", "/sin"))) and typed(self, name, x)


TURNS, TABLES, Member.reach, Member.short = False, {}, remembered(Member.reach), remembered(Member.short)
Member.angles, Member.typed = still(Member.angles, Member.typed)


def masks():
    return {name: 1 * (np.arange(x.room) < x.live) for name, x in Mask.made.items() if not x.unit}


def drawn(kind, name, draw, folder):
    """The class, its constants, a member, its sizes and its words."""
    if kind == "hybrid":
        sizes = of_hybrid.SIZES | dict(heads=4, groups=2) | (dict(width=4096, latent=1024, experts=2) if name == "rooms" else {})
        sizes |= dict(width=max(sizes["width"], 512), latent=1024, experts=8) if KLE else {}
        D = sizes["width"]
        c = of_hybrid.settings(name, dict(slots=2, chunks=2) if name == "far" else {}, sizes) | {"families": ["super"]}
        member = {"family": "super", "config": sizes | {"pattern": "M*NEF", "downs": ""}, "ends": {"used": 960, "stops": [7], "gain": 3, "digits": 2}}
        menu = of_hybrid.Seen(c, member, True, trial=True, plan=False)
        files = {w["super"][key].name: (x, WEIGHTS[key].digits) for views, w in zip(*menu.declared) for m in views for key, x in of_hybrid.made_up(draw, m, w, 1).items()}
        cap = 4096 * ranges.MOST_LOGIT**2 // (9 * FEATURES**2 * D) >> 9 * (not KLE)
        files["head/lines"] = of_hybrid.lines(draw, 1024, 3 * D, -(2**14), 2**14 - 1, isqrt(cap), 1) * (np.arange(1024) < 960)[:, None], 2
        files["head/unused"], files["embedding/lines"] = (np.arange(1024) >= 960, 1), (of_hybrid.lines(draw, 1024, D, *ranges.EMBEDDING, 2**27, 1), 3)
        for key, x in files.items():
            (folder / key).parent.mkdir(parents=True, exist_ok=True)
            of_hybrid.planes(*x).tofile(folder / key)
        words = dict(gain=3, wide=isqrt(D - 1) + 1, half_root=isqrt(D) // 2, head_cap=cap) | {"super/start_count": D, "super/start_epsilon": 2**40, "super/group_epsilon": 2**22}
        return c, constants(c), member, sizes | {"layers": ["M*", "NE", "F"]}, {"model/" + key: x for key, x in words.items()}
    small = dict(layers=2, lengths={"64": dict(slots=2, positions=64, packed=True)}, slots=2, positions=64, cards=2, fixed=32)
    if kind == "general":
        n = dict(round=1024, rooms=8192)[name]  # Lean knows these two.
        c = of_general.class_of(name, 1024, 2, [(2, n, True)]) | {"layers": 2} if KLE else of_general.class_of(name, 32, 2, [(2, 64, True)]) | small
        while len((member := of_general.skeleton(c, draw))["settings"]["layers"]) != 2 or few(member) > 2048:
            pass
        Menu(c, member, trial=True, plan=False)
        sizes = of_general.sizes_of(public := constants(c), Opening(folder, masks()))
        return c, public, member, sizes, of_general.Drawn(public, sizes, draw, folder).words
    if KLE:  # Lean's rules have the listed rows and steps.
        of_transformer.CLASSES[name] = 8, [dict(round=(8, 1024, True), rooms=(8, 8192, False), far=(2, 8192, 2))[name]]
    of_transformer.draw, c = draw, of_transformer.class_of(name) | {"layers": 2}
    c |= dict(channels=512, rooms=c["rooms"] | dict(width=8192)) if KLE else {}
    while len((member := of_transformer.skeleton(c, False))["settings"]["layers"]) != 2 or few(member) > 2048 or member["settings"]["shape"]["width"] % c["channels"]:
        pass
    Menu(c, member, trial=True, plan=False)
    switches = {f"layer{i}/ints/turns": int(x["rotary"]) for i, x in enumerate(member["settings"]["layers"])}
    opening = Opening(folder, masks() | switches | {"model/ints/warm": [0, 1]})
    sizes = of_transformer.committed(public := constants(c), opening)
    return c, public, member, sizes, of_transformer.Drawn(public, sizes | {"heats": 1, "quiet": False}, folder, lambda x: held.parts(opening, x)).words


def faults(public, opening):
    try:
        return commit_proof.faults(member_of(public["text"], opening), opening)
    except ValueError as why:
        return [str(why).replace(" at ", " in ")]


def by_layer(m, o):
    def layer(i, a, b):
        at, room = f"layer{i}/ints/", 4 * len(o.words["mask/head0"])
        own = {key: o.word(at + key) for key in "cap inner_cap often root peak middle end longest".split()}
        own |= {x + y: o.word(at + x + y).reshape(-1, room)[: o.live("query"), : a["kv_heads"]].ravel() for x in "qk" for y in ("_reach", "_length")}
        for name, mask in [("", f"layer{i}/dense"), ("routed_", "routed0")][: 1 + (b["is"] == "MoE")]:
            u, w, n, curve = (held.by_group(o, at + name + key, mask).astype(object) for key in ("half_silu", "grain", "farthest", "curve"))
            own |= {name + "curve": curve, name + "steps": np.c_[u, w, n]}
        return dict(routed_curve=[], routed_steps=[]) | own

    found = {key: o.word("model/" + key) for key in ("wide", "half_root", "turn", "head_cap")}
    return found | dict(longest=o.word("start/ints/longest"), layers=[layer(i, *x) for i, x in enumerate(m["layers"])])


def helpers(m, opening):
    """All words, for rules that don't find their helpers."""
    if m["is"] == "int_transformer":
        return by_layer(m, opening)
    names = {y.removesuffix("/low") for y in opening.words if not y.endswith(("/high", "/cos", "/sin", "/far"))}
    return {x: np.ravel(opening.word(x)).astype(object) for x in names}


def helped(m, public, opening):
    """Whether other helper words mend what the page refuses."""
    if m["is"] == "int_general":
        old, roots = dict(w := opening.words), [isqrt(max(x - 1, 0)) + 1 for x in Member("wide", m, opening).angles(2).max((1, 2))]
        w |= {"model/turn": np.array(0), "model/wide/root": np.array(roots, object)}
        for at, (a, _) in zip((f"layer{i}/wide/" for i in range(9)), m["layers"]):
            unread = [x + y for x in "qk" if a[x + "_norm"]["is"] == "Scale" for y in ("_weights", "_together")] + ["aside"] * (a["out_norm"]["is"] == "Scale")
            w |= {at + x: 0 * w[at + x] for x in unread} | {at + "far_most": w[at + "far"].max(), at + "rule": w[at + "rule"] * np.c_[np.arange(8) < 7]}
            w |= {at + x + "_least": (w[at + x + "_least"].reshape(-1, 128).T * w[at + x + "_squared"].ravel()).T for x in "qk"}
            w |= {at + x + "_reach": w[at + x + "_reach"] + (w[at + x + "_reach"] == 2047) for x in "qk"}  # The page finds no root of 0.
        found, opening.words = not faults(public, opening), old
        return found
    if m["is"] != "int_hybrid":
        return False
    D, old = m["d_model"], (dict(opening.words), dict(opening.files))
    best = dict(wide=isqrt(D - 1) + 1, half_root=isqrt(D) // 2, head_cap=max(commit_proof.squares(m["head"]["W"]["lines"].whole()))) | {"super/start_count": D}
    opening.words |= {"model/" + x: np.array(y, object) for x, y in best.items()}
    opening.files |= {x: y[::8].repeat(8) for x, y in opening.files.items() if x.endswith("_keep")} | {"head/unused": 1 * (m["unused"] != 0)}
    found, (opening.words, opening.files) = not faults(public, opening), old
    return found


def lean_differs(public, opening, due):
    try:
        m = member_of(s := public["text"], opening)
    except ValueError:
        return False
    if m["is"] == "int_transformer" and any(re.fullmatch(r"A|B|B_0|the table|unused|.*(gates|turns|heats|warm)", x) for x in faults(public, opening)):
        return False  # These words follow from the member, so Lean has none.
    if m["is"] == "int_general" and any(re.fullmatch(r"unused|.*(last|pick|far|gates|of ._squared)", x) for x in faults(public, opening)):
        return False
    with TemporaryDirectory() as folder:
        texts = lean.laid(folder, m | {"helpers": helpers(m, opening)}, s, s.files)
        code = subprocess.run([KLE, "ranges", folder + "/member.json", *texts], capture_output=True).returncode
    return code != (not (due or helped(m, public, opening)))


def edge(put, holds, start, sign, end):
    """The last value that holds from start towards end, or end."""
    good, step = start, 1
    while sign * (end - good) > 0:
        put(trial := good + sign * min(step, sign * (end - good)))
        if not holds():
            break
        good, step = trial, 2 * step
    else:
        return good
    while abs(trial - good) > 1:
        put(middle := (trial + good) // 2)
        good, trial = (middle, trial) if holds() else (good, middle)
    return good


def turned():
    """A pair's turn at both ends of its range, with all that follows from it."""
    kind, public, sizes, opening, program, _ = CASE
    at, rows = f"model/{'wide' if kind == 'general' else 'ints'}/", public["longest"]
    used = int(np.argmax(sum(x for name, x in opening.words.items() if name.endswith("wide/pick"))))
    pair = lambda name, n: [opening.words[at + name + x].reshape(1 + (kind == "general"), n, -1)[used, :, 0] for x in ("cos", "sin")]

    def put(x, y, a=2**40):
        B, A = [(2**46, 0)], [(a, 0)]
        for _ in range(32):
            B.append(angles.cut(angles.times(B[-1], (x, y)), 46))
        for _ in range(rows // 32 - 1):
            A.append(angles.cut(angles.times(A[-1], B[32]), 46))
        table = [angles.cut(angles.times(a, b), 77) for a in A for b in B[:32]]
        for name, own in dict(within_=B[:32], step_=B[32:], span_=A, **{"": table}).items():
            for word, part in zip(pair(name, len(own)), zip(*own)):
                word[:] = part

    for x, start, sign, end in ([2**46 + 1], 0, 1, 2**25), ([2**46 - 3], 2**24, -1, 0), ([2**46, 0], 2**40, -1, 0):
        last = edge(partial(put, *x), lambda: not faults(public, opening), start, sign, end)
        for y, due in (last, True), (last + sign, False):
            put(*x, y)
            yield from [f"z at {x}, {y}"] * (program.admits() != due or bool(KLE) and lean_differs(public, opening, due)) + faults(public, opening)


def moved(job):
    """What differs, and the facts that were met."""
    (kind, public, sizes, opening, program, given), (name, is_file, row) = CASE, job
    global TURNS
    if (TURNS := name.endswith(("turn", "cos", "sin"))) and (name == "turn" or KLE and name[-2] in "oi"):  # Lean makes the tables itself.
        return [*turned()] if name == "turn" else []
    draw, holds = np.random.default_rng([*repr(job).encode()]), lambda: not faults(public, opening)
    if is_file:
        w = next(w for c in program.F.commitments for w in c.values() if w.name == name)
        digits, n = alive(w.file.buffer.digits), prod(alive(a.size) for a in w.columns) * (alive(w.rows[-1].size) if name.endswith("super/up") else 1)
        file = opening.files[name].reshape(digits, -1)
        old, least, most = joined(file), -128 * (256**digits - 1) // 255, 127 * (256**digits - 1) // 255
        run = slice(first := int(draw.integers(len(old))) // n * n, first + n)

        def put(x, at):
            for d in range(digits):
                file[d, at], x = np.asarray(x).astype(np.int8), np.asarray(x) + 128 >> 8

        louder = lambda t: put((old[run] * t // 64).clip(least, most), run)
        louder(edge(louder, holds, 64, 1, 2**12))
        at = first + int(abs(joined(file[:, run])).argmax() if draw.integers(2) else draw.integers(len(old[run])))
        start, one, ends = int(joined(file[:, at])), lambda x: put(x, at), (least, most)
    else:
        parts = [opening.words[x] for x in (name + "/low", name + "/high") if x in opening.words] or [opening.words[name]]
        live = np.shape(np.reshape(given[name], [alive(a.size) for a in opening.told[name + "/low" * (len(parts) > 1)].axes]))
        at = tuple(int(draw.integers(n)) for n in live)
        at = at if row is None else (row, 0) if name.endswith("rule") else (*at[:-2], row, 0)
        start, ends = sum(int(x[at]) << LIMB * i for i, x in enumerate(parts)), (-(2**95), 2**95)

        def one(x):
            for part, y in zip(parts, (x % 2**LIMB, x >> LIMB) if parts[1:] else [x]):
                part[at] = y

    found = []
    for sign, end in zip((-1, 1), ends):
        last = edge(one, holds, start, sign, end)
        for x, due in [(last, True), (last + sign, False)][: 1 + (last != end)]:
            one(x)
            found += [] if due else faults(public, opening)[:1]
            if not (KLE and kind == "general") and program.admits() != due:
                found.append(f"{name} at {at}: the page {'takes' if due else 'refuses'} {x} ({faults(public, opening)}), from {start}")
            if KLE and lean_differs(public, opening, due):
                found.append(f"{name} at {at}: Lean differs on {x} ({faults(public, opening)}), from {start}")
        one(start)
    is_file and put(old, slice(None))
    return found


def loosen(sizes, opening, holds):
    """Raises the further words, from the outside in, so that other facts bind first. Lines that they multiply go to 0."""
    for name in (x for x in opening.files if re.search("/(o|second_o|down|routed_down)$", x)):
        opening.files[name][:] = 0
        if name + "_line" in opening.words:
            opening.words[name + "_line"][()] = min(opening.word(name + "_line"), 1)
    for key in "longest end middle loudest largest h_length routed_peaks peaks routed_curve curve o_factor down_factor peak q_length k_length q_reach k_reach q_most k_most".split():
        for name in (x for x in opening.told if re.fullmatch(rf"layer\d/\w+/{key}(/high)?", x)):
            old = (word := opening.words[name]).copy()
            louder = lambda t: word.__setitem__(..., old + t * np.maximum(old, 1) // 64)
            louder(edge(louder, holds, 0, 1, 2**40) * 3 // 4)


def case(kind, name="round", seed=0):
    global CASE
    classes.listed(name), Mask.made.clear(), TABLES.clear()
    (folder := ROOT / f"out/ranges/{kind}-{name}-{seed}").mkdir(parents=True, exist_ok=True)
    c, public, member, sizes, given = drawn(kind, name, np.random.default_rng(int(seed)), folder)
    (folder / "private.json").write_text('{"config": {"padding": {}}}')
    opening = Loaded(folder, {"": 0})
    opening.told = {}
    program = Program(c, member, given, opening)
    assert program.admits()
    Batch(c, member, given, opening)
    opening.words |= masks()
    public["text"], commit_proof.WIDEST = text_of(c), c["rooms"]["width"]
    assert not (why := faults(public, opening)), why
    CASE = kind, public, sizes, opening, program, given
    int(seed) % 2 and loosen(sizes, opening, lambda: not faults(public, opening))
    assert program.admits()
    names = [(x, False, None) for x in given if x in opening.words or x + "/low" in opening.words] + [(x, True, None) for x in opening.files]
    names += [(x, False, i) for x in given for key, n in (("/rule", 7), ("/silu", 3), ("d_silu", 3)) if x.endswith(key) for i in range(n)]
    with ProcessPoolExecutor(len(os.sched_getaffinity(0)), get_context("fork")) as pool:
        found = sum(pool.map(moved, names + [("turn", False, None)] * (kind != "hybrid")), [])
    met, found = {re.sub(r"layer\d+/|start/", "", x) for x in found if " at " not in x}, [x for x in found if " at " in x]
    print(kind, name, seed, sizes, f"{len(names)} words and files met", sorted(x for x in met if "type of" not in x), *found, sep="\n", flush=True)
    return not found


if __name__ == "__main__":
    torch.set_num_threads(1)
    every = "general:round:2 general:rooms:1 general:round:5 transformer:round:1 transformer:rooms:2 transformer:far:1 hybrid:round:0 hybrid:rooms:2".split()
    with patch.object(classes, "kinds_of", lambda pattern, _: pattern):
        sys.exit(not all([case(*x.split(":")) for x in sys.argv[1:] or every]))
