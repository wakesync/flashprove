# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A made-up member of a class, with small sizes where they are private, and with the public numbers of its spec (run/drawn.py)."""

import json
import re
import subprocess
import sys
from functools import cache
from math import ceil, isqrt, log2
from tempfile import TemporaryDirectory
from pathlib import Path

import numpy as np
import torch

from functions.ints import curves
from functions.ints.known import Misfit
from functions.ints.settings import GATE_SCALES, GROUP, HEAD, ONES, SHARE_SHIFT, Steps, framed_head_cap, holds, inner_code, save, stream_code, weight_digits
from functions.ints.wide import FINER, LIFT, largest_factor, largest_share
from functions.menu import angles, classes, least, member, sample
from functions.menu.fill import reach_of
from functions.menu.look import check_budgets, check_kernels
from functions.menu.ranges import MOST_LOGIT
from functions.super import convert
from functions.super.format import LAST, LOGIT, layers_of
from functions.super.released import NAMES, Released
from plan.program import round_up
from statement import narrow
from statement.spec import Error, get
from statement.turns import FINE, plain

ROOT = Path(__file__).resolve().parents[2]
MUTE = []  # as in run/made_up.py, once a member is drawn
SMALL = dict(query=3, head0=2, expert0=1, routed0_groups=4, group=3, query0=2, key_head=3, expert=3, pick=4, m0=2, s0_groups=3, wide_head0=3, wide_expert=3, wide_group=3)
FORMATS = "sum code bits v exp router stages shift top frequencies runs reach lines dense".split()
QUIET = 0.6  # All blocks add so much of the stream's length.


def picked(c, draw, layers=0, check=check_budgets):
    """The family, the depth and all masks, switches and pins."""
    room, least.STEPS = least.rooms(c), 10**5
    for family in draw.permutation(narrow.viewed(c)).tolist() * 20:
        solve = lambda depth, given: next(least.solved(c, family, depth, room, given), None)
        depth = next((n for n in sorted(range(1, c["layers"] + 1), key=lambda n: abs(n - (layers or c.get("group", 3)))) if solve(n, {})), 0)
        wishes = []
        for i in range(depth):
            named = lambda key: key.replace("mask/", f"mask/layer{i}/{family}/") if "/" in key else f"layer{i}/{family}/{key}"
            wishes.append(own := [{named(key): n for key, n in x.items()} for x in draw.permutation([*least.forms(family, c)])])
            own.sort(key=lambda x: x.get(named("mask/far"), x.get(named("mask/attention"))) != (i % 4 == 1) if "join" in c else 0)
            wishes += [[{f"mask/layer{i}/{'wide/' * (family == 'wide')}{key}": int(draw.integers(n)) + 1}] for key, n in dict(dense_groups=9, chosen=4).items()]
        wishes += [[{"mask/d0": n, least.LAST: n - 1} for n in sorted(range(1, 12), key=lambda n: (n > 4) * n + draw.random())]]
        wishes += [[{"mask/member0": x} for x in draw.permutation([1, 2, 4, 8]).tolist()], [{narrow.HEATS: 1}]]
        wishes += [[{f"mask/{key}": int(draw.integers(min(n, room.get(f"mask/{key}", 1)))) + 1}] for key, n in SMALL.items() if key != "group" or "join" not in c]
        known = depth and solve(depth, {})
        for own in wishes * bool(depth):
            given = {key: x for key, x in known.items() if re.match(r"mask/|layer.*(?<!far)$|model/(ints|wide)/", key)}
            "mask/member0" in own[0] and given.pop("mask/group", 0)
            known = next(filter(None, (solve(depth, given | x) for x in own)), known)
        if depth and (model := least.model_of(c, family, depth, known)) and least.keeps(c, model):
            try:
                return check(c, model) or model, known
            except (Misfit, AssertionError):
                pass
    raise Error("no member was found that the GPU prover serves")


@cache
def curve(stages, gate, half, most):
    cut = ceil(log2(1.01 * gate * most / holds(2)))
    return {"gate": gate} | curves.silu_forms(Steps(stages), 0.093 / 2 ** stages[0][1], cut, half, 1, gate * most)


def row_of(coefs, stages, gate):
    """The group that Steps.coefs would have made these from."""
    weights = np.array(Steps(stages).weights)
    (a, b, v), left = coefs, len(coefs[0]) - 2 - len(weights)
    cut = min(next((i for i in range(left) if a[1 + i]), 24), stages[0][1])
    half, steps, whole = v[1 + cut], slice(left + 2, None), weights >> cut
    lift = -(v[1 + left] + half * sum(a[1 : 1 + left]) + sum(v[steps])) // 2
    own = dict(line=[half, v[0] - lift], lag=[-a[0], *whole - a[steps]], slope=[b[0], *b[steps]], lift=[lift, *v[steps] - half * whole])
    return {"gate": gate, "cut": cut} | {key: [*map(int, x)] for key, x in own.items()}


class Integers:
    """Sizes are rough: L is the usual length of a norm's input. Without a folder all matrices are 0."""

    def __init__(self, c, model, known, draw, out=None):
        pins = sample.pins(known) | {key: x for key, x in known.items() if key.endswith("/wide/far")}
        pins = {x[2][1].partition("@")[0]: 0 for x in narrow.lines(c) if x[0] == "same" and "/far@" in str(x[2])} | pins
        self.c, self.pins, self.draw, self.out, self.family = c, pins, draw, out, model["family"]
        self.s = s = json.loads(json.dumps(model["settings"] | {"least": 1}))
        self.width, self.sum, self.wide, self.limits = s["shape"]["width"], s["sum"], self.family == "wide", s.pop("limits")
        self.root, self.share = isqrt(self.width) + 1, QUIET / (2 * len(s["layers"])) ** 0.5

    def pin(self, key, x, n=None):
        """One number, or a list of n."""
        x = np.ravel(np.array(self.pins.get(f"{self.at}/{self.family}/{key}", x), object))
        return int(x[0]) if n is None else [*map(int, np.resize(x, n))]

    def keep(self, key, w):
        self.out and save(self.out / (self.at if "layer" in self.at else key) / ("lines" if self.at == "start" else key), w, weight_digits(key, self.s))
        return w

    def normal(self, *shape):
        return self.draw.standard_normal(shape, np.float32) if self.out else np.zeros((shape[0], *[1] * len(shape[1:])), np.float32)

    def plain(self, key, rms, *shape, most=511):
        return self.keep(key, (self.normal(*shape) * rms).round().clip(-most, most).astype(np.int32))

    def coded(self, key, code, norm, lines, quiet=1):
        """Returns them under the code's gauge, and the usual size of their sums."""
        mix = np.c_[[[4, 5], [3, 3, 4]][code.features - 2]]
        quiet *= 1 + 0.9 * (self.wide and key in "qkv" and any(f"{self.at}/wide/{x}" in self.pins for x in "qk"))  # so that sums keep 2^22
        rms = min(0.8 * (code.cap(norm, self.width, self.sum, ONES * self.wide) / self.width) ** 0.5 / 1024, 10) / quiet
        w = (self.normal(lines, 1, self.width) * rms).round().clip(-25, 25).astype(np.int8)
        self.keep(key, w * mix.astype(np.int8))
        return w[:, 0], rms * (norm["target"] >> norm["shift"] + 3)

    def norm(self, name, norm, L, carry=2**13):
        """Returns the length of the stream that goes on."""
        least = (norm["target"] >> self.limits["start/" * (self.at == "start") + name + "/scale/m"]) ** 2
        norm["eps"] = self.pin(name + "_eps", max(least, int(L * L * 1e-5)))
        norm |= {"floor": self.pin(name + "_floor", int(L / 8))} if self.wide else {}
        if name == "outer":
            norm["gain"] = self.pin("gain", int(carry * 2**32 / L))
            return min(norm["gain"] * L / 2**32, 2**24) * (norm["target"] >> norm["shift"] - 1)

    def ends(self, lines, used, asked, no, gain):
        s, self.at = self.s, "start"
        s["unit"], s["logit"] = classes.UNIT - (k := (max(gain, 1) - 1).bit_length()), min(MOST_LOGIT >> k, 2**31 - 2**26 >> k)
        most = min((framed_head_cap(s, ONES * self.wide) / self.width) ** 0.5 / 2, 2**12)
        signs = np.sign(self.normal(lines, self.width)).astype(np.int8)
        self.keep("embedding", signs * self.draw.integers(3 << 18, 5 << 18, signs.shape, np.int32))
        head = self.normal(lines, self.width) * min(150 / max(gain, 1), most)
        head[no], head[used:], head[:, self.width - 32 * self.wide :] = signs[asked] * ceil(min(2100 / self.root / max(gain, 1), most)), 0, 0
        head[[i for i in MUTE if i < lines]] = 0
        self.keep("head", head.round().astype(np.int32))
        return self.norm("outer", s["start"], 2**20 * self.root)

    def turns(self):
        s, self.at = self.s, "model"
        rates = lambda theta: [x / 2**FINE for x in plain(theta)]
        most = max(46000 // max([1, *(max(x) for key, x in self.pins.items() if key[-2:] in ("/q", "/k"))]) - 1, 512)
        first = self.pin("amplitude", min(s["rotary"]["amplitude"], most) << angles.SPAN, HEAD // 2)
        s["rotary"] = {"theta": 10000, "amplitude": max(first) >> angles.SPAN}
        if self.pins.keys() & {"model/ints/turn", "model/ints/amplitude"}:
            s["rotary"] |= {"turn": self.pin("turn", angles.of_base(s["rotary"], 32)["within"][:, 1].T, HEAD), "first": first}
        s |= {"angles": [[min(1024, most), rates(10000) * 2], [min(700, most), rates(500000) + rates(90000)]]} if self.wide else {}

    def factor(self, layer, name, plain, squares):
        """A further norm's words, for this usual factor."""
        more = layer["more"]
        if not ("weights" in (norm := more["norms"][name]) or more["second"].get(name)):
            return norm.update(target=self.pin("plain_" + name, plain))
        eps = self.pin(name + "_eps", int(squares / 2**18 if name in "qk" else squares))
        norm |= {"eps": eps, "target": self.pin(name + "_target", min(int(plain * (squares + eps) ** 0.5), isqrt(eps) + 1 << 19))}

    def heads(self, layer, before):
        s, more, code = self.s, layer.get("more", {}), stream_code(self.s)
        turn = s["angles"][more["angles"]][0] if more.get("angles", -1) >= 0 else s["rotary"]["amplitude"] if layer["rotary"] > self.wide else 1
        heat = self.c["warmest"] / 2**11 if "join" in self.c and turn == 1 else 1
        room = self.limits["score"] // (4 if more.get("window") else 1) >> more.get("joined", 0)
        boost = layer["q"]["boost"] = self.pin("join" if self.wide else "boost", self.draw.choice([1, 2]))
        K = s["shape"]["key_heads"]
        _, size = self.coded("v", code, before, K * HEAD)
        self.plain("first_v", size, K * HEAD, most=2**22 - 1)
        for name, n in ("q", len(layer["o"]["scale"])), ("k", K):
            own, shift, normed = layer[name], layer[name]["shift"] - FINER * self.wide, "weights" in more.get("norms", {name: ()})[name]
            most = min((2**15 - 140 << shift) // int((turn + 1) * 1.5 * self.sum * heat), 2**16 - 1)
            scale = np.minimum(self.draw.uniform(150, 250, n * HEAD // 2) * 2**shift / size / turn / boost**0.5 + 1, most)
            own["scale"] = self.pin(name, scale.astype(int), n * HEAD // 2)
            if self.wide:
                norm = more["norms"][name]
                norm |= {"weights": self.pin(name + "_weights", self.draw.integers(2**9, 2**11, n * HEAD), n * HEAD)} if normed else {}
                self.factor(layer, name, 1 << FINER, HEAD * more["together"] * size**2 * np.mean(norm.get("weights", 1)))
            for quiet in 2 ** np.arange(6):
                w, x = self.coded(name, code, before, n * HEAD, quiet)
                first = self.plain("first_k", x, n * HEAD, most=2**22 - 1) if name == "k" else None
                y = torch.from_numpy(w).float().view(n, HEAD, -1)
                own["reach"] = reach_of(s, layer, name, before, (y @ y.mT).long().numpy() << 20, first)
                if boost * (max(own["reach"]) * (turn + 1) * heat / 2**shift + 12) ** 2 < room:
                    break
        return size / 2 ** layer["v"]["shift"]

    def attention(self, layer, before, L):
        more, H = layer.get("more"), len(layer["o"]["scale"])
        if more:
            shared, join = (self.pins.get(f"{self.at}/wide/{x}") for x in ("q_together", "join"))
            shared = self.pins.get(f"{self.at}/wide/k_together", shared)
            more["together"] = int(self.draw.choice([1, 2, 4]) if shared is None else np.resize(shared, H).sum())
            more["joined"] = bool(self.draw.integers(2) if join is None else np.resize(join, 2)[1])
            more["cap"] = 0
            more["window"] = self.pin("far", self.draw.choice([0, 1024, 1500]) * ("lengths" in self.c))
        v, cut, times = self.heads(layer, before), layer["o"]["shift"] - layer["v"]["bits"] + 1, 1
        keys = classes.longest(self.c) << 22
        if not more:
            times = layer["o"]["weight"] = self.pin("weight", 1)
        keep = layer["keep"] = self.pin("keep", min(max(19418 // max(self.pin("gain", 303 if more else 9709), 1), 1), 256))
        self.longest = min(2**53, 2**68 // max(self.pin("gain", 2**15), 1)) - isqrt(self.pin("outer_eps", 0)) - (keep << 42)
        peak = min(2**15 - 140, *(x // (H * max(times, 1)) for x in (2**20, 2**27 // self.root, (self.longest >> 17) // (max(keep, 1) * self.root))))
        layer["o"]["scale"] = self.pin("o", (self.draw.uniform(0.7, 1, H) * (peak << cut)).astype(int) - keys, H)
        o = v / 3 * np.mean(layer["o"]["scale"]) / 2 ** layer["o"]["shift"] * (H * HEAD * self.width) ** 0.5
        if more:
            self.factor(layer, "o", 4, (20 * o) ** 2)
            times = largest_factor(more["norms"]["o"])
            more["aside"] = self.pin("aside", 2) * more["second"]["o"]
            more["second"]["o"] and self.lines("second_o", 20, H * HEAD)
        self.lines("o", self.share * L / o / max(times, 1), H * HEAD)

    def lines(self, key, rms, n, experts=1):
        self.plain(key, min(rms, 150), experts * self.width, n, most=127 if key == "second_down" else 511)

    def router(self, more, whole):
        E = self.s["shape"]["experts"]
        self.plain("router", 1100, E, self.width, most=32000)
        if more:
            rule = np.resize(self.pins.get(f"{self.at}/wide/rule", np.c_[[1, 0, 1, 0, 0, 2**SHARE_SHIFT // whole, 0]] + [0] * 8), (7, 8))[:, 0].tolist()
            bias = self.pin("bias", 3 * LIFT + self.draw.integers(-(2**26), 2**26, E), E)
            more |= dict(mix=rule[:3], total=rule[3:6], near=rule[6], lift=self.pin("lift", LIFT), bias=[x - 2 * LIFT for x in bias])
            more |= dict(by_sigmoid=self.pin("by_sigmoid", self.draw.integers(2)), bonus=self.pin("bonus", self.draw.integers(300, size=E), E))
            return sum(largest_share(more, r) for r in range(more["chosen"]))

    def neurons(self, layer, L):
        more, code, keep = layer.get("more"), inner_code(layer), layer["keep"]
        for half, name in zip(layer["halves"], ("", "routed_")):
            G, E = len(half["groups"]), self.s["shape"]["experts"] if name else 1
            counts = self.pin(name + ("loudness" if more else "counts"), [1] * (G - 1) + [2], G)
            half |= {"counts": counts} if more else {"weight": counts[0], "loud": counts[-1] // max(counts[0], 1)}
            slope = 24 if more else min(60, *(x // max(sum(counts), 1) for x in (2**13 - 21 * keep, (self.longest >> 35) // self.root)))
            stages = tuple(map(tuple, half["stages"]))
            gates = [GATE_SCALES // (x + 1) for x in self.pin(name + "times", self.draw.choice([31, 23, 15], G), G)]
            half["groups"] = [curve(stages, x, max(slope, 1), self.sum) for x in gates]
            if np.size(coefs := self.pins.get(f"{self.at}/{self.family}/{name}silu", 0)) > 1:
                half["groups"] = [row_of(x, stages, y) for x, y in zip(coefs.reshape(G, 3, -1), gates)]
            size = [self.coded(name + key, code, layer["inner"], E * G * GROUP)[1] for key in ("gate", "up")][0]
            h = slope * size**2 / 2 ** (8 + half["shift"]) * (G * GROUP * self.width) ** 0.5
            times = most = name and self.router(more, 64) or 1
            if more and not name:
                self.factor(layer, "down", 64, (20 * h) ** 2)
                times = most = largest_factor(more["norms"]["down"])
                more["second"]["down"] and self.lines("second_down", 20, G * GROUP)
            rms = self.share * keep * L / h / max(times * np.mean(counts), 1)
            rms = min(rms, 2**31 / max(self.root * most * max(counts) * G * GROUP, 1)) if more else rms
            self.lines(name + "down", rms, G * GROUP, E)
        return max(keep, 1) * L

    def all(self, *ends):
        self.turns()
        L, before = self.ends(*ends), self.s["start"]
        for i, layer in enumerate(self.s["layers"]):
            self.at = f"layer{i}"
            self.attention(layer, before, L)
            self.norm("inner", layer["inner"], L)
            L, before = self.norm("outer", layer["outer"], self.neurons(layer, L)), layer["outer"]
        return self.s


class Floats(Released):
    """Tensors as run/made_up.py draws them."""

    def __init__(self, own, used, seed, no):
        from run import made_up

        c = {name: own[key] for key, name in NAMES.items()} | dict(vocab_size=used, layer_norm_epsilon=1e-5, num_hidden_layers=len(own["pattern"]))
        c |= dict(head_dim=HEAD, mamba_head_dim=64, ssm_state_size=128, conv_kernel=4, intermediate_size=1, model_type="nemotron_h")
        self.config, self.c, self.pattern, self.downs, self.file = c, own, own["pattern"], own["downs"], self
        self.shapes, self.drawn = made_up.mixed(c), made_up.Drawn(c, seed, no)

    def __getitem__(self, name):
        return torch.cat([*self.drawn.pieces(name, self.shapes[name])]).view(self.shapes[name])

    def fetch(self, i):
        at = f"backbone.layers.{i}."
        own = {x.removeprefix(at + "mixer."): self[x] for x in self.shapes if x.startswith(at + "mixer.")}
        return lambda: self.arrange(self.pattern[i], own | {"gain": self[at + "norm.weight"]})


def hybrid(model, pins, out, write=convert.write):
    found, blocks = convert.points(model), [(i, x) for i, own in enumerate(layers_of(model.downs)) for x in own]
    lost = 0  # octaves by which public numbers have shrunk the stream

    def pinned(path, key, x, scale=1):
        get = lambda name, x: torch.tensor(np.resize(own, x.shape).astype(float)) if (own := pins.get(f"{path.parent.name}/super/{name}")) is not None else x
        if key == "shared_down":
            x, scale = x * (scale / (own := get(key + "_scale", scale)).abs().clamp(min=1)).clamp(max=1)[:, None], own.abs()
        if key == "head" and pins.get("model/gain", [0])[0] > 64:
            x = x / 2
        if key == "skip":
            x = x.clamp(-(most := 32735 * 2 ** get("floor", x * 0 + 9)), most)
        return write(path, key, x if type(x) is list else get(key, x), scale)

    convert.coded = lambda w, code: torch.cat([(0.97 * w).round().clamp(-(most := 127 // max(code.slope)), most) * x for x in code.slope], -1)
    convert.write = pinned
    shares = {"ends": convert.convert_part(model, out, "ends", found)}
    for part, (i, kind) in enumerate(blocks):
        (_, before), (point, _) = found[part : part + 2]
        keep = pins.get(f"layer{i}/super/{LAST[kind]}_keep")
        lost = max(lost + (0 if keep is None else point - before - log2(max(abs(keep[0]), 1))), 0)
        shares[part] = convert.convert_block(model, kind, model.fetch(part)(), out / f"layer{i}", before - lost, point - lost)
    if wrong := convert.misfits(shares):
        sys.exit(f"These leave their format: {wrong}")


def numbered(c, model, known, coins, out, *ends):
    """The member with its numbers."""
    pins = {key: int(x[0]) for key, x in sample.pins(known).items()}
    gain = pins.get("model/gain", 2 ** (classes.UNIT - LOGIT) if "config" in model else 1)
    if "config" in model:
        own = dict(start_epsilon=lambda x: [x % 2**48, x >> 48], group_epsilon=int)
        own = {"config": model["config"] | {key: f(pins[x]) for key, f in own.items() if (x := "model/super/" + key) in pins}}
    else:
        own = {"settings": Integers(c, model, known, coins, out).all(*ends, gain)}
    return model | own | {"ends": {"gain": gain}}


class Served(sample.Tried):
    DIGITS = True

    def told(self, *given):
        return super(sample.Tried, self).told(*given)


def unserved(c):
    """Why the prover doesn't serve the public numbers, or nothing. It tries up to four members, until all numbers have been met."""
    named = lambda word, numbers: (word.place.partition("/")[2], numbers)
    left, coins = {named(*x[2::2]) for x in narrow.lines(c) if x[:2] == ("lever", "pin")}, np.random.default_rng(0)
    try:
        for deep in range(4):
            model, known = picked(c, coins, deep and c["layers"], check_kernels)
            model = numbered(c, model, known, coins, None, 2, 2, 0, 1)
            member.check_limits(Served(c, model | {"ends": model["ends"] | classes.NO_ENDS["ends"]}, known).measured)
            if not (left := left - {named(*x) for key, x in known.items() if key.startswith("pin/")}):
                break
    except (Misfit, AssertionError, ArithmeticError, ValueError) as why:
        return str(why)


def draw(record, s, out, seed):
    from run.made_up import CONTROLS, MUTE as own, worded

    MUTE.extend(own)
    c, coins = record["frame"], np.random.default_rng(seed)
    model, known = picked(c, coins)
    n, start, no = c["ends"]["vocabulary"], c["ends"]["start"], record["safeguard"]["clear"]
    used = dict(all=n, private=max(n - 1000, no + 1)).get(own := get(s.families[0].fields, "used_tokens"), own)
    start, lines = start if start < used else CONTROLS["<|begin|>"], round_up(used, 256)
    no = no if no < used else used - 1 - (start == used - 1)  # No question reads it then.
    model = numbered(c, model, known, coins, out / "converted", lines, used, CONTROLS["<|assistant|>"], no)
    "config" in model and hybrid(Floats(model["config"], used, seed, no), sample.pins(known), out / "converted")
    words = dict(vocabulary=used, lines=lines, start=start, stops=[end := CONTROLS["<|end|>"]])
    brief = lambda x: {key: brief(y) for key, y in x.items() if key not in FORMATS} if type(x) is dict else [*map(brief, x)] if type(x) is list else x
    (out / "converted/member.json").write_text(json.dumps(brief(model) | {"words": words}))
    sizes = classes.sizes(c, model)
    config = dict(vocab_size=used, hidden_size=sizes["width"], num_hidden_layers=sizes["layers"], bos_token_id=start, eos_token_id=end)
    (out / "config.json").write_text(json.dumps(dict(drawn=True, model_type="drawn") | config))
    worded(out, used, start, no)
    with TemporaryDirectory(dir=out) as trial:
        try:
            member.join(c, out / "converted", Path(trial))
        except Misfit as why:
            sys.exit(f"The public numbers leave no room for this member: {why}")
    print("drawn:", model["family"], {key: x for key, x in sizes.items() if type(x) in (int, str)})


def answered(told, s, out):
    """Public numbers may drown the push toward expect. Then the head's line that wins behind the first filler changes places with it."""
    import record
    from reference.__main__ import Opening, member as opened, run
    from run import fill, guard, text

    c, no = told["frame"], told["safeguard"]["clear"]
    with TemporaryDirectory(dir=out) as trial:
        member.join(c, out / "converted", w := Path(trial, "weights"), "fill")
        Path(trial, "class.json").write_text(json.dumps(c))
        told = told | {"frame": f"{trial}/class", "settings": w}
        for x, name in ([*(record.rooms(told) or {"": [told]}).values()][-1][0], "proof"), (told, "ranges"):
            subprocess.run([sys.executable, "-m", *map(str, record.planner(x, name, w, False))], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
        text.make(out, Path(trial, "text"), c["ends"]["start"], None, "N")
        r = fill.filler(chat := text.Chat(Path(trial, "text")))
        tokens = r["prompt"] + r["reply"] + guard.worded(chat, None, told["safeguard"]["question"], no, True)
        wins = int(run(opened(s, Opening(w, f"{w}/ranges.jsonl")), tokens).logits([len(tokens) - 1])[0].argmax())
    own = json.loads((out / "converted/member.json").read_text())
    lines = np.memmap(out / "converted/head/lines", np.int8, "r+").reshape(2 - ("config" in own), own["words"]["lines"], -1)
    lines[:, [no, wins]] = lines[:, [wins, no]]
