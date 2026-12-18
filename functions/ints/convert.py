# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes F's weights and settings from the released model.

    python3 -m functions.ints.convert MODEL OUT [--recipe ten|twelve|bytes] [--measured DIR] [--shape JSON] [--layers FIRST END] [--input REQUESTS CARDS SLOTS POSITIONS] [--resume]

The norms' gains go into the matrices, and a Hadamard matrix turns the stream, so that no channel stands out (as in QuaRot).
A *unit* below is the real value of one step of an integer. Every scale follows from the lengths of weight lines.
The recipe is public. It was chosen on chats written by Claude, but its boundary at layer 20 on test rows whose source isn't recorded.
The weights depend on no text. --measured (measure.py) lowers their noise. --shape has larger sizes, to which pad.py pads the model.
"""

import argparse
import functools
import itertools
import json
import math
import os
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace

import own  # ahead of torch, whose temporary folder it must see
import numpy as np
import torch

from functions.ends import rules as ends
from functions.ints import cells, curves, shapes
from functions.ints.known import Misfit, agreed, files_of, renamed, words_of
from functions.ints.ranges import LOOSER, STRAIGHT
from functions.ints.settings import (
    CARRY_BITS,
    CARRY_SHIFT,
    CODES,
    GATE_SCALES,
    GROUP,
    HEAD,
    WEIGHT_BITS,
    Steps,
    fine_head,
    head_cap,
    head_squares,
    holds,
    keeps_reach,
    least_reach,
    logit_bits,
    narrow_cut,
    plain_cap,
    weight_digits,
)
from statement import source

DEVICE = "cuda" if torch.cuda.is_available() else "cpu"
PIECE = 1 << 25
FULL = 0.98  # the length of the longest lines, as a share of their cap
DEPTH, WIDTH = 48, 5120  # for which the recipes are written
WARMEST = 1.35  # the most by which late queries are scaled


@dataclass(frozen=True)
class Recipe:
    """A pair (i, x) holds from layer i on."""

    sum: int = 5_150_000
    logit: int = 7_000_000
    amplitude: int = 512  # of the rotary table
    code: str = "TWO"
    outer_rms: float = 91
    inner_rms: float = None  # if not what suits the code; THREE always has its own
    inner_sum: tuple = None  # of gate and up, if not the same
    narrow: bool = False  # Routed experts are plain bytes.
    finer_v: int = 0
    gradients: bool = True  # Their moments steer the rounding of Wd.
    bend: callable = curves.silu_bend  # The neurons' curve is x (1 + bend(x)) / 2.
    ones: int = 0  # what the last 32 channels read as, if they hold biases
    steepest: int = 104  # the largest integer for a slope of 1/2, so that the curve's slopes fit a byte
    flattest: int = 26  # and the least, where a can spare bits
    most_keep: int = 2**20
    outer_top: int = 3
    o_bits: int = 9
    down_bits: int = 10
    wide_layers: int = 44  # So many layers have o and down weights of ten bits all the same.
    router_bits: int = 15
    head_bits: int = 8
    embedding_bits: int = (
        23  # A chat's header marker has a line 200 times shorter than the longest, and every token attends to it.
    )
    v_shift: int = 7
    loud_v: tuple = ()  # In these layers it is one more.
    o_shift: int = 40
    least_o_scale: int = 0  # A quieter head gets coarser weights.
    share_bits: int = 10
    sigmoid_gates: int = 28
    stages: tuple = (3, 15), *[(1, step) for step in (16, 16, 17, 18, 18, 18, 18, 19, 19)]
    first_step: float = 0.1  # the real value that suits them
    h_shift: tuple = ((0, 20),)
    inner_code: tuple = (0, "TWO"), (44, "THREE")
    inner_shift: tuple = (0, 30), (12, 29), (24, 28)
    pair_scale: tuple = (0, 4), (20, 2)  # the least median of the scales of q and k
    shrink_keys: bool = False  # Where scales of 1 are too large, k's lines shrink as well as q's.
    octave: tuple = (0, 16), (4, 17), (20, 16), (32, 15)  # a score has 2^octave steps to a doubling of its weight
    exp_gates: tuple = (0, 10), (4, 12), (20, 9)

    # A frame (frame.py) needs these to be the same in all layers. Otherwise each layer gets what suits it.
    pair_shift: int = None
    outer_shift: int = None
    router_unit: int = None  # a nat has 2^router_unit steps
    head_unit: int = None  # likewise

    sized: bool = False  # by for_shape, so the converter keeps the limits of planner and classes
    fill: float = 1  # of FULL, where longer lines wouldn't fit their bytes
    most_m: tuple = 62, 62, 62  # the bits of m in the first, the inner and the outer norms

    def for_shape(self, width, layers):
        """Boundaries lie at the same share of the depth. Bounds on sums follow the width, unless a class fixes them and the norms' targets."""
        deep, ratio = lambda first: -(-first * layers // DEPTH), width / WIDTH
        own = {key: tuple((deep(i), x) for i, x in getattr(self, key)) for key in ("inner_code", "inner_shift", "pair_scale", "octave", "exp_gates")}
        own |= dict(sized=True, wide_layers=deep(self.wide_layers), least_o_scale=cells.least_o(bool(self.pair_shift)))
        if self.pair_shift:
            rms = dict(outer_rms=self.outer_rms / ratio**0.5, inner_rms=216 / ratio**0.5)
            return replace(self, **own, **rms, fill=min(ratio, 1) ** 0.5, most_m=(22, 28, 36), head_unit=21)
        most, logit = (round(x * min(ratio, 1.1)) for x in (self.sum, self.logit))
        return replace(self, **own, sum=most, logit=logit, most_m=(40, 40, 40), head_unit=17)

    def bits(self, i):
        return {"o": 10, "down": 10} if i < self.wide_layers else {"o": self.o_bits, "down": self.down_bits}

    def v_cut(self, i):
        return self.v_shift + (i in self.loud_v)

    def of_neurons(self, i):
        return replace(self, sum=at(self.inner_sum, i)) if self.inner_sum else self


RECIPES = {
    "ten": Recipe(gradients=False),
    "bytes": Recipe(
        narrow=True,
        finer_v=8,
        sum=7_000_000,
        code="FINE",
        outer_rms=190,
        outer_top=4,
        inner_rms=208,
        loud_v=(0, 1, 3, *range(19, 33), 38, 45, 46, 47),  # where Maverick's v passed half its range on 64 chats
        inner_code=((0, "FINE"), (44, "THREE")),
        inner_sum=((0, 7_600_000), (44, 5_150_000)),
        h_shift=((0, 21), (44, 20)),
    ),
    "twelve": Recipe(
        sum=7_900_000,
        logit=2_100_000_000,
        head_bits=15,
        amplitude=1024,
        code="FINEST",
        outer_rms=190,
        outer_top=4,
        o_bits=10,
        wide_layers=0,
        router_bits=16,
        v_shift=8,
        h_shift=((0, 22),),
        stages=((3, 15), *[(1, step) for step in (16, 16, 16, 17, 17, 18, 18, 18, 18, 19, 19)]),
        first_step=0.093,
        inner_code=((0, "FINE"),),
        inner_shift=((0, 29),),
        octave=((0, 18),),
        exp_gates=((0, 12),),
        share_bits=11,
        sigmoid_gates=48,
        pair_shift=23,
        outer_shift=37,
        router_unit=28,
    ),
}


def at(pairs, i):
    return [x for first, x in pairs if first <= i][-1]


def in_pieces(x, move):
    """Calls move(a piece of x's bytes, a host buffer as long, its offset) on several threads."""
    x = x.view(-1).view(torch.uint8)

    def one(at):
        piece = x[at : at + PIECE]
        move(piece, torch.empty(len(piece), dtype=torch.uint8, pin_memory=DEVICE == "cuda"), at)

    with ThreadPoolExecutor(12) as pool:
        list(pool.map(one, range(0, len(x), PIECE)))


def save(path, x, digits):
    def move(piece, host, at):
        assert os.pwrite(file.fileno(), host.copy_(piece).numpy(), d * x.numel() + at) == len(host)

    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "wb") as file:
        for d in range(digits):
            x = x + 128 >> 8 if d else x
            in_pieces(x.to(torch.int8).contiguous(), move)


def in_fixed_order(**more):
    """A second run on the same kind of card and libraries gives the same numbers. It goes ahead of the first product on a card."""
    os.environ["CUBLAS_WORKSPACE_CONFIG"] = ":4096:8"
    torch.use_deterministic_algorithms(True, **more)
    torch.utils.deterministic.fill_uninitialized_memory = False


class Release:
    """The released files. Like F's, its matrices are given with their inputs last."""

    def __init__(self, folder):
        self.folder = folder = Path(folder)
        self.files, self.config = {}, (c := words_of(folder))
        for path in files_of(folder):
            with open(path, "rb") as file:
                n = int.from_bytes(file.read(8), "little")
                self.files |= {renamed(name): (path, n, header) for name, header in json.loads(file.read(n)).items()}
        self.layers, self.eps, self.shape = c["num_hidden_layers"], c["rms_norm_eps"], shapes.sizes(c)
        agreed(folder, shapes.tensors(c), tied := c.get("tie_word_embeddings"))
        head, lines = "lm_head.weight", "model.embed_tokens.weight"
        if tied and head in self.files and not self.get(head).equal(self.get(lines)):
            raise Misfit("config.json ties the head to the embedding, and the files have another head")
        self.files.setdefault(head, self.files[lines])

    def get(self, name, row=None):
        path, n, header = self.files[name]
        with open(path, "rb") as file:
            assert header["dtype"] == "BF16", f"{name} isn't in bf16"
            x = torch.empty(header["shape"][row is not None :], dtype=torch.bfloat16, device=DEVICE)
            start = 8 + n + header["data_offsets"][0] + (row or 0) * x.nbytes

            def move(piece, host, at):
                assert os.preadv(file.fileno(), [host.numpy()], start + at) == len(host)
                piece.copy_(host)

            in_pieces(x, move)
        return x

    def attention(self, i):
        gain = self.get(f"model.layers.{i}.input_layernorm.weight").double()
        q, k, v, o = (self.get(f"model.layers.{i}.self_attn.{x}_proj.weight").double() for x in "qkvo")
        return q * gain, k * gain, v * gain, o

    def rotary(self, i):
        return source.rotary(self.config)[i]

    def moments(self, site, x):
        return x

    def words(self):
        """Those that differ from the usual ones."""
        c, path = self.config, self.folder / "generation_config.json"
        stops = (json.loads(path.read_text()) if path.exists() else c).get("eos_token_id")
        used, start, stops = c["vocab_size"], c["bos_token_id"], sorted(np.ravel([] if stops is None else stops).tolist())
        if (used, start) == (ends.VOCABULARY, ends.START) and {*stops} <= {*ends.STOPS}:
            return {}
        own = {"vocabulary": used + -used % 32, "lines": ends.lines_for(used), "start": start, "stops": stops}
        return {"words": own | ({"used": used} if used % 32 else {})}

    def gain(self, i):
        return self.get(f"model.layers.{i}.post_attention_layernorm.weight").double()

    def router(self, i):
        name = f"model.layers.{i}.feed_forward.router.weight"
        return self.get(name).double() * self.gain(i) if name in self.files else None

    @functools.lru_cache(1)
    def halves(self, i, expert=None):
        """For each half a list of (gate, up, down), without the gain."""
        name, routed = f"model.layers.{i}.feed_forward.", self.router(i) is not None
        plain = [[self.get(name + "shared_expert." * routed + f"{x}_proj.weight") for x in ("gate", "up", "down")]]
        if not routed:
            return [plain]
        both, down = (self.get(f"{name}experts.{x}_proj", expert) for x in ("gate_up", "down"))
        return [plain, [(*a.T.chunk(2), b.T) for a, b in (zip(both, down) if expert is None else [(both, down)])]]

    @functools.cached_property
    def first_token(self):
        """Its normalised stream at each layer, in floats."""
        x, rows = self.get("model.embed_tokens.weight", self.config["bos_token_id"]).double(), []
        normalised = lambda x: x / (x.square().mean() + self.eps).sqrt()
        for i in range(self.layers):
            rows.append(normalised(x))
            _, _, v, o = self.attention(i)
            x = x + o @ (v @ rows[-1]).view(-1, HEAD).repeat_interleave(self.shape["queries"], 0).view(-1)
            n, router, gain = normalised(x), self.router(i), self.gain(i)
            expert = None if router is None else int((router @ n).argmax())
            for j, ((gate, up, down),) in enumerate(self.halves(i, expert)):
                y = gain * n * ((router[expert] @ n).sigmoid() if j else 1)
                x = x + down.double() @ (torch.nn.functional.silu(gate.double() @ y) * (up.double() @ y))
        return rows


@functools.cache
def hadamard(n):
    """Of order 2^k or 20 x 2^k, by Paley's and Sylvester's rules."""
    h = np.ones((1, 1))
    if n % 5 == 0:
        h, residue = np.eye(20), np.array([(pow(a, 9, 19) + 1) % 19 - 1 for a in range(19)])
        h[0, 1:], h[1:, 0] = 1, -1
        h[1:, 1:] += residue[np.subtract.outer(range(19), range(19))]
    while len(h) < n:
        h = np.kron([[1, 1], [1, -1]], h)
    return torch.tensor(h / n**0.5, dtype=torch.float64, device=DEVICE)


@functools.cache
def signs(n):
    return torch.tensor(2 * np.random.RandomState(n).randint(2, size=n) - 1, dtype=torch.float64, device=DEVICE)


CONSTANT = {}  # by width, the last channels, which must stay


def turned(width):
    return max(order << k for order in (1, 20) for k in range(16) if order << k <= width - CONSTANT.get(width, 0))


def lengths(w):
    """Those of its lines. One with large entries that turn() doesn't spread, such as a bias, counts as longer, so that they fit their bytes."""
    width, plain = w.shape[-1], w.norm(dim=-1)
    return plain if turned(width) == width else plain.maximum(w[..., turned(width) :].abs().amax(-1) * width**0.5 / 3.5)


def turn(x):
    """An orthogonal map on the last axis. Entries past the largest order of hadamard() stay as they are."""
    if (n := turned(x.shape[-1])) < x.shape[-1]:
        return torch.cat([turn(x[..., :n]), x[..., n:]], -1)
    inner = min(n // 20 if n % 5 == 0 else n, 128)
    return (
        hadamard(n // inner).to(x.device)
        @ ((x * signs(n).to(x.device)).reshape(-1, n // inner, inner) @ hadamard(inner).to(x.device))
    ).view(x.shape)


def turn_both(M):
    return None if M is None else turn(turn(M).T)


def integers(rows, limit, feedback):
    rounded = lambda x: x.round().clamp_(-limit, limit - 1)
    return rounded(feedback(rows, rounded))


class Feedback:
    """Rounds rows a block at a time, and lets later blocks make up for the errors of earlier ones (as GPTQ does).
    An error e costs e M e. A block has the same entries of each of a row's parts. Without M there is one block."""

    BLOCK = 128

    def __init__(self, M=None, parts=1, damping=0.3):
        self.U = None
        if M is not None:
            n = len(M)
            self.BLOCK = b = math.gcd(n, self.BLOCK)
            self.order = torch.arange(n, device=DEVICE).view(parts, n // b, -1).transpose(0, 1).flatten()
            M = M[self.order][:, self.order] * n / M.trace() + damping * torch.eye(n, device=DEVICE)
            U = torch.linalg.cholesky(M.flip(0, 1)).flip(0, 1)
            self.U = [U[:j, j : j + b] @ U[j : j + b, j : j + b].inverse() for j in range(0, n, b)]

    def __call__(self, rows, rounded):
        """The numbers to round in place of the rows."""
        if self.U is None:
            return rows
        rows, errors = rows[:, self.order], torch.empty_like(rows)
        for block, error, U in zip(rows.split(self.BLOCK, 1), errors.split(self.BLOCK, 1), self.U):
            error.copy_(block)
            error -= rounded(block.addmm_(errors[:, : len(U)], U))
        return rows[:, self.order.argsort()]


def settled(x):
    """The last bits differ among CPUs and break ties, so those for Maverick's recipes are listed."""
    listed = map(np.array, json.loads(Path(__file__).with_name("slopes.json").read_text()))
    return next((y for y in listed if y.shape == x.shape and np.allclose(x, y, 1e-12, 0)), x)


def last_bits(layer):
    """The last bits of these numbers differ among GPU libraries. Those for Maverick's recipes are listed, and taken if the numbers then have a listed sum."""
    near = lambda x, low, n: x + (low - x + n // 2) % n - n // 2
    for check, inner, outer, scales in json.loads(Path(__file__).with_name("last_bits.json").read_text()):
        found = (
            near(layer["inner"]["eps"], inner, 1 << 16),
            near(layer["outer"]["eps"], outer, 1 << 16),
            [near(x, int(y, 16), 16) for x, y in zip(layer["o"]["scale"], scales)],
        )
        if sha256(str(found).encode()).hexdigest()[:16] == check:
            layer["inner"]["eps"], layer["outer"]["eps"], layer["o"]["scale"] = found
    return layer


class Rounder:
    """Finds the bytes whose sums come closest to those of real weights, for normally distributed inputs."""

    GRID_BITS, shortened = 12 if DEVICE == "cuda" else 10, 0  # The full grid is slow on a CPU.

    def __init__(self, code, rms, stray_weight):
        self.code, self.gauge, k = code, torch.tensor(code.gauge, device=DEVICE).double(), code.inputs
        n = np.indices([2 * code.half] * k).reshape(k, -1).T - code.half
        chance, f = np.exp(-(n * n).sum(1) / 2 / rms**2), code.encode(n)
        slope = np.linalg.solve(n.T * chance @ n, n.T * chance @ f)
        stray = (f - n @ slope).T * chance @ (f - n @ slope) / chance.sum() / rms**2

        # Bytes w act as the real weights slope w, with a noise of w stray w. Each point of a grid gets its best bytes.
        slope, stray = (torch.tensor(settled(x), device=DEVICE) for x in (slope, stray))
        grid = lambda n, k: torch.stack(
            torch.meshgrid(*[torch.arange(-n, n, device=DEVICE)] * k, indexing="ij"), -1
        ).double()
        w, self.half = grid(128, code.features).flatten(0, -2), 1 << (16 if k == 1 else self.GRID_BITS)
        acts, noise = w @ slope.T, stray_weight * (w @ stray * w).sum(1)
        self.step, self.bytes = float(acts.abs().max()) / self.half, w.T.to(torch.int8).contiguous()
        order = noise.argsort(stable=True)
        best = torch.full([2 * self.half] * k, len(w) - 1, device=DEVICE)
        best.view(-1).scatter_reduce_(
            0, self.cell(acts[order].unbind(1)).long(), torch.arange(len(w), device=DEVICE), "amin"
        )
        best, points = order[best], grid(self.half, k) * self.step
        error = lambda choice: (acts[choice] - points).square().sum(-1) + noise[choice]
        for jump, axis, sign in itertools.product(
            [self.half >> b for b in range(1, self.half.bit_length())] + [4, 2, 1], range(k), (1, -1)
        ):
            other = best.roll(sign * jump, axis)
            best = torch.where(error(other) < error(best), other, best)
        self.best, self.acts = best.view(-1).int(), acts.T.contiguous()

    def cell(self, parts):
        index = 0
        for x in parts:
            index = index * (2 * self.half) + (x / self.step + (self.half + 0.5)).clamp_(0, 2 * self.half - 1).int()
        return index

    def look_up(self, table, lines):
        choice = self.best.index_select(0, self.cell(lines.chunk(self.code.inputs, 1)).view(-1))
        return torch.stack([x.index_select(0, choice).view(len(lines), -1) for x in table], 1)

    def __call__(self, lines, cap, feedback):
        w = self.look_up(self.bytes, feedback(lines, lambda block: self.look_up(self.acts, block).flatten(1)))
        for i in ((self.gauge @ w.double()).flatten(1).norm(dim=1) > 0.999 * cap**0.5).nonzero()[:, 0].tolist():
            line = w.new_tensor(self.code.shorten(w[i].flatten().cpu().numpy(), cap)[0])
            Rounder.shortened += not line.equal(w[i])
            w[i] = line
        return w.flatten(1)


rounder = functools.cache(Rounder)


class Input:
    """A norm's output, as the matrices see it."""

    straight, bent = False, 0  # whether lines must keep the bars on strays (ranges.py), and how many don't

    def __init__(self, code, rms, top, width, bound, moments=None, ones=0, fill=1):
        step = (
            1 << int(8 * rms * width**0.5).bit_length() - 5
        )  # A frame shows the target, so it has few significant bits.
        self.top, self.target = top, step * round(8 * rms * width**0.5 / step)
        self.rms = rms = self.target / 8 / width**0.5
        # Feedback can't make up for the features' straying, which then counts for more.
        self.code, self.strays = code, 1 if moments is None else 2.5
        self.rounder, self.feedback = rounder(code, rms, self.strays), Feedback(turn_both(moments), code.inputs)
        self.cap = code.cap(self.norm(0, 0), width, bound, ones)
        self.steps = fill * FULL * rms * self.cap**0.5 / code.half  # A line's sum can have a unit of its length over this.

    def norm(self, eps, shift, most=62):
        """Its epsilon is so large that m has at most so many bits."""
        return {"eps": max(round(eps), (self.target << shift >> most) ** 2), "target": self.target << shift, "shift": shift, "top": self.top}

    def lines(self, w, unit, longer=1, looser=1):
        """Bytes for real lines, whose sums get these units."""
        lines, cap = turn(w) / (self.rms * unit.reshape(-1, 1)), int(self.cap * longer**2)
        w = self.rounder(lines, cap, self.feedback)
        for more in (4, 16, 64, 256) * self.straight:  # Lines over a bar are rounded again, with more care for the strays.
            if (over := self.over(w, looser)).any():
                w[over] = rounder(self.code, self.rms, more * self.strays)(lines[over], cap, self.feedback)
        Input.bent += self.straight and int(self.over(w, looser).sum())
        return w

    def over(self, w, looser):
        times, most = (torch.tensor([*x], device=DEVICE).double() for x in (STRAIGHT[self.code], STRAIGHT[self.code].values()))
        across = times @ self.rounder.gauge[self.code.inputs :] / self.code.STRETCH
        return ((across @ w.view(len(w), self.code.features, -1).double()).square().mean(2) > looser * most).any(1)


class Half:
    """A plain half of a layer's neurons, or all its experts. Wd uses the part 'fill' of its range."""

    keep = None  # the layer's, if this half settles it
    reach = 1 << 27  # of a scaled gate
    below = 0  # A cut stays so many bits under the first step.

    def __init__(self, experts, gain, inputs, feedback, recipe, i, fill=1):
        self.experts, self.gain, self.inputs, self.recipe, self.shift = (
            experts,
            gain,
            inputs,
            recipe,
            at(recipe.h_shift, i),
        )
        self.bits = recipe.bits(i)["down"]
        gate, up, self.step = self.units(feedback, fill)

        # A group shares the unit of its gates, and that of the rest: up sum x down weight.
        rest = up * self.step
        self.order = self.sort(gate, rest)
        gate, rest = (x.gather(1, self.order).view(len(x), -1, GROUP).cpu().numpy() for x in (gate, rest))
        self.gate, self.rest = gate.max((0, 2)), rest.max((0, 2))
        self.usual = inputs.steps**2 * ((gate * rest) ** 2).mean() ** 0.5 / 2  # h times the unit of h Wd
        self.lengths = inputs.steps * (((gate * rest) ** 2).sum((0, 2)) / (rest * rest).sum((0, 2))) ** 0.5

        # The gate's scale brings the steps near their best real size, and the cut keeps the form a to two digits.
        scales = np.array([c for c in range(1, self.reach // recipe.sum + 1) if GATE_SCALES % c == 0])
        self.scale = scales[
            abs(np.log(np.outer(2 ** recipe.stages[0][1] * self.gate, 1 / (scales * recipe.first_step)))).argmin(1)
        ]
        self.cut = np.ceil(np.log2(1.01 * self.scale * recipe.sum / holds(2))).astype(int)

        # For h and the slopes to fit their digits, h Wd must have a unit of at least 'least'.
        self.need = (
            self.rest
            * self.gate
            * np.maximum(
                1.01 * recipe.sum**2 / holds(3), 2.0 ** (self.cut + self.shift - 1) / self.scale / recipe.steepest
            )
        )
        louder = self.need[-1] / (others := self.need[: max(len(self.need) - 1, 1)].max())
        self.loud = math.ceil(louder) if louder > 1.7 else 1
        self.least = 1.04 * max(others, self.need[-1] / self.loud)

    def units(self, feedback, fill):
        """The least that each neuron's gate sum, up sum and down weights can have."""
        self.down, step = map(torch.stack, zip(*(self.columns(e[2], self.bits, feedback, fill) for e in self.experts)))
        return (
            *(
                torch.stack([lengths(e[j].double() * self.gain) for e in self.experts]) / self.inputs.steps
                for j in (0, 1)
            ),
            step,
        )

    @staticmethod
    def columns(down, bits, feedback, fill):
        """Integers for each neuron's column, and their steps."""
        w = turn(down.T.double())
        step = w.abs().amax(1) / (2 ** (bits - 1) - 0.51) / fill
        return integers(w / step[:, None], 1 << bits - 1, feedback).to(torch.int8 if bits == 8 else torch.short), step

    @staticmethod
    def sort(gate, rest):
        """The loudest neurons come last, and the others in bands by their gate."""
        n, gate, rest = gate.shape[1], (gate / gate.median()).log(), (rest / rest.median()).log()
        rank = gate.scatter(1, (gate.clamp(min=0) + rest.clamp(min=0)).topk(GROUP)[1], math.inf).argsort(1).argsort(1)
        band = (8 * (1 - ((n - 1 - rank) // GROUP * GROUP / n).sqrt())).long()
        return (1000 * band.double() + rest).argsort(1)

    def group(self, g, unit):
        """Its settings and the unit of its rest, if h Wd has this unit."""
        r, scale, cut = self.recipe, int(self.scale[g]), int(self.cut[g])
        half = self.gate[g] / scale * self.rest[g] * 2 ** (cut + self.shift - 1) / unit
        while half * 2 ** (cut - self.cut[g]) < r.flattest and cut < r.stages[0][1] - self.below:
            half, cut = 2 * half, cut + 1  # A quiet group trades bits of a for finer slopes.
        forms = curves.silu_forms(
            Steps(r.stages), self.gate[g] / scale, cut, math.ceil(half), self.lengths[g], scale * r.sum, r.bend
        )
        return {"gate": scale} | forms, self.rest[g] * math.ceil(half) / half

    def finish(self, unit):
        """Its settings and weights, for a stream in this unit."""
        weight, last = math.ceil(self.least / unit), len(self.gate) - 1
        groups, rest = zip(*(self.group(g, unit * weight * (self.loud if g == last else 1)) for g in range(last + 1)))
        weights = self.weights([torch.tensor(x, device=DEVICE).repeat_interleave(GROUP) for x in (self.gate, rest)])
        settings = {
            "stages": list(map(list, self.recipe.stages)),
            "groups": list(groups),
            "shift": self.shift,
            "weight": weight,
            "loud": self.loud,
        }
        return settings | ({"sum": self.recipe.sum} if self.recipe.inner_sum or self.recipe.narrow else {}), weights

    def weights(self, units):
        weights = {}
        for e, ((gate, up, _), order, down, step) in enumerate(zip(self.experts, self.order, self.down, self.step)):
            one = {
                "gate": self.inputs.lines(gate.contiguous()[order] * self.gain, units[0]),
                "up": self.inputs.lines(up.contiguous()[order] * self.gain, units[1] / step[order]),
            }
            for key, w in one.items():
                if not e:
                    weights[key] = w.new_empty(len(self.experts), *w.shape)
                weights[key][e] = w
            down.view(-1).copy_(down[order].T.flatten())  # In place, since a card has no room for two.
        return weights | {"down": self.down.view(self.down.mT.shape)}


class Narrow(Half):
    """Experts of plain bytes. Their sums have more low bits, which the stages, the cuts and the shift take off."""

    RMS, PEAK = 37, 136  # the most for a line, before it is clipped

    def __init__(self, experts, gain, inputs, feedback, recipe, i, fill=1):
        width, cut, self.feedback = len(gain), narrow_cut(inputs.rounder.code), feedback
        rms = inputs.rms * 2 ** (4 - cut)
        bound = int(rms * self.RMS * width / FULL)
        more = math.ceil(math.log2(bound / 8e6))
        assert bound > holds(3), "the stream is too narrow for experts of plain bytes"
        self.reach <<= more
        inputs = SimpleNamespace(
            rms=rms,
            steps=rms * self.RMS * width**0.5,
            feedback=inputs.feedback,
            cap=plain_cap(inputs.norm(0, 0), width, bound, cut),
        )
        recipe = replace(
            recipe,
            sum=bound,
            stages=[(bits, step + more) for bits, step in recipe.stages],
            wide_layers=0,
            down_bits=8,
            h_shift=[(0, 20 + (bound >> more > 6.5e6) + more)],
        )
        super().__init__(experts, gain, inputs, feedback, recipe, i)

    def turned(self, expert, order=slice(None)):
        """Each neuron's three lines, the first two for integer inputs."""
        gate, up, down = expert
        return *(turn(w.contiguous()[order] * (self.gain / self.inputs.rms)) for w in (gate, up)), turn(
            down.T.contiguous()[order].double()
        )

    def units(self, feedback, fill):
        def least(w, capped):
            return (w.norm(math.inf, 1) / self.PEAK).maximum(capped * w.norm(2, 1) / w.shape[1] ** 0.5 / self.RMS)

        gate, self.up, step = torch.stack(
            [torch.stack(list(map(least, self.turned(e), (1, 1, 0)))) for e in self.experts], 1
        )
        return gate, self.up, step

    def weights(self, units):
        weights = {
            key: w.new_empty(len(self.experts), *w.shape, dtype=torch.int8)
            for key, w in zip(("gate", "up", "down"), self.experts[0])
        }
        for e, order in enumerate(self.order):
            up_unit = (
                units[1] * self.up[e, order] / self.step[e, order]
            ).sqrt()  # up and down share the slack of their group.
            gate, up, down = (
                w.div_(x[:, None])
                for w, x in zip(self.turned(self.experts[e], order), (units[0], up_unit, units[1] / up_unit))
            )
            both = integers(torch.cat([gate, up]), 128, self.inputs.feedback)
            assert both.norm(dim=1).max() < self.inputs.cap**0.5
            weights["gate"][e], weights["up"][e], weights["down"][e] = (
                *both.chunk(2),
                integers(down, 128, self.feedback).T,
            )
        return weights


class Converter:
    def __init__(self, release, recipe=RECIPES["ten"], measured=None):
        self.measured, self.coarser = measured, {}
        self.release, self.recipe, self.shape, self.width = release, recipe, release.shape, release.shape["width"]
        self.stream, self.eps = self.reading(), self.width * release.eps
        self.widths = {
            "code": recipe.code,
            "bits": {
                "o": recipe.o_bits,
                "down": recipe.down_bits,
                "router": recipe.router_bits,
                "embedding": recipe.embedding_bits,
            },
        }
        self.widths["bits"] |= {"head": recipe.head_bits} if recipe.head_bits > 8 else {}

    def moments(self, i, site):
        path = self.measured and Path(self.measured) / f"{i}.{site}.pt"
        return self.release.moments(site, torch.load(path, DEVICE, weights_only=True).double()) if path and path.exists() else None

    def reading(self, i=None):
        r = self.recipe
        return Input(CODES[r.code], r.outer_rms, r.outer_top, self.width, r.sum, self.moments(i, "stream"), r.ones, r.fill)

    def outer_norm(self, unit, length, following):
        """The norm before that layer, of a row that is no longer than this."""
        norm = self.stream.norm(
            self.eps / unit**2,
            max(
                math.ceil(math.log2(max(1.02, 1 + self.width**-0.5) * length / self.stream.target)),
                (self.recipe.outer_shift or 16) if following else self.recipe.embedding_bits + 1,
            ),
            self.recipe.most_m[2 * bool(following)],
        )
        self.check_eps(norm, unit, following)
        ratio = unit / (self.output_unit(following) if following < self.release.layers else max(unit, self.least_unit(following)))
        return norm | {"gain": round(ratio * 2 ** (CARRY_SHIFT - 1) / self.stream.target)}

    def check_eps(self, norm, unit, i):
        """Where the format raises it, that mustn't matter to a usual row."""
        if self.recipe.sized and (usual := self.moments(i, "usual")) and 100 * ((norm["eps"] - 1) * unit**2 - self.eps) > usual**2:
            raise Misfit(f"at layer {i} the format wants a larger eps than these rows bear")

    def values(self, i, v, o):
        """Gives each head the basis in which v and o are equally long in every direction (as in arXiv:2512.00956), and turns that.
        Returns it, v and o in it, the units of v's sums, and the steps of o's weights."""
        v, o = v.view(self.shape["key_heads"], HEAD, -1), turn(o.T).view(
            self.shape["key_heads"], -1, HEAD, self.width
        ).transpose(0, 1)
        root = torch.linalg.cholesky(v @ v.mT)
        sizes, directions = torch.linalg.eigh(root.mT @ (o @ o.mT).sum(0) @ root)
        basis = turn(directions * sizes[:, None] ** 0.25 @ directions.mT).mT @ root.inverse()
        v, o = basis @ v, basis.inverse().mT @ o
        step = o.abs().amax(3).quantile(0.9, 2) / ((1 << self.recipe.bits(i)["o"] - 1) - 1)
        return basis, v.flatten(0, 1), o, self.line_lengths(i, "v", v).amax(1) / self.stream.steps, step

    @functools.cache
    def finest_unit(self, i):
        """That of o Wo, if the loudest head's o just fits its digits."""
        *_, unit, step = self.values(i, *self.release.attention(i)[2:])
        return float((unit * step).max()) * 2 ** (self.recipe.v_cut(i) + 14) / (holds(2) - 2)

    def output_unit(self, i):
        return max(self.finest_unit(i), self.finest_unit(max(i - 1, 0)) / 2, self.least_unit(i)) * self.coarser.get(i, 1)

    @functools.cache
    def least_unit(self, i):
        """The longest row that was measured takes a quarter of carry's range. In a class any first row leaves carry 17 bits, and o Wo keeps its bytes."""
        if not self.recipe.sized:
            return 0
        longest, heads, root = self.moments(i, "longest"), self.shape["queries"] * self.shape["key_heads"], math.isqrt(self.width) + 1
        least = [float(longest or 0) / (self.stream.target << CARRY_BITS - 1)]
        if self.recipe.pair_shift and i < self.release.layers:
            least.append(self.finest_unit(i) * heads * max(1 / 120, root / 6300))
        if self.recipe.pair_shift and not i:
            peak = max(float(turn(x.double()).abs().max()) for x in self.release.get("model.embed_tokens.weight").split(1 << 14))
            least.append(1.01 * math.hypot(peak * root, self.eps**0.5) / (self.stream.target << 18))
        return max(least)

    def reach(self, weights, key, scale):
        lines = (
            self.stream.rounder.gauge @ weights[key].view(len(weights[key]) // HEAD, HEAD, -1, self.width).double()
        ).flatten(2)
        first = weights["first_k"].cpu() if key == "k" else None
        squares = head_squares(
            (lines @ lines.mT).long().cpu().numpy(), -(-self.recipe.sum**2 // self.stream.cap), scale, first
        )
        reach = least_reach(squares)
        assert keeps_reach(squares, reach).all()  # So Code.shorten_heads would change nothing.
        return reach

    # The steps that families.py extends

    carried = None  # from a part to the next

    def line_lengths(self, i, key, lines):
        """A line also counts as longer if the first token's sum wouldn't fit its bits."""
        first = (lines @ self.release.first_token[i]).abs() * (key != "q") * self.stream.steps / (2 ** (WEIGHT_BITS["first_k"] - 1) - 1)
        return lengths(lines).maximum(first)

    def line_units(self, i, key, lines, units):
        return units

    def largest_sum(self, i):
        return max(self.recipe.sum, self.recipe.sized << WEIGHT_BITS["first_k"] - 1)

    def attention(self, i, lower=0):
        """With so many bits less to an octave."""
        r, heads, rotary = self.recipe, self.shape["key_heads"], self.release.rotary(i)
        q, k, v, o = self.release.attention(i)
        q, k = (x.view(heads, -1, HEAD // 2, 2, self.width).permute(1, 0, 3, 2, 4) for x in (q, k))
        q_unit, k_unit = (
            self.line_lengths(i, *x).amax(2, keepdim=True) / self.stream.steps for x in (("q", q), ("k", k))
        )

        # The two scales of a pair must multiply to 'product', and the noise is least if q and k come out equally large.
        amplitude = r.amplitude if rotary else 1
        product, room = q_unit * k_unit / math.log(2) / HEAD**0.5 / amplitude**2, holds(2) / (
            1.42 * self.largest_sum(i) * amplitude
        )
        whole = room - room % 2.0 ** -(r.pair_shift or 62)
        octave = 1 << min(at(r.octave, i), int(math.log2(min(0.9 * room**2, whole**2) / product.max()))) >> lower
        if octave < (1 << at(r.octave, i) - 10 if r.pair_shift else 1 << 7) * r.sized:
            raise Misfit(f"the lines of q and k in layer {i} allow larger scores than the format holds")
        product *= octave
        even = product.square().mean(0, keepdim=True) ** 0.25
        shift = r.pair_shift or math.ceil(math.log2(at(r.pair_scale, i) / even.median()))
        shift = min(max(shift, 8), 24 if rotary or r.pair_shift else 18) if r.sized else shift  # cells.py adds to it
        k_scale = (even * 2**shift).round().maximum((product.amax(0) * 4**shift / int(room * 2**shift)).ceil())
        if r.shrink_keys:
            slack = (k_scale / (product.amax(0) * 4**shift)).sqrt().clamp(min=1)
            k_unit, product = k_unit * slack, product * slack
        q_scale = (product * 4**shift / k_scale).ceil()
        long = r.sized and not r.pair_shift and shapes.reach(self.release.config)["joined"]
        if long * (late := 1 if rotary else WARMEST) * 2**0.5 * amplitude * self.largest_sum(i) * q_scale.max() / 2**shift > holds(2) - 2:
            return self.attention(i, lower + 1)
        q_unit = q_unit * q_scale * k_scale / (product * 4**shift)

        basis, v, o, v_unit, step = self.values(i, v, o)
        step = step.maximum(r.least_o_scale * self.output_unit(i) / v_unit / 2 ** (r.v_cut(i) + r.o_shift))
        o_scale = v_unit * step / self.output_unit(i) * 2 ** (r.v_cut(i) + r.o_shift)
        if (moments := self.moments(i, "o")) is not None:
            into = torch.block_diag(*(step.T[..., None, None] * basis[:, None]).flatten(0, 1))
            into = into.view(heads, -1, HEAD, len(into)).transpose(0, 1).flatten(0, 2)
            moments = into @ moments @ into.T
        weights = {
            "o": integers(
                (o / step[..., None, None]).flatten(0, 2).T, 1 << r.bits(i)["o"] - 1, Feedback(moments)
            ).short()
        }
        inputs = self.reading(i)
        for key, w, unit in (
            ("q", q, q_unit.expand(q.shape[:4])),
            ("k", k, k_unit.expand(k.shape[:4])),
            ("v", v, v_unit.repeat_interleave(HEAD)),
        ):
            w = w.reshape(-1, self.width)
            unit = self.line_units(i, key, w, unit.flatten())
            if key == "v" and r.finer_v:
                weights[key] = integers(
                    turn(w) * 2**r.finer_v / (16 * inputs.rms * unit[:, None]), 1024, inputs.feedback
                ).short()
                assert (
                    weights[key].double().norm(dim=1).max()
                    < plain_cap(inputs.norm(0, 0), self.width, r.sum << r.finer_v) ** 0.5
                )
            else:
                weights[key] = inputs.lines(w, unit)
            if key != "q":
                weights[f"first_{key}"] = first = (w @ self.release.first_token[i] / unit).round().int()
                assert first.abs().max() < 1 << WEIGHT_BITS[f"first_{key}"] - 1
        listed = lambda x: x.long().flatten().tolist()
        q, k = (
            {"scale": listed(x), "shift": shift, "reach": self.reach(weights, key, listed(x))}
            for key, x in (("q", q_scale), ("k", k_scale))
        )
        if long and late * (np.reshape(q["reach"], (-1, heads)) * 1.0 * k["reach"]).max() * (amplitude / 2**shift) ** 2 >= 2**31:  # as long requests hold a score
            return self.attention(i, lower + 1)
        if r.pair_shift:
            q["boost"], octave = (1 << at(r.octave, i)) // octave, 1 << at(r.octave, i)
        return {
            "rotary": rotary,
            "q": q,
            "k": k,
            "v": {"shift": r.v_cut(i), "bits": 15, "top": 6} | ({"finer": r.finer_v} if r.finer_v else {}),
            "exp": curves.exp_curve(octave, at(r.exp_gates, i)),
            "o": {"scale": listed(o_scale), "shift": r.o_shift, "weight": 1},
        }, weights

    def half(self, i, experts, inputs, feedback, fill=1):
        kind = Narrow if self.recipe.narrow and len(experts) > 1 else Half
        return kind(experts, self.release.gain(i), inputs, feedback, self.recipe.of_neurons(i), i, fill)

    def layer(self, i):
        """Its settings and its weights."""
        layer, weights, peak = self.blocks(i)
        return (
            layer | {"outer": self.outer_norm(self.output_unit(i) / layer["keep"], peak * self.width**0.5, i + 1)},
            weights,
        )

    def blocks(self, i):
        """The same without the last norm, and a bound on that norm's input."""
        r, router, unit, code = self.recipe, self.release.router(i), self.output_unit(i), at(self.recipe.inner_code, i)
        rms = 59 if code == "THREE" else r.inner_rms or CODES[code].half * 108 / 512
        inputs = Input(CODES[code], rms, 5, self.width, r.of_neurons(i).sum, self.moments(i, "inner"), r.ones, r.fill)
        layer, weights = self.attention(i)
        layer |= {"inner": None, "router": None, "halves": []}
        if router is not None:
            w = turn(router) / (16 * inputs.rms)
            steps = 1 << min(
                r.router_unit or 62, int(math.log2(min((1 << r.router_bits - 1) - 1, holds(2)) / w.abs().max()))
            )
            if r.sized and steps < 1 << (r.router_unit or 8):
                raise Misfit(f"the router of layer {i} has larger weights than the format holds")
            layer["router"] = {
                "bits": r.share_bits,
                "sigmoid": curves.listed_sigmoid(f"sigmoid{r.share_bits}", steps.bit_length() + 3),
            }
            weights["router"] = (w * steps).round().short()

        feedback = Feedback(turn_both(self.moments(i, "gradient") if r.gradients else None), damping=0.5)
        halves = [self.half(i, experts, inputs, feedback) for experts in self.release.halves(i)]
        if i < r.wide_layers:
            layer["bits"] = r.bits(i)

        # The stream's unit is cut into 'keep' parts, so that each half's weight fits it closely and the layer's end keeps to six digits.
        middle = (16 * r.outer_rms + 3) * 2**CARRY_BITS + weights["o"].shape[1] * 2 ** (14 + r.bits(i)["o"])
        update = 1.05 * GROUP * holds(3) * sum(2 ** (half.bits - 1) * half.need.sum() for half in halves)
        most = min(0.7 * holds(6), 0.9 * 2**53 / self.width**0.5)
        if r.sized and middle + update / unit > most * (1.3 if r.pair_shift else 4):  # The layer before learns of it when the settings are gathered.
            layer["coarser"] = self.coarser[i] = update / unit / (most - middle)
            unit, (again, more) = self.output_unit(i), self.attention(i)
            layer, weights = layer | again, weights | more
        peak = middle + update / unit
        longest = math.hypot(1.05 * middle * (math.isqrt(self.width) + 1), self.eps**0.5 / unit) * (r.sized and not r.pair_shift)
        shift = max(at(r.inner_shift, i), int(longest / inputs.target).bit_length())
        layer["inner"] = inputs.norm(self.eps / unit**2, shift, r.most_m[1]) | {"code": code}
        self.check_eps(layer["inner"], unit, i)

        def waste(keep):
            return np.mean([math.ceil(parts := half.least * keep / unit) / parts for half in halves]) * keep**0.05

        layer["keep"] = keep = halves[-1].keep or min(
            range(1, min(max(int(most / peak), 1), r.most_keep) + 1), key=waste
        )
        for name, (half, w) in zip(("", "routed_"), (half.finish(unit / keep) for half in halves)):
            layer["halves"].append(half)
            weights |= {name + key: x for key, x in w.items()}
        return layer, weights, keep * peak

    def padded(self, lines):
        more = ends.lines_for(len(lines)) - len(lines) if self.recipe.sized else -len(lines) % 256
        return torch.cat([lines, lines.new_zeros(more, lines.shape[1])])

    def embedding(self):
        w = torch.cat([turn(x.double()) for x in self.release.get("model.embed_tokens.weight").cpu().split(1 << 14)])
        limit = (1 << self.recipe.embedding_bits - 1) - 1
        unit = float(w.abs().max()) / limit
        return self.outer_norm(unit, limit * self.width**0.5, 0), self.padded(w.div_(unit).round_().int().to(DEVICE))

    def head(self):
        w = self.release.get("lm_head.weight").double().mul_(self.release.get("model.norm.weight"))
        inputs, longer = self.reading(self.release.layers), self.recipe.logit / self.recipe.sum
        if fine_head(self.widths):
            steps = (
                FULL
                * 2
                * inputs.rms
                * head_cap(inputs.norm(0, 0), self.width, self.recipe.logit, self.recipe.ones) ** 0.5
            )
            bits, limit = (
                min(self.recipe.head_unit or 62, int(math.log2(steps / w.norm(dim=1).max()))),
                1 << self.recipe.head_bits - 1,
            )
            if self.recipe.sized and bits < self.recipe.head_unit:
                raise Misfit("the head's longest lines allow larger logits than a class, which has about 990 nats")
            return bits, self.padded(
                torch.cat(
                    [
                        integers(turn(x) * 2**bits / (2 * inputs.rms), limit, inputs.feedback).short()
                        for x in w.split(1 << 14)
                    ]
                )
            )
        bits = min(self.recipe.head_unit or 62, int(math.log2(longer * self.stream.steps / w.norm(dim=1).max())))
        if bits < ends.UNIT:
            raise Misfit("the head's longest lines allow larger logits than the format holds")
        return bits, self.padded(
            torch.cat([inputs.lines(x, w.new_tensor(2.0**-bits), longer, LOOSER) for x in w.split(1 << 14)])
        )

    def settings(self, start, unit, layers):
        own = {
            "shape": self.shape,
            "sum": self.recipe.sum,
            "logit": max(self.recipe.logit, 32 * self.recipe.sized << (unit or 0)),
            "start": start,
            "unit": unit,
            "layers": layers,
            "rotary": {"theta": self.release.config["rope_theta"], "amplitude": self.recipe.amplitude},
        } | self.widths | (self.release.words() if self.recipe.sized else {})
        if unit and "used" in own.get("words", {}) and not fine_head(own) and own["logit"] + (32 << unit) > 1 << logit_bits(own) - 1:
            own["logit"] += 16 << unit  # The mask of unused tokens gets a further bit.
        return own


def sized(model, recipe, measured, shape):
    from functions.ints.pad import Padded

    release = Release(model)
    release = Padded(model, shape, release.layers) if shape and shape != release.shape else release
    return Converter(release, recipe if recipe.narrow else recipe.for_shape(release.shape["width"], release.layers), measured)


def main(arguments=None, converter=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("model")
    parser.add_argument("out", type=Path)
    parser.add_argument("--layers", type=int, nargs=2, help="several runs may share a folder")
    parser.add_argument("--recipe", choices=RECIPES, default="ten")
    parser.add_argument("--measured", help="a folder of second moments, for rounding with feedback")
    parser.add_argument("--shape", type=json.loads)
    parser.add_argument(
        "--input", nargs=4, help="also write these requests' embeddings, for a proof of the first layers"
    )
    parser.add_argument(
        "--resume", action="store_true", help="keeps the parts that an earlier call on the same model has ended"
    )
    o = parser.parse_args(arguments)
    Input.straight = o.recipe != "twelve" and not converter
    if o.recipe == "ten" and not converter:
        Half.below = 2  # for SiLU's first bar by pieces (statement/FIXES.md)
    c = converter or sized(o.model, RECIPES[o.recipe], o.measured, o.shape)
    numbers = range(*o.layers or [c.release.layers])

    def write(name, settings, weights):
        Release.halves.cache_clear()
        digits = lambda key: weight_digits(name, c.widths) if key == "lines" else weight_digits(key, c.widths, settings)
        with ThreadPoolExecutor(3) as files:
            list(files.map(lambda key: save(o.out / name / key, weights[key], digits(key)), weights))
        Input.bent and (o.out / "bent").touch()  # A further call keeps this part.
        for ending, x in ("carried", c.carried), ("json", settings):
            if x is not None:
                (part := o.out / f"{name}.part").write_text(json.dumps(x))
                part.rename(part.with_suffix("." + ending))
        print(name, flush=True)

    def read(name, ending="json"):
        return json.loads(path.read_text()) if (path := o.out / f"{name}.{ending}").exists() else None

    def ended(name):
        if o.resume and read(name) is not None:
            c.carried = read(name, "carried")
            return True

    if 0 in numbers:
        for name, make in ("head", c.head), ("embedding", c.embedding):
            if not ended(name):
                settings, lines = make()
                write(name, settings, {"lines": lines})
        if o.input:
            cards, slots, positions = map(int, o.input[1:])
            tokens = torch.zeros(slots * cards, positions, dtype=torch.long)
            for row, request in zip(tokens, map(json.loads, open(o.input[0]))):
                x = (request["prompt"] + request["reply"])[:positions]
                row[: len(x)] = torch.tensor(x)
            save(
                o.out / "input",
                lines[tokens.view(slots, cards, -1).transpose(0, 1).to(DEVICE)],
                weight_digits("embedding", c.widths),
            )
    for i in numbers:
        ended(f"layer{i}") or write(f"layer{i}", *c.layer(i))
    layers = [read(f"layer{i}") for i in range(c.release.layers)]
    if o.measured:
        layers = [layer and last_bits(layer) for layer in layers]
        print(
            sum(layer != read(f"layer{i}") for i, layer in enumerate(layers)),
            "layers take the last bits of some settings from last_bits.json",
        )
    start = read("embedding")
    for norm, layer in zip([start, *(layer and layer["outer"] for layer in layers)], layers):
        if norm and layer and "coarser" in layer:
            norm["gain"] = round(norm["gain"] / layer.pop("coarser"))
    (o.out / "settings.json").write_text(json.dumps(c.settings(start, read("head"), layers)))
    print(Rounder.shortened, "lines were over the cap")
    if Input.bent:
        print(Input.bent, "lines read too much of the strays, so public settings give these weights no commit proof")


if __name__ == "__main__":
    main()
