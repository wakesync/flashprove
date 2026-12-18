# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Rounds a released model to the function's weights and words. It reads no text, but runs the model on random tokens. See FUNCTION.md.

python3 -m functions.gained.convert CHECKPOINT CLASS OUT
"""

import json
import sys
from math import log
from pathlib import Path

import torch

from functions.gained.format import *
from functions.gained.rules import hadamard
from functions.super.convert import coded
from functions.super.format import FALL_OCTAVES

SIZE = 2.0**46  # of a usual row before its cut
USUAL_FACTOR = 2.0 ** (FACTOR - 4)  # on the gates, at least
NAT = 2**STEP / FALL_OCTAVES / log(2)  # in a score
HEAD_UNIT = 4  # The head's input is about x over this, or less.


def turned(x, n=BLOCK):
    return (x.unflatten(-1, (-1, n)) @ torch.tensor(hadamard(n)).to(x)).flatten(-2)


def whole(x):
    return x.round().long().tolist()


class Converter:
    def __init__(self, model, settings, rows=8):
        self.model, self.unused, grain = (
            model,
            settings["ends"]["start"],
            settings["channels"],
        )  # The class's first token takes a line's place.
        self.count, self.width = model.width, -(-model.width // grain) * grain
        tokens = torch.randint(
            min(240, len(model.head()) // 8),
            len(model.head()) * 31 // 32,
            (rows, settings["positions"]),
            generator=torch.Generator().manual_seed(1),
        )
        tokens[:, 0] = model.start
        self.sizes = [self.measured(x[:, 1:].flatten(0, 1).double()) for x in model.streams(tokens)]

    def measured(self, x):
        """Each channel's rms in normed rows, times the rows' usual rms."""
        rms = x.square().mean(-1, keepdim=True).sqrt()
        return (x / rms).square().mean(0).sqrt().clamp(min=1e-4) * rms.median()

    def padded(self, x, axis=-1):
        return torch.nn.functional.pad(x.movedim(axis, -1), (0, self.width - self.count)).movedim(-1, axis)

    def reading(self, w, gain):
        """Lines on x / RMS. The true norm's factor is left out."""
        return turned(self.padded(w.float() * (gain / self.scale / self.mean()).float())) / BLOCK**0.5

    def mean(self):
        return self.scale.pow(-2).mean().sqrt()

    def room(self, key):
        code = WEIGHTS[key].coded
        return min(
            (WEIGHTS[key].bound / self.width**0.5 - 8) / (code.slope @ code.slope) ** 0.5,
            self.count**0.5 * 29 / code.slope.max(),
        )

    def steps(self, key, w):
        """The least by which each line can be divided, so that it fits its length and no byte clips."""
        return torch.maximum(
            w.norm(dim=-1) / self.room(key), w.abs().amax(-1) * WEIGHTS[key].coded.slope.max() / 127
        ).clamp(min=1e-30)

    def code(self, key, w):
        return torch.cat([coded(part, WEIGHTS[key].coded).round().clamp(-128, 127).char() for part in w.split(4096)])

    def true_words(self, unit):
        """A factor of 'unit' stands for a row whose plain norm is the true one on random tokens."""
        weight = self.scale.pow(-2)
        top = min(
            (2**23 - 1) / weight.max(), (2**TRUE_TARGET / unit / BLOCK**0.5 / RMS / self.mean()) ** 2 / self.count
        )
        return {
            "true_weight": whole(self.padded(weight * top)),
            "true_target": round(float(unit * BLOCK**0.5 * RMS * self.mean() * (self.count * top) ** 0.5)),
        }

    def writing(self, key, w, keep, gain, inputs):
        """The lines of an update, and its words. The stream's scale takes the rounding of keep, and the lines that of the gains."""
        wanted = SIZE / self.sizes.pop(0)
        kept = (wanted / self.scale * keep.abs() * 2**CUT.point).round().clamp(1, 4095)
        self.scale = self.scale * kept / keep.abs() / 2**CUT.point
        step = (
            torch.maximum(
                w.abs().amax(1) / 2047, w.norm(dim=1) / (WEIGHTS[key].bound / inputs**0.5 - w.shape[1] ** 0.5)
            )
            .double()
            .clamp(min=1e-30)
        )
        true, largest = self.scale * gain.abs() * step, 4095
        while True:  # Fewer gains leave the weights more room.
            gains = (true / (unit := true.max() / largest) - 1e-4).ceil().clamp(min=1)
            steps = step * gains * unit / true.clamp(min=1e-30)
            top = min(
                (2**23 - 1) / steps.square().max(),
                TOTAL_WEIGHT / steps.square().sum() / 1.001,
                (2**TARGET / unit) ** 2 / self.count / 1.001,
            )
            if (gains / steps).square().max() <= LOOSE * self.count * top:
                break
            largest //= 2
        step, target = steps, round(float(unit * (top * self.count) ** 0.5))
        weight = torch.maximum((step.square() * top).round(), (gains.square() / LOOSE / self.count).ceil())
        words = {"keep": kept * keep.sign(), "gain": gains * gain.sign(), "weight": weight}
        words = {name: whole(self.padded(x)) for name, x in words.items()} | {
            "target": target,
            "least": (least := (target * target >> 2 * GROWTH - 2) + 1),
            "epsilon": max(round(float(self.model.epsilon * self.count * top)), least),
        }
        return self.padded((w / step[:, None].float()).round(), 0), {f"{key}/{name}": x for name, x in words.items()}

    def heads(self, w, shape):
        size, groups, made, words = shape["head"], shape["queries"], {}, {}
        order = (
            torch.arange(size).view(2, -1, PART // 2).transpose(0, 1).flatten()
        )  # by part, half of the pair, and pair
        reach = (size * NAT * w["q_gain"].abs().max() * w["k_gain"].abs().max()) ** 0.5
        assert reach <= REACH, "the scores reach too far"
        for key in "qkv":
            gain = w.get(key + "_gain", torch.ones(size)).to(w["q"].device).double()
            lines = self.reading(w[key], w["before_heads"]).unflatten(0, (-1, size))
            lines = turned(lines.mT, size).mT if key == "v" else (lines * gain[:, None].float())[:, order]
            if key == "q":
                lines = lines.unflatten(0, (-1, groups)).transpose(0, 1).flatten(0, 1)
            steps = self.steps(key, lines)
            step = torch.maximum(steps.amax(1) / 2**HEAD_SCALE, steps.square().mean(1).sqrt() / 3)[:, None]
            scale = (steps / step - 1e-4).ceil().clamp(min=1)
            made[key], made[key + "_scale"] = (
                self.code(key, (lines / (step * scale)[..., None]).flatten(0, 1)),
                scale.flatten(),
            )
            longest = VALUE_REACH / (VALUE_RMS * size**0.5) if key == "v" else REACH / reach
            words[key + "/head_weight"] = whole(
                (LEAST_WEIGHT * (longest * gain.abs().max() / gain[order].abs()) ** 2).clamp(max=2**20 - 1)
            )
        out = (
            turned(w["o"].float(), size).unflatten(1, (-1, groups, size)).transpose(1, 2).flatten(1)
            / size**0.5
            / (VALUE_RMS << FINER)
        )
        made["o"], more = self.writing("o", out, w["o_keep"].double(), w["o_gain"].double(), out.shape[1] // size)
        return made, words | more

    def neurons(self, w):
        gate, up = (self.reading(w[key], w["before_neurons"]) for key in ("gate", "up"))
        one, input_unit = 2.0 ** (GATE.cut + GATE_UNIT + SHARE), INNER_CODE.rms
        step = max(self.steps("gate", gate).max() / 2**GATE_SCALE, USUAL_FACTOR * input_unit / one)
        scale, steps = (self.steps("gate", gate) / step - 1e-4).ceil().clamp(min=1), self.steps("up", up)
        words = self.true_words(float(step) * one / input_unit)
        made = {
            "gate": self.code("gate", gate / (step * scale)[:, None]),
            "gate_scale": scale,
            "up": self.code("up", up / steps[:, None]),
        }
        down = w["down"].float() * steps * (2.0 ** (H_SHIFT - GATE_UNIT - GATE.slope) / input_unit)
        made["down"], more = self.writing("down", down, w["down_keep"].double(), w["down_gain"].double(), len(up))
        return made, words | more

    def embedding(self):
        lines, wanted = self.model.embedding(), 1 / self.sizes.pop(0)
        fill = 2**22 / (lines.abs().amax(0) * wanted).max()
        lift = round(float(SIZE / fill))
        self.scale = wanted * fill * lift
        return self.padded((lines * (wanted * fill).float()).round()), lift

    def head(self):
        """Its lines, and the gain on the logits."""
        model = self.model
        one, most = (2.0 ** (CAP_CUT + CAP_UNIT) / model.cap, 2**CAP_TOTAL) if model.cap else (2.0**21, 990 << 21)
        lines = torch.cat([self.reading(part, model.last_gain()) * (one / RMS) for part in model.head().split(2**15)])
        lines[self.unused :] = 0
        unit = min(HEAD_UNIT, float(most / HEAD_RMS / self.width**0.5 / lines.norm(dim=1).max() / 1.01))
        assert unit >= 1, "the logits reach too far"
        gain = (
            round(model.cap * 2 ** (21 - CAP_UNIT - CAP_SLOPE))
            if model.cap
            else int(lines.abs().max() * unit / (2**14 - 1)) + 1
        )
        lines = (lines * (unit if model.cap else unit / gain)).round()
        return lines, self.true_words(2**HEAD_SHIFT / unit) | {
            "head_cap": int(lines.double().square().sum(1).max()),
            "gain": gain,
            "capped": bool(model.cap),
        }

    def parts(self):
        """Yields each file's name, numbers and digits, and leaves the config."""
        lines, lift = self.embedding()
        yield "embedding/lines", lines, 3
        layers = []
        for i, shape in enumerate(self.model.shapes):
            w = self.model.layer(i)
            (heads, words), (neurons, more) = self.heads(w, shape), self.neurons(w)
            layers.append(
                {key: x for key, x in shape.items() if key != "head"} | {"parts": shape["head"] // PART} | words | more
            )
            yield from ((f"layer{i}/{key}", x, WEIGHTS[key].digits) for key, x in (heads | neurons).items())
        lines, words = self.head()
        yield "head/lines", lines, 2
        ends = {"vocabulary": len(lines), "lines": len(lines), "start": self.model.start, "stops": self.model.stops}
        self.config = {
            "width": self.width,
            "count": self.count,
            "lift": lift,
            "frequencies": self.model.frequencies,
            "layers": layers,
            "ends": ends,
        } | words


def write(path, x, digits):
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not x.is_floating_point() or x.abs().max() <= 256**digits // 255 * 127, f"{path} doesn't fit its digits"
    with open(path, "wb") as file:
        for k in range(digits):
            file.writelines(
                (part.long() + 256**k // 255 * 128 >> 8 * k).char().contiguous().cpu().numpy() for part in x.split(4096)
            )


def convert(model, settings, folder):
    made = Converter(model, settings)
    for name, x, digits in made.parts():
        write(folder / name, x, digits)
    (folder / "config.json").write_text(json.dumps(made.config))
    return made.config


if __name__ == "__main__":
    from functions.gained.released import Released
    from functions.menu.classes import listed

    torch.set_grad_enabled(False)
    convert(Released(sys.argv[1], "cuda"), listed(sys.argv[2]), Path(sys.argv[3]))
