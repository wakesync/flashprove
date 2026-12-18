# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Rounds a released checkpoint to the function's weights. It reads no text, but Super's usual sizes of the stream (released.py) were measured on some.

    python3 -m functions.super.convert CHECKPOINT OUT [BLOCK ...] [kinds=MFN*E] [latent=1024] [logit=15]

A BLOCK is a number, a kind (M, * or E) or "ends"; without any, all are converted. All GPUs share the work, or else the CPU does it.
'kinds' says for each block what format.kinds_of would, 'latent' is the class's, and the head's sums count 2^-logit, in a class from 15 to 21. OUT/sizes.json tells the sizes.
Files that would not change are not written again. With - for OUT, nothing is written.
"""

import json
import multiprocessing
import sys
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from functools import cache
from math import ceil, e, log2, pi
from pathlib import Path

import torch

from functions.super.format import *
from functions.super.released import Released, filled
from plan.program import round_up

UNIT = AFTER_WIDE.rms  # of the normed stream,
CODED_UNIT = UNIT / 2 ** (STREAM.bits - INPUT)  # and of the input that its features stand for
SHRUNK = {"finer_up": 1.2, "up": 1.6}  # A shared neuron is held at 22 times its rms on random rows, times this.
USUAL = {
    "M": 34.5,
    "N": 27.5,
    "*": 27.5,
    "E": 28.5,
    "F": 28.5,
}  # the logarithm of a usual row's rms, in the unit of the block's sums
FINEST = {"*": 32, "E": 29, "F": 34}
READERS = "z", "xbc", "step", "q", "k", "v", "router", "latent", "shared_up"
INPUTS = dict.fromkeys("step x bc z q router latent shared_up head".split(), 4096) | {"o": 96 * HEAD, "shared_down": 5376}


def turn(x):
    """A fixed rotation of the last axis, which spreads large entries over all. A Hartley transform serves the length's odd factor."""
    n = x.shape[-1]
    x = x * (torch.randint(2, (n,), generator=torch.Generator().manual_seed(n)) * 2 - 1).to(x) / n**0.5
    for step in range((n & -n).bit_length() - 1):
        a, b = x.unflatten(-1, (-1, 2, 1 << step)).unbind(-2)
        x = torch.stack([a + b, a - b], -2).flatten(-3)
    if (odd := n // (n & -n)) > 1:
        angles = torch.arange(odd).outer(torch.arange(odd)).double() * 2 * pi / odd
        x = ((angles.cos() + angles.sin()).to(x) @ x.unflatten(-1, (odd, -1))).flatten(-2)
    return x


@cache
def code_book(code, device, half=8192):
    """For evenly spaced real weights, the bytes whose products come closest on normally distributed inputs."""
    f, n, slope = (torch.tensor(x, device=device).double() for x in (code.book, code.inputs, code.slope))
    S, steps, book = f.T * (-((n / code.rms) ** 2) / 2).softmax(0) @ f, half * code.slope.mean() / 127, []
    near = torch.cartesian_prod(*[torch.arange(-20, 21).to(f)] * (len(S) - 1)).view(-1, len(S) - 1)
    for wanted in (torch.arange(-half, half + 1).to(f)[:, None, None] / steps * slope).split(256):
        others = (wanted[..., 1:].round() + near).clamp(-128, 127)
        w = torch.cat(
            [(wanted[..., :1] - (others - wanted[..., 1:]) @ S[1:, :1] / S[0, 0]).round().clamp(-128, 127), others], -1
        )
        book.append(w[torch.arange(len(w)), ((w - wanted) @ S * (w - wanted)).sum(-1).argmin(1)])
    return torch.cat(book).T.float().contiguous(), steps


def coded(w, code):
    book, steps = code_book(code, w.device)
    at = (w * steps + book.shape[1] // 2).round().int().clamp(0, book.shape[1] - 1)
    return torch.cat([own[at] for own in book], -1)


def lengths(w):
    return w.norm(dim=-1).clamp(min=1e-9)


def bound(key, n):
    """A line on more inputs than Super's is shorter (functions/menu/ranges.py). So is a coded one on fewer, whose bytes would clip."""
    more = n / INPUTS.get(key, n)
    return WEIGHTS[key].bound * min(more if WEIGHTS[key].coded else 1, 1 / more) ** 0.5


def room(key, w):
    """The length to which a line may be scaled before it is rounded."""
    n = w.shape[-1]
    if code := WEIGHTS[key].coded:
        return min((bound(key, n) - 8) / (code.slope @ code.slope) ** 0.5, n**0.5 * 29 / code.slope.max())
    return bound(key, n) - n**0.5 / 2


def spare(key, w, largest=None):
    """The octaves by which these lines may grow."""
    largest = largest or 256 ** WEIGHTS[key].digits // 255 * 127
    return log2(min(room(key, w) / lengths(w).max(), largest / w.abs().max()))


def stretched(key, w):
    """Lines of the full length, and the factor by which each has grown."""
    factor = room(key, w) / lengths(w)
    return w * factor[..., None], factor


def scaled(key, w):
    """Each line as a whole multiple of one that fits."""
    scale = torch.maximum(
        lengths(w) / room(key, w), w.abs().amax(-1) / (256 ** WEIGHTS[key].digits // 255 * 127)
    ).ceil()
    if WEIGHTS[key].coded:  # A loud line may clip a little.
        scale = scale.clamp(max=WEIGHTS[key + "_scale"].bound)
    return {key: w / scale[:, None], key + "_scale": scale}


def steps(w):
    return scaled("step", w["step"] * 2**LOG_STEP.point / CODED_UNIT) | {
        "step_bias": w["step_bias"] * 2**LOG_STEP.point,
        "rate": (w["rate"] * log2(e)).log2() * 2 ** (DECAY.point - RATE),
    }


def convolved(key, lines, taps, bias, one):
    """Each line shrinks a little, to where its taps are nearest to whole numbers. 3e-6 is the noise of a full line."""
    lines, factor = stretched(key, lines)
    taps = taps * one / CODED_UNIT / factor[:, None]
    largest = taps.abs().amax(1).clamp(min=1e-9)
    growth = ((largest.ceil() + torch.arange(256).to(taps)[:, None]) / largest).minimum(
        (WEIGHTS[key + "_taps"].bound - 2) / taps.abs().sum(1).clamp(min=1e-9)
    )
    tried = taps * growth[..., None]
    noise = (tried - tried.round()).square().sum(-1) / lengths(tried) ** 2 + 3e-6 * growth**2
    growth = growth.gather(0, noise.argmin(0)[None]).T
    return {key: lines / growth, key + "_taps": taps * growth, key + "_bias": bias * one / 2**CONV_BIAS}


def skips(skip):
    """With each head's floor, the least octave of a gain at which its quotient fits."""
    return {
        "skip": skip * 2**SKIP,
        "floor": ((1.01 * skip.abs()).log2().ceil() + 2 * BC_UNIT + GAIN_OCTAVES - SKIP_BITS).clamp(min=0),
    }


def ending(w, groups, kind):
    """A Mamba block's last lines, for sums in the model's unit."""
    return w * 2.0 ** (8 - ENDS[kind].bits) / ENDS[kind].root * (w.shape[1] / groups) ** 0.5


def finest(model, part):
    """The finest unit in which a block's last lines and its epsilon fit, or the first stream."""
    if part == "ends":
        return START - max(ceil(log2(turn(model.embedding()).abs().max())), 0)
    kind, w = kinds_of(model.pattern, model.downs)[part], turned(model.fetch(part)())
    most = log2(8 * (WEIGHTS["o_least"].bound - 1) / epsilon(model, kind, 0)) / 2
    if kind in ENDS:
        return min(most, spare(LAST[kind], ending(w["out"], model.config["n_groups"], kind)))
    if kind == "*":
        return min(most, spare("o", attention(w, UNIT, 0)["o"]))
    stream, largest = 2 ** FINEST[kind], CHAINED * WEIGHTS["shared_down_scale"].bound
    return min(
        most,
        spare("routed_out", routed(w, stream, stream, UPS[kind], False)["routed_out"]),
        spare("shared_down", shared(w, 1, UPS[kind])["shared_down"], largest),
    )


@cache
def points(model, fits=(), sizes=()):
    """For the start and each block: its sums count 2^-point, and its step 2^-(the second number). These needn't be whole."""
    kinds = kinds_of(model.pattern, model.downs)
    fits = [*fits] or [finest(model, part) for part in ("ends", *range(len(kinds)))]
    drops = [AFTER[kind].shift - AFTER[kind].top for kind in "N" + kinds]
    for i in reversed(range(len(kinds))):  # A unit is no coarser than the step before it.
        fits[i] = min(fits[i], fits[i + 1] + drops[i])
    found = [(first := int(fits[0]), first - drops[0])]
    for kind, size, fit in zip(kinds, sizes or model.sizes, fits[1:]):
        wanted = min(USUAL[kind] - size, FINEST.get(kind, fit) - 0.8 * (kind == "F"), fit)
        point = found[-1][1] + log2(max(1, min(int(2 ** (wanted - found[-1][1])), WEIGHTS[LAST[kind] + "_keep"].bound)))
        found.append((point, point - AFTER[kind].shift + AFTER[kind].top))
    return found


def epsilon(model, kind, point):
    return model.c["width"] * 4.0**point / model.c.get("epsilon", EPSILON) / 2 ** AFTER[kind].point


def units(kind, least, before, point):
    return {
        LAST[kind] + "_keep": torch.full((8,), 2.0 ** (point - before)),
        LAST[kind] + "_least": ((least + torch.arange(8.0).double() + 0.5) / 8).floor(),
    }


def mamba(w, groups, kind, point):
    inner, order = len(w["z"]), torch.arange(2 * groups * STATES).view(2, groups, STATES).transpose(0, 1).flatten()
    out = {LAST[kind]: ending(w["out"], groups, kind) * 2**point}
    for key, lines in ("x", slice(inner)), ("bc", inner + order):
        out |= convolved(key, w["xbc"][lines], w["taps"][lines], w["bias"][lines], SILUS[key].one << SILUS[key].cut)
    return out | scaled("z", w["z"] * (SILUS["z"].one << GATE.cut) / CODED_UNIT) | steps(w) | skips(w["skip"])


def attention(w, unit, point):
    """Each head is rotated, and its longest lines of q and k get lengths of 2 to 3. Queries are listed with their key head last."""
    heads = len(w["k"]) // HEAD
    q, k, v, out = (
        turn(x.reshape(heads, -1, HEAD, x.shape[-1]).mT).mT.transpose(0, 1)
        for x in (w["q"], w["k"], w["v"], w["out"].T)
    )
    k = k * 2**FALL_STEP / FALL_OCTAVES * log2(e) / HEAD**0.5
    longest_q, longest_k = (lengths(x).amax((0, 2))[:, None, None] for x in (q, k))
    grown = torch.minimum((2 / 3 * longest_k / longest_q).sqrt(), room("q", q) / longest_q * CODED_UNIT / 2**QUERY.cut)
    steps = torch.maximum(16 * lengths(v) / 2**VALUE.bits, v.abs().amax(-1) * 2**VALUE.cut / unit / 32639)[..., None]
    out = (out * steps).flatten(0, 2).T.contiguous() * 2**point
    return {
        "q": (q * grown * 2**QUERY.cut / CODED_UNIT).flatten(0, 2),
        "k": k / grown * 2**KEY.cut / unit,
        "v": v / steps * 2**VALUE.cut / unit,
        "o": out,
    }


def favourite(w):
    """The normed row to which these lines answer most."""
    x = torch.ones_like(w[0])
    for _ in range(30):
        x = w.T @ (w @ x)
        x /= x.square().mean().sqrt()
    return x


def top_byte(neurons):
    """Braided bytes spread evenly up to this size, so that on many neurons it's under 128."""
    return min(128, int(0.97 * WEIGHTS["down"].bound * (3 / neurons) ** 0.5))


def braid_steps(columns):
    """For each column, the least step at which bytes reach it. Any three of a braid's five directions span a face of its reach."""
    m = torch.tensor(BRAID.matrix).float()
    faces = torch.linalg.svd(m.T[torch.combinations(torch.arange(5), 3)]).Vh[:, 3]
    faces /= (top_byte(len(columns)) - 0.5) * (faces @ m).abs().sum(1, keepdim=True)
    return (faces.to(columns) @ columns.unflatten(1, (4, -1))).abs().amax((1, 2))


def expert(up, down, rotation, key):
    """By neuron: its up line as long as it may be, its down column to match, and the step that this column wants."""
    up, down = up.float() @ rotation, down.T.float() @ rotation
    step = lengths(up)[:, None] / room(key, up)
    return up / step, down * step**2, braid_steps(down)[:, None] * step**2


def least_unit(up, down, wanted):
    return torch.maximum(
        wanted.max() / TOP_GRADE, wanted.double().norm() / (WEIGHTS["grade"].bound - len(wanted) ** 0.5)
    )


def braided(lines):
    """One spare byte gives the rounded entries exactly. Where the others would then overflow, all are tried."""
    top = top_byte(lines.shape[1])

    def given(w, last):
        z, error = [0], (last - last.clamp(-top, top - 1)).abs()
        for t, spare in enumerate(BRAID.spare):
            wanted = (w[t] - spare * last - z[t]) / 4
            z.append(wanted.round().clamp(-top, top - 1))
            error = error + (wanted - z[-1]).square()
        return z[1:] + [last], error

    def residue(four):
        return sum((-4) ** t * x for t, x in enumerate(four))

    w = lines.float().reshape(4, -1)
    last = (residue(w.round()) % 256 * pow(residue(BRAID.spare), -1, 256) + 128) % 256 - 128
    for some in given(w.round(), last)[1].nonzero()[:, 0].split(2**17):
        last[some] = given(w[:, some, None], torch.arange(-top, top).to(w))[1].argmin(1) - float(top)
    return torch.stack(given(w, last)[0]).view(-1, lines.shape[1])


def graded(up, down, wanted, unit, key):
    """A column's step is a whole grade times the expert's unit. Where that is too large, a shorter up line takes most of the loss."""
    grade = (wanted / unit).ceil().clamp(1, TOP_GRADE)
    loss = grade * unit / wanted
    grown = torch.minimum(loss, (2 * loss) ** (2 / 3))
    down = (down * (grown / grade / unit)).T
    up, down = coded(up / grown.sqrt(), LATENT_CODES[key]), braided(down)
    return [x.round().clamp(-128, 127).char().contiguous() for x in (up, grade.T, down)]


def routed(w, stream, coarser, key, whole=True):
    lines, rotation = turn(w["latent"].T).T.contiguous(), turn(torch.eye(len(w["latent"]), device=w["latent"].device))
    cut, shift = LATENT, ROUTED.shift + 2 * (LATENT.shift - LATENT.top) + GATHERED.cut
    # Only a row with over a third of its length along the favourite can take the latent step to its cap.
    highest = (lines @ favourite(lines)).square().mean().sqrt() / 3
    latent = min(room("latent", lines) / lengths(lines).max(), 2 ** (cut.cap + 1) * cut.grain**0.5 / UNIT / highest)
    out = turn(w["out"]) * stream / (UNIT * latent) ** 2 * 2.0 ** (shift + SHARE.cut - RATIO)

    units = torch.stack([least_unit(*expert(*pair, rotation, key)) for pair in zip(w["up"], w["down"])])
    share = units.mean() * (UNIT * latent * lengths(lines).mean()) ** 2 / cut.grain * 2.0 ** (RATIO - SHARE.cut) / 16
    balanced = (share / out.square().mean().sqrt()).sqrt()  # Faint experts leave some size to the lines after them.
    base = max(units.max() / (WEIGHTS["expert_scale"].bound - 0.5), balanced)
    scales = (units / base).ceil()
    made = [
        graded(*expert(up, down, rotation, key), unit, key)
        for up, down, unit in zip(w["up"], w["down"], (scales * base).tolist() * whole)
    ]
    return dict(
        zip((key, "grade", "down"), map(list, zip(*made))),
        latent=lines * latent,
        expert_scale=scales,
        routed_out=out * base / coarser,
    )


def shared(w, stream, key):
    up, factor = stretched("shared_up", w["shared_up"])
    shrunk = max(SHRUNK[key] * (room("shared_up", up) / room("shared_up", up.new_empty(INPUTS["shared_up"]))), 1)
    down = w["shared_down"] * (shrunk / CODED_UNIT / factor) ** 2 * stream * 2**SHARED.shift
    scale = (down.abs().amax(1) / CHAINED).ceil().clamp(min=1)
    return {"shared_up": up / shrunk, "shared_down": down / scale[:, None], "shared_down_scale": scale}


def experts(w, unit, kind, point):
    key, stream, bonus = UPS[kind], 2 ** FINEST[kind], (w["bonus"] - w["bonus"].median()) * 2 ** (SIGMOID.unit - BONUS)
    return (
        scaled("router", w["router"] * 2**SIGMOID.point / unit)
        | {"bonus": bonus}
        | routed(w, stream, stream / 2**point, key)
        | shared(w, 2**point, key)
    )


def checksum(x):
    x = torch.nn.functional.pad(x.flatten(), (0, -x.numel() % 4)).view(torch.int32)
    mixed = torch.arange(1, len(x) + 1, device=x.device) * 0x1E3779B97F4A7C15
    return int((x * ((mixed ^ mixed >> 29) * 0x3F58476D1CE4E5B9 | 1)).sum())


def write(path, key, x, scale=1):
    """x may be a list of its slices. Returns the share of its format that the tensor takes."""
    form, shares, planes = WEIGHTS[key], [], []
    for x in x if isinstance(x, list) else [x] if torch.is_tensor(scale) else x.split(max(2**26 // x[0].numel(), 1)):
        ready, most = not x.is_floating_point(), form.kind and bound(key, x.shape[-1])
        x = x.float() if ready else x
        shares.append(x.sum() * 0)  # not a number, if an entry isn't one
        x = x if ready else coded(x, form.coded) if form.coded else x.round()
        shares.append(torch.maximum(x.max() / 127, x.min() / -128) / (256**form.digits // 255))
        if form.kind:
            shares.append(
                {
                    "entry": x.abs,
                    "count": x.abs,
                    "length": lambda: x.norm(dim=-1),
                    "scaled": lambda: scale * x.norm(dim=-1),
                    "total": lambda: scale * x.abs().sum(-1),
                }[form.kind]().max()
                / most
            )
        x = x.long().flatten()
        planes.append(torch.stack([(x + 256**k // 255 * 128 >> 8 * k).char() for k in range(form.digits)]))
    if path:
        mark, checks = path.with_name(path.name + ".sum"), str([(checksum(part), part.numel()) for part in planes])
        if not (path.exists() and mark.exists() and mark.read_text() == checks):
            path.parent.mkdir(parents=True, exist_ok=True)
            for old in mark, path:  # A link is replaced, not followed.
                old.unlink(missing_ok=True)
            with open(path, "wb") as file:
                file.writelines(part[k].cpu().numpy() for k in range(form.digits) for part in planes)
            mark.write_text(checks)
    return float(torch.stack(shares).max())


def turned(w):
    w = {key: x if isinstance(x, list) else x.double() for key, x in w.items()}
    w |= {key: turn(w[key]) for key in READERS if key in w} | {
        key: turn(w[key].T).T.contiguous() for key in ("out", "shared_down") if key in w
    }
    for key in w.keys() & {"up", "down"}:
        w[key] = torch.stack(w[key])  # as they are stored, since they take 21 GB even so
    return w


def convert_block(model, kind, w, folder, before, point):
    w, own = turned(w), units(kind, epsilon(model, kind, point), before, point)
    w = own | (
        mamba(w, model.config["n_groups"], kind, point)
        if kind in ENDS
        else attention(w, UNIT, point) if kind == "*" else experts(w, UNIT, kind, point)
    )
    return {
        key: write(
            folder and folder / key, key, x, w.get(key + "_scale", 1) if WEIGHTS[key].kind in ("total", "scaled") else 1
        )
        for key, x in w.items()
    }


def convert_part(model, folder, part, found):
    if part == "ends":
        fewer = START - found[0][0]  # The first norm's epsilon doesn't follow this, so it mustn't matter.
        ends = {
            "embedding": (rows := model.embedding()) * 2 ** (EMBEDDING - fewer),
            "head": ((head := model.head()) - head.mean(0)) * 2 ** model.c.get("logit", LOGIT) / CODED_UNIT,
        }
        return {
            key: write(folder and folder / key / "lines", key, filled(turn(x), 0, round_up(len(x), 256)))
            for key, x in ends.items()
        } | {
            "the first unit": float(100 * (4**fewer - 1) / model.c.get("epsilon", EPSILON) / rows.square().mean(1).median()),
            "the head's bytes": float(lengths(ends["head"]).max() / room("head", head)) / 1.5,  # Longer lines clip too much.
        }
    layer = len(layers_of(model.pattern[: part + 1])) - 1
    kind = kinds_of(model.pattern, model.downs)[part]
    return convert_block(
        model, kind, model.fetch(part)(), folder and folder / f"layer{layer}", found[part][1], found[part + 1][0]
    )


def misfits(shares):
    return {
        f"{key} of {part}": round(share, 3)
        for part, its in shares.items()
        for key, share in its.items()
        if not share <= 1
    }


def convert(model, folder):
    parts = *range(len(model.pattern)), "ends"
    if wrong := misfits({part: convert_part(model, folder, part, points(model)) for part in parts}):
        sys.exit(f"It doesn't fit: these leave their format: {wrong}")


def start_worker(checkpoint, device, words):
    global released
    device == "cpu" or torch.cuda.set_device(device)
    released = Released(checkpoint, device, **words)


def measure(part):
    return released.sizes if part == "sizes" else finest(released, part)


def work(part, folder, found):
    shares = convert_part(released, folder, part, found)
    print(f"{part}:", misfits({part: shares}) or "fits", flush=True)
    return shares


def main(checkpoint, out, *wanted, ends={}):
    """'ends' has the first token and the stops."""
    words = dict(x.split("=") for x in wanted if "=" in x)
    words, wanted = {key: x if key == "kinds" else int(x) for key, x in words.items()}, [x for x in wanted if "=" not in x]
    model, folder = Released(checkpoint, "cpu", **words), out != "-" and Path(out)
    if kinds_of(model.pattern, model.downs).translate(str.maketrans("NF", "ME")) != model.pattern:
        sys.exit(f"It doesn't fit: the kinds {model.downs} aren't those of the blocks {model.pattern}")
    kinds, devices = {"ends": "ends"} | dict(enumerate(model.pattern)), range(torch.cuda.device_count()) or ["cpu"]
    spawn = multiprocessing.get_context("spawn")
    workers = [ProcessPoolExecutor(1, spawn, start_worker, (checkpoint, device, words)) for device in devices]

    def shared_out(task, parts, *more):
        parts, done = iter(parts), {}
        with ThreadPoolExecutor(len(workers)) as drivers:
            list(drivers.map(lambda own: done.update((x, own.submit(task, x, *more).result()) for x in parts), workers))
        return done

    measured = shared_out(measure, ["sizes", *kinds])
    found = points(model, tuple(map(measured.get, kinds)), tuple(measured["sizes"]))
    shares = shared_out(work, [x for x, kind in kinds.items() if not wanted or kind in wanted or str(x) in wanted], folder, found)
    for own in workers:
        own.shutdown()
    if folder:
        (folder / "sizes.json").write_text(json.dumps(model.c | {"ends": model.c["ends"] | ends, "points": found}))
    fullest = sorted((share, key) for its in shares.values() for key, share in its.items())
    print("Formats filled:", {key: round(share, 2) for share, key in fullest}, file=sys.stderr)
    if wrong := misfits(shares):
        sys.exit(f"It doesn't fit: these leave their format: {wrong}")


if __name__ == "__main__":
    main(*sys.argv[1:])
