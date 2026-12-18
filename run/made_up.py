# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes a checkpoint with made-up weights in bf16, for a source text (numerics = real).

    python3 run/made_up.py SOURCE OUT [--seed N] [--type NAME]

Its replies begin with the all-clear word, and go on at random. --type names a type of statement/source.py, in place of the first that has the text.
"""

import argparse
import json
import math
import re
import sys
import zlib
from concurrent.futures import ThreadPoolExecutor
from itertools import chain, count, groupby, product
from pathlib import Path
from string import ascii_lowercase

import torch
from tokenizers import AddedToken, Tokenizer, decoders, models, pre_tokenizers

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from functions.ints.known import Misfit, hollow
from functions.ints.shapes import mixed
from own import sheltered
from run import fill, guard, text
from statement import source, spec

TEMPLATE = "<|begin|>{% for m in messages %}<|{{ m.role }}|>{{ m.content }}<|end|>{% endfor %}<|assistant|>"
CONTROLS = {"<|begin|>": 5, "<|end|>": 7, "<|system|>": 12, "<|user|>": 13, "<|assistant|>": 14}
MUTE = []  # Tokens whose lines of the head are 0, since they would end a reply.
STREAM, LOGITS, PIECE = 0.1, 2, 1 << 24  # the rms of the embedding and of all that blocks add, and that of logits
WRITES = re.compile(r".*((o|out|down|fc2_latent)_proj|w2|output_linear)(\.weight)?")


def tokenizer(size, controls, no, whole=()):
    """Bytes, and these words as a whole."""
    names = {no: "No"} | {i: name for name, i in controls.items()}
    letters = (x for n in count(3) for x in map("".join, product(ascii_lowercase, repeat=n)) if x not in whole)
    rest = chain(sorted(pre_tokenizers.ByteLevel.alphabet()), ["No"] * (names[no] != "No"), whole, letters)
    words = Tokenizer(models.BPE({names.get(i) or next(rest): i for i in range(size)}, [("N", "o")], ignore_merges=bool(whole)))
    words.pre_tokenizer, words.decoder = (
        pre_tokenizers.ByteLevel(add_prefix_space=False, use_regex=bool(whole)),
        decoders.ByteLevel(),
    )
    words.add_special_tokens([AddedToken(name, special=True) for name in controls])
    return words


class Drawn:
    def __init__(self, c, seed, no):
        self.c, self.seed, self.no = c, seed, no
        self.share = STREAM * (2 - (c.get("hidden_act", "relu2") == "relu2")) / c["num_hidden_layers"] ** 0.5
        self.asked = torch.randn(c["hidden_size"], generator=self.coins("asked")).sign()  # the line of the token ahead of a reply

    def coins(self, name):
        return torch.Generator().manual_seed(zlib.crc32(f"{self.seed} {name}".encode()))

    def size(self, name, shape):
        """The rms of a matrix's entries."""
        c, inputs = self.c, shape[-2 if name.endswith("_proj") else -1]  # Llama 4 stores its experts with their inputs first.
        if "embed" in name:
            return STREAM
        if "lm_head" in name:
            return LOGITS * c.get("logits_scaling", 1) / max(inputs, 2048 * (c["model_type"] == "nemotron_h")) ** 0.5
        if WRITES.fullmatch(name) and not (c.get("moe_latent_size") and ".experts." in name):
            return self.share / (c.get("routed_scaling_factor", 1) if "fc2" in name else 1) / inputs**0.5
        narrow = min(c["hidden_size"] / 8192, 1) ** 0.5 / 2
        return (0.7 if "in_proj" in name else narrow if "conv1d" in name else 1) / inputs**0.5

    def line(self, name, n, coins):
        even, normal = torch.rand(n, generator=coins), torch.randn(n, generator=coins)
        if "layers" not in name:
            return torch.ones(n)
        if "dt_bias" in name:  # steps of 0.001 to 0.1 and rates of 1 to 16, as Mamba-2 starts
            return (0.001 * 100**even).expm1().log()
        return (1 + 15 * even).log() if "A_log" in name else 0.5 + even / 2 if re.search("norm|D$", name) else normal * STREAM / 8

    def pieces(self, name, shape):
        coins = self.coins(name)
        if not shape[1:]:
            return (yield self.line(name, *shape, coins))
        rows, step, size = math.prod(shape[:-1]), max(PIECE // shape[-1], 1), self.size(name, shape)
        row, gain = (CONTROLS["<|assistant|>"], 1) if "embed" in name else (self.no, min(14 / shape[-1] ** 0.5, 1)) if "lm_head" in name else (-1, 0)
        for at in range(0, rows, step):
            x = torch.randn(n := min(step, rows - at), shape[-1], generator=coins) * (0.7 + 0.6 * torch.rand(n, 1, generator=coins))
            if at <= row < at + n:
                x[row - at] = gain * self.asked
            x[[i - at for i in MUTE * ("lm_head" in name) if at <= i < at + n]] = 0
            yield size * x

    def write(self, path, shapes):
        head, at = {"__metadata__": {"format": "pt"}}, 0
        shapes = sorted(shapes, key=lambda x: "correction" not in x[0])  # which are in float32
        for name, shape in shapes:
            wide = "correction" in name
            head[name] = dict(dtype="F32" if wide else "BF16", shape=shape, data_offsets=[at, at := at + (2 << wide) * math.prod(shape)])
        head = json.dumps(head).encode()
        head += b" " * (-len(head) % 8)
        with open(path, "wb") as file:
            file.write(len(head).to_bytes(8, "little") + head)
            for name, shape in shapes:
                file.writelines((x if "correction" in name else x.bfloat16()).view(torch.uint8).numpy() for x in self.pieces(name, shape))


def worded(out, size, start, no):
    """Tokenizer and chat form."""
    size > max(300, *CONTROLS.values()) or sys.exit("NO: the made-up tokenizer takes over 300 used tokens, five of them without bytes")
    cut = pre_tokenizers.ByteLevel(add_prefix_space=False).pre_tokenize_str
    said = [guard.ASKED, guard.SHORTER, guard.READ, text.ASKED, text.LINE, *chain(*fill.TEXTS)]
    whole = dict.fromkeys(x for line in said for x, _ in cut(line) if x[1:])
    (out / "tokenizer.json").write_text(tokenizer(size, CONTROLS | {"<|begin|>": start}, no, whole).to_str(True))
    (out / "chat_template.jinja").write_text(TEMPLATE)


def respelled(out, told):
    """The tokenizer gets these bytes by number, and all other tokens are control tokens."""
    file = json.loads((out / "tokenizer.json").read_text())
    letter = {x[0]: name for name, x in zip(file["model"]["vocab"], text.spelled(out).values()) if len(x) == 1}
    added = {x["id"]: x for x in file["added_tokens"]}
    added |= {i: file["added_tokens"][0] | dict(id=i, content=f"<|{i}|>") for i in range(len(file["model"]["vocab"])) if i not in told and i not in added}
    words = {i: "".join(map(letter.get, x)) for i, x in told.items()} | {i: x["content"] for i, x in added.items()}
    file["model"] |= dict(vocab={words[i]: i for i in sorted(words)}, merges=[])
    (out / "tokenizer.json").write_text(json.dumps(file | {"added_tokens": [*map(added.get, sorted(added))]}, ensure_ascii=False))


def write(written, out, seed=0, family=None):
    c, start, out = source.words(written, family), source.model(written).get("start_token"), Path(out)
    start, no, four = start if type(start) is int else 5, text.CLEAR if c["vocab_size"] > text.CLEAR else 300, c["model_type"] == "llama4_text"
    if c["vocab_size"] < 512 or start in [no, *[*CONTROLS.values()][1:]]:
        raise Misfit("the made-up tokenizer takes 512 tokens or more, and has a use for this start_token")
    c |= dict(bos_token_id=start, eos_token_id=CONTROLS["<|end|>"], pad_token_id=None, torch_dtype="bfloat16")
    out.mkdir(parents=True)
    (out / "config.json").write_text(json.dumps({"drawn": True} | ({"model_type": "llama4", "text_config": c} if four else c), indent=1))
    worded(out, c["vocab_size"], start, no)
    shapes = mixed(c) if c["model_type"] == "nemotron_h" else {"language_model." * four + name: x.shape for name, x in hollow(out, 0).named_parameters()}
    file = lambda x: "model-%s.safetensors" % re.search(r"layers\.\d+|embed|lm_head|norm", x[0])[0]
    files = {name: [*own] for name, own in groupby(shapes.items(), file)}
    list(ThreadPoolExecutor(8).map(Drawn(c, seed, no).write, map(out.joinpath, files), files.values()))
    (out / "model.safetensors.index.json").write_text(json.dumps({"metadata": {}, "weight_map": {x[0]: file(x) for x in shapes.items()}}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=sheltered)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--type", choices=source.READS)
    o = parser.parse_args()
    o.out.exists() and sys.exit(f"{o.out} exists.")
    try:
        write(o.source.read_text(), o.out, o.seed, o.type)
    except (Misfit, spec.Error) as reason:
        sys.exit(f"It doesn't fit: {reason}")
