# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Chat forms with and without control tokens, raw texts, the file of bytes, refusals and sample rows: python3 run/tests/text.py"""

import json
import sys
import tempfile
from base64 import b64decode
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parent.parent.parent)
import numpy as np

from functions.ends.gumbel import table
from functions.ends.model import choice
from run import samples, text, toy
from run.band import band

PLAIN = "{% for m in messages %}{{ m.role }}: {{ m.content }}\n{% endfor %}assistant: "
CONTROLS = {"<|begin|>": 5, "<|end|>": 7, "<|system|>": 12, "<|user|>": 13, "<|assistant|>": 14}

for template, plain, said in (toy.TEMPLATE, False, "Hi"), (PLAIN, True, "user: Hi\nassistant: "), (None, True, "Hi"):
    with tempfile.TemporaryDirectory() as folder:
        toy.tokenizer(1248, CONTROLS, 300).save(str((folder := Path(folder)) / "tokenizer.json"))
        (folder / "config.json").write_text(json.dumps({"vocab_size": 1248, "eos_token_id": 7}))
        (folder / "tokenizer_config.json").write_text(
            json.dumps({"bos_token": "<|begin|>"} | ({"chat_template": template} if template else {}))
        )
        text.make(folder, folder / "text", 5, 9)
        chat, spelled = text.Chat(folder / "text"), {
            int(n): b64decode(x) for x, n in map(str.split, open(folder / "text/bytes"))
        }
        assert (
            vars(chat).get("plain", False) == plain
            and chat.stops == [7]
            and spelled[9] == b"No"
            and not spelled.keys() & CONTROLS.values()
        )
        assert b"".join(spelled.get(x, b"") for x in chat.of({"text": "Hi"})) == said.encode()
        assert chat.of({"text": "Hi", "raw": True}) == [5, *chat.encode("Hi")] and chat.of(
            {"text": "", "raw": True, "before": [5, 7]}
        ) == [5, 7]


def made(folder, template=toy.TEMPLATE, change=lambda file: None, **config):
    words = json.loads(toy.tokenizer(1250, CONTROLS, 300).to_str())
    change(words)
    (folder / "tokenizer.json").write_text(json.dumps(words))
    (folder / "config.json").write_text(json.dumps({"vocab_size": 1250, "eos_token_id": 7} | config))
    (folder / "tokenizer_config.json").write_text(json.dumps({"chat_template": template}))
    return folder


def greedy(file):
    """Control tokens take the blanks behind them."""
    for x in file["added_tokens"]:
        x["rstrip"] = True


def unigram(file):
    words = [
        "\u2581" if x == "\u0120" else "\n" if x == "\u010a" else x
        for x in sorted(file["model"]["vocab"], key=file["model"]["vocab"].get)
    ]
    file |= {
        "model": {"type": "Unigram", "unk_id": 12, "vocab": [[x, -1.0] for x in words]},
        "normalizer": {"type": "Replace", "pattern": {"String": " "}, "content": "\u2581"},
        "pre_tokenizer": None,
        "decoder": {"type": "Replace", "pattern": {"String": "\u2581"}, "content": " "},
    }


def parted(file):
    file["model"]["merges"] = []


LINES = "{% for m in messages %}<|{{ m.role }}|>\n{% generation %}{{ m.content }}{% endgeneration %}<|end|>\n{% endfor %}<|assistant|>\n"
SHORT = "{% for m in messages %}{{ m.role[0] }}:{{ m.content }}\n{% endfor %}a:"
NO_SYSTEM = "{% if messages[0].role == 'system' %}{{ raise_exception('no') }}{% endif %}" + toy.TEMPLATE
for more, why in (
    (dict(template=LINES, change=greedy), None),
    (dict(template=[{"name": "default", "template": NO_SYSTEM}]), None),
    (dict(template=None), None),
    (dict(template=PLAIN, bos_token_id=5), "takes 42"),
    (dict(template=SHORT), None),
    (dict(change=unigram), None),
    (dict(change=parted), "one token"),
    (dict(template=toy.TEMPLATE + "{{ strftime_now('%Y') }}"), "date"),
    (dict(template="{{ messages[-1].content }}"), "drops"),
    (dict(template="{% if %}"), "fails"),
    (dict(template=toy.TEMPLATE + "a" * 40), "room"),
    (dict(vocab_size=12), "lacks"),
    (dict(template=None, eos_token_id=None), "no control token"),
):
    with tempfile.TemporaryDirectory() as folder:
        found = text.refusal(made(folder := Path(folder), **more), 32, 9)
        assert found == why or why and found and why in found, (more, found)
        if not why:
            text.make(folder, folder / "text", 1249, 9)
            steer, held = samples.rows(chat := text.Chat(folder / "text"), length=256)
            rows = [*steer, *sum(held.values(), [])]
            assert (
                len(steer) == 8
                and len(rows) == 24 == len({*map(tuple, rows)})
                and all(len(x) == 256 and x[0] == chat.own_start for x in rows)
            )
steer, held = samples.rows(chat, ["No " * 20 + str(i) for i in range(60)], 64)
assert len(steer) == len(held["own"]) == 8 and 300 in steer[0] and 9 not in steer[0]
assert not {*samples.texts(0)["prose"]} & {*samples.texts(1)["prose"]}
assert "tokenizer.json is missing" in text.refusal(Path("/nowhere"))
assert choice(np.arange(21.0), {"seed": "00" * 32, "temperature": 1}, 0, np.array(table())) == 20
with tempfile.TemporaryDirectory() as folder:
    pieces = {
        "model": {"vocab": {"<s>": 0, "<0x0A>": 1, "\u2581a": 2}},
        "decoder": ["\u2581", "ByteFallback"],
        "added_tokens": [{"id": 0, "content": "<s>", "special": True}],
    }
    Path(folder, "tokenizer.json").write_text(json.dumps(pieces))
    assert text.spelled(Path(folder)) == {0: b"", 1: b"\n", 2: b" a"}
assert [
    *map(band, ("What is the capital of France?", "print(1)", "Wie geht es dir?", "\u0645\u0631\u062d\u0628\u0627"))
] == [3, 5, 5, 8]
print("ok")
