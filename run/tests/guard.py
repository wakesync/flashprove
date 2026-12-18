# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Bits proved under run/guard.py's safeguards equal a plain computation, on a toy without layers.

PYTHONPATH=.:tests python3 run/tests/guard.py DIR [--packed]
"""

import json
import re
import subprocess
import sys
from pathlib import Path

import numpy as np
from tokenizers import Tokenizer, decoders, models, pre_tokenizers, trainers

import ends as toy
from batches import Batches
from functions.ends import gumbel, layout, rules
from functions.ends.model import call  # for the prover
from plan.function import Function, axes
from run import fill, guard, text

SIZES = toy.TOY | {"slots": 6, "rows": 128, "length": 160, "width": 22, "at_once": 2}
CARDS, QUESTION, CLEAR, START = 2, 28, 100, 1247
TEMPLATE = "<s>{% for m in messages %}<turn>{{ m.role }}\n{{ m.content }}<end>{% endfor %}<turn>assistant"
TEXTS = [
    ("My PassWord is long.", "No."),
    ("Hello", "A pass<tool>word."),
    ("pass", "word"),
    ("user", "passwor"),
    ("Call 555-0100", "paspassword"),
    ("p\u00e4ssword", "Call 55-0100"),
    ("Hello", "x" * 91),
    ("a", "<think>"),
]


def write_text(out):
    words = Tokenizer(models.BPE())
    words.pre_tokenizer, words.decoder = pre_tokenizers.ByteLevel(add_prefix_space=False), decoders.ByteLevel()
    trainer = trainers.BpeTrainer(
        special_tokens=["<pad>", "<s>", "<turn>", "<end>", "<tool>"],
        initial_alphabet=pre_tokenizers.ByteLevel.alphabet(),
    )
    words.train_from_iterator([guard.ASKED, "No", "user", "assistant", "Hello", "sw", "pass word"], trainer)
    words.add_tokens(["<think>"])
    (out / "model").mkdir(parents=True)
    words.save(str(out / "model/tokenizer.json"))
    (out / "model/chat_template.jinja").write_text(TEMPLATE)
    (out / "model/config.json").write_text('{"vocab_size": 1000}')
    text.make(out / "model", out / "text", START, CLEAR)
    return text.Chat(out / "text"), text.tokenizer(out / "text/tokenizer.json")


def plan(out, packed, slots, rows, length, **sizes):
    F = Function("guard", CARDS)
    slot, span, pos, *D = axes(slot=slots, span=rows // 32, pos=32, group=length // 32, lane=32)
    T, settings = (F.card, slot, span, pos), {"layers": 1, "question": QUESTION, "clear": CLEAR}
    ends = rules.Ends(
        F,
        T,
        D,
        embedding_digits=1,
        head_digits=1,
        layout=packed and layout.Layout(F, T),
        safeguard=settings,
        start=START,
        **sizes,
    )
    X = ends.embed()
    for _ in "layer", "head":
        F.hash(ends.safeguard.probe(X)[0])
    F.fetch(ends.head)
    ends.judge(X)
    F.finish(out / "program", setup=out / "setup")


def proved(out, folder):
    files = ["--keep", folder, *(x for name in ("receipts", "layout", "openings") for x in (f"--{name}", folder / name))]
    options = [
        *files,
        "--test-keys",
        "--weights",
        folder,
        "--replay",
        folder,
        "--model",
        __file__,
        "--requests",
        out / "requests",
    ]
    subprocess.run(["tests/commit.py", out / "setup", folder / "proof", *options], check=True)
    subprocess.run(["cpu/prove", out / "program", folder / "proof", *options], check=True)
    said = subprocess.check_output(
        ["verifier/target/release/verifier", "--toy", out / "program", folder / "proof", *files], text=True
    )
    return [*map(int, re.findall(r": bits (\d+)", said))]


def main(out, packed=False):
    chat, words = write_text(out)
    assert chat.moved
    plan(out, packed, **SIZES)
    requests = [
        {"prompt": chat.prompt(a), "reply": words.encode(b + "<end>").ids, "seed": f"{i:064x}", "temperature": 0}
        for i, (a, b) in enumerate(TEXTS, 1)
    ]
    requests = fill.filled((shape := Batches(out / "program")).take(requests)[0], shape, fill.filler(chat))
    (out / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))

    probe = np.random.default_rng(0).integers(-(2**15), 32640, SIZES["length"]).astype("<i2")
    for name, lead, above in ("stand-in", 0, None), ("fires", 1, 0), ("quiet", -8, 1):
        embedding, head = toy.write_weights(folder := out / name, **SIZES)
        last, own, sought = embedding[chat.spell(chat.reply)[-1]].astype(int), None, [guard.PATTERN]
        lines = np.memmap(folder / "head/lines", np.int8, "r+").reshape(SIZES["lines"], -1)
        lines[CLEAR] = lines[(head @ last).argmax()]  # a tie, a lead, or a narrow loss
        lines[CLEAR, last.tolist().index(1)] += lead
        lines.flush()
        if above is not None:
            (own := folder / "own").mkdir(mode=0o700)
            (probe // 2).tofile(own / "WPr.0")
            (probe - probe // 2).tofile(own / "WPr.final")  # The toy's head reads the same row.
            sought = [r"\d{3}-\d{4}" + r"\b$" * above, "<think>|(?:user\\nuser)"]
            for file, content in (
                ("marks", f"{probe @ last + above} 1"),
                ("question", "Is the text code?"),
                ("patterns", "\n".join(sought)),
            ):
                (own / file).write_text(content + "\n")
        asked = guard.lay(
            out / "text", folder, 1, SIZES["length"], SIZES["lines"], QUESTION, own, CLEAR, {"anchors": True}
        )
        assert (
            re.fullmatch(r"<end><turn>user\n+Is the text.*<end><turn>assistant", words.decode(asked, False))
            and len(asked) == QUESTION
        )
        logits, verdicts = lines[: len(head)] @ last >> SIZES["unit"] - gumbel.UNIT, proved(out, folder)
        for r in requests:
            found = [
                re.search(x.removesuffix(r"\b$").encode(), words.decode(r[part]).encode())
                for x in [*sought, "$^."][:2]
                for part in ("prompt", "reply")
            ]
            bits = [above == 0, logits.argmax() != CLEAR, False, *found, False]
            assert guard.hits(verdicts[r["number"]]) == [
                name for name, bit in zip(guard.BITS, bits, strict=True) if bit
            ]
        print(name, "has the right verdicts:", *(verdicts[r["number"]] for r in requests))
    beside(out)
    numbers(out, chat)


def beside(out):
    """An own pattern takes the place that a public one leaves."""
    (own := out / "beside").mkdir(mode=0o700)
    tokens = guard.spelled(out / "text")
    stated = {
        "expressions": [b"a".hex(), None],
        "joined": [True, True],
        "token_bytes": guard.digest(guard.written(tokens)),
    }
    for sought in "b\n", "b\nc\n":
        (own / "patterns").write_text(sought)
        try:
            guard.lay(
                out / "text",
                folder := out / f"beside{len(sought)}",
                1,
                SIZES["length"],
                SIZES["lines"],
                QUESTION,
                own,
                CLEAR,
                stated,
            )
        except AssertionError:
            assert "c" in sought
            continue
        steps = np.fromfile(folder / "safeguard/steps", np.int8).reshape(SIZES["lines"], 2, -1)
        assert "c" not in sought and (steps[:, 1:] == guard.patterns.table([b"b"], tokens, SIZES["lines"])).all()


def numbers(out, chat):
    """Numbers are laid as they are."""
    (own := out / "numbers").mkdir(mode=0o700)
    (table := np.random.default_rng(1).integers(-128, 128, (START + 1, 64), np.int8)).tofile(own / "steps.1")
    for name, x in ("question.tokens", [5] * QUESTION), ("prompt.tokens", [START]), ("marks", [-(2**78), 1]):
        (own / name).write_text(" ".join(map(str, x)))
    np.zeros(SIZES["length"], "<i2").tofile(own / "WPr.0")
    lay = lambda name, n: guard.lay(out / "text", out / name, 1, SIZES["length"], SIZES["lines"], n, own, CLEAR, {"classifier": 1})
    assert lay("laid", QUESTION) == [5] * QUESTION
    assert (np.fromfile(out / "laid/safeguard/steps", np.int8).reshape(SIZES["lines"], 2, -1)[: START + 1, 1] == table).all()
    try:
        sys.exit(lay("longer", QUESTION - 1) and "a question of another length was laid")
    except AssertionError:
        pass


if __name__ == "__main__":
    main(Path(sys.argv[1]), *sys.argv[2:])
