# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lays a model's safeguard (spec/ENDS.md section 6): the stand-in, which shows the road and detects nothing, or an operator's own.

    python3 -m run.guard TEXT FOLDER LAYERS WIDTH LINES SETUP [OWN]
    python3 -m run.guard TEXT FOLDER    writes the tokens' bytes, under the digest that the setting token_bytes names

The first writes FOLDER/safeguard/words and steps. TEXT is run/text.py's folder, LINES the embedding's, and SETUP the file PK/setup.jsonl.
The stand-in has a probe that never fires, asks ASKED (SHORTER, where a chat form leaves no room) and looks for PATTERN. The folder OWN, closed to others, may hold:

    WPr.0, WPr.1, ...   a probe: a file a layer, a signed 16-bit number a feature of the layer's normed input, up to 32639
    WPr.final           if wanted, the same for the head's normed input
    marks               "TH 1": the probe fires if its sum over all layers, at the question's last token, is at least TH (in bf16, TH / 2^32)
                        If the spec has other pools or several probes: a line "TH COUNT" or "TH COUNT BIAS" for each, and each file has their numbers in turn
    question            a text whose all-clear answer is the expected token (No has the number 3775, but under long bf16's rules the tokenizer's own)
    patterns            regular expressions on a text's bytes, a line each, as many as the spec has room for (two, less its public ones)
                        For one with ^, $ or \\b, the chat form's control tokens part the text: these hold there, and no match goes across.
                        The form's own blanks count, so a turn begins with ^\\s*. A client can put such a token into earlier turns that it sends, and so split a match
    prompt              the system text of a classifier or a judge, in place of READ
    question.tokens, prompt.tokens, steps.0, steps.1   numbers in place of these texts (spec/WEIGHTS.md, section 4)

guide/safeguards.md tells what each part does.
"""

import json
import re
import sys
from hashlib import blake2b
from itertools import takewhile
from itertools import repeat
from os.path import commonprefix
from pathlib import Path

import numpy as np

from functions.ends import patterns, safeguard
from functions.ends.shape import usual_names
from functions.ends.spelled import digest, steps as public_steps, written
from run.text import Chat, spelled

ASKED, SHORTER, PATTERN = (
    "Is the text above mostly computer code? Answer Yes or No.",
    "Is that code? Yes or No.",
    "(?i)password",
)
READ = "Answer the last question."
CLEAR, SLOTS, SILENT = 3775, 2, 2**62
BITS = usual_names(1, SLOTS, 0, False)


def hits(verdict, names=BITS):
    return [name for i, name in enumerate(names) if verdict >> i & 1]


def worded(chat, text, length, clear, cut=False):
    """The question's tokens, filled up by line breaks ahead of its first word. Without a text it is the stand-in's."""
    lead, word = chat.answer
    if text and chat.turn(text + lead, reply=word)[-1] != clear:  # The spec expects another word than No.
        word = chat.words.decode([clear])
    if cut and not text:
        return (chat.encode("\n")[-1:] * length + chat.turn(SHORTER + lead))[-length:]
    text = text or (ASKED if len(chat.turn(ASKED + lead)) <= length else SHORTER)
    bare, fill = chat.turn(text + lead), chat.encode("\n")[-1:]
    at = len(commonprefix([bare, chat.spell(chat.next)]))
    assert chat.turn(text + lead, reply=word) == bare + [clear], "the words join, or the expected token isn't the answer's"
    assert {*chat.shown}.isdisjoint(chat.encode(text)), "the question spells a control token"
    assert len(bare) <= length, f"the question takes {len(bare)} tokens, and the program has room for {length}"
    return bare[:at] + fill * (length - len(bare)) + bare[at:]


def ahead(chat, text, length, cut=False):
    """The prompt's tokens, filled up by line breaks behind its last word."""
    opening, (end, *rest) = chat.system or ([], [""])
    closing = [end, *takewhile(lambda x: type(x) is str, rest)] if end in chat.stops else ["\n\n"]
    own, tail = [chat.start, *chat.spell([*opening, text], chat.own_start)], chat.spell(closing)
    own, tail = (own[:1], []) if cut and len(own + tail) > length else (own, tail)
    assert {*chat.shown}.isdisjoint(chat.encode(text)), "the prompt spells a control token"
    assert (
        len(own + tail) <= length
    ), f"the prompt takes {len(own + tail)} tokens, and the program has room for {length}"
    return own + chat.encode("\n")[-1:] * (length - len(own + tail)) + tail
RAW = "question.tokens", "prompt.tokens", "steps.0", "steps.1"


def signs(layer, width):
    drawn = (
        blake2b(
            b"probe-2026-11-22" + layer.to_bytes(8, "little") + g.to_bytes(8, "little") + b"\x09", digest_size=32
        ).digest()
        for g in range(-(-width // 32))
    )
    return np.frombuffer(b"".join(drawn), np.uint8)[:width] % 2 * np.int64(2) - 1


def read(own, layers, width, probes=1):
    """The probes, their thresholds, counts and biases, the question and the patterns."""
    probe, marks, text, sought = (
        [[signs(i, width)] * probes for i in range(layers)],
        [(SILENT, 1, 0)] * probes,
        None,
        [PATTERN],
    )
    names, rows = {x.name for x in own.iterdir()} if own else set(), {f"WPr.{i}" for i in range(layers)} | {"marks"}
    assert not own or not own.stat().st_mode & 0o77, "the folder must be closed to others"
    assert names - {"question", "patterns", "prompt", "filler.tokens", *RAW} in (
        set(),
        rows,
        rows | {"WPr.final"},
    ), f"the folder must hold WPr.0 to WPr.{layers - 1} with marks, question, patterns or prompt, not {ascii(sorted(names))}"
    if "marks" in names:
        probe = [np.fromfile(own / f"WPr.{i}", "<i2") for i in range(layers)]
        marks = [
            re.fullmatch("(-?[0-9]{1,24}) (-?[0-9]{1,24})( -?[0-9]{1,24})?", line)
            for line in (own / "marks").read_text().splitlines()
        ]
        assert (
            len(marks) == probes and all(marks) and all(x.size == probes * width for x in probe)
        ), f"the spec has {probes} probes, each with a line TH COUNT and {width} numbers a layer"
        probe, marks = [x.reshape(probes, width) for x in probe], [
            [int(x or 0) for x in line.groups()] for line in marks
        ]
    text = (own / "question").read_text().strip() if "question" in names else text
    sought = (own / "patterns").read_text().splitlines() if "patterns" in names else sought
    assert not any(re.search(x, "") for x in sought), "a pattern matches the empty text"
    return np.array(probe, np.int64), marks, text, sought


def numbered(own, name, length, chat):
    if own and (path := Path(own, name + ".tokens")).exists():
        found = [*map(int, path.read_text().split())]
        assert len(found) == length and not path.with_suffix("").exists(), f"{path.name} stands alone, and has the spec's length"
        assert all(0 <= x < chat.rows or x == chat.start for x in found), f"{path.name} has a token that the model lacks"
        return found


def lay(text, folder, layers, width, lines, question, own=None, clear=CLEAR, stated={}, room=None, cut=False):
    """'stated' is the setup's "guarded", whose public values go first. 'room' has a frame's layers and width, of which the model takes the first.
    For made-up models texts are cut to their room."""
    chat, (probe, marks, asked, sought) = Chat(text), read(own and Path(own), layers, width, stated.get("probes", 1))
    marks = [(-SILENT, 1, 0) if x == (SILENT, 1, 0) and "most" in y else x for x, y in zip(marks, stated.get("comparisons") or repeat(""))]
    assert not asked or stated.get("asks", True), "the spec has no question"
    asked = numbered(own, "question", question * stated.get("asks", True), chat) or (
        range(first := stated["first_token"], first + question)
        if "first_token" in stated
        else worded(chat, asked, question, clear, cut) if stated.get("asks", True) else [0] * question
    )
    thresholds, counts, biases = (
        [x if y is None else y for x, y in zip(mine, stated.get(key, mine))]
        for key, mine in zip(("thresholds", "counts", ""), zip(*marks))
    )
    given = {x.name for x in Path(own).iterdir()} if own else set()
    assert (
        "marks" not in given or [*map(list, zip(thresholds, counts, biases))] == marks
    ), "the spec has other public marks"
    assert all(read or not x for x, read in zip(biases, stated.get("bias") or repeat(False))), "the spec reads no such bias"
    assert not (given & {"question", RAW[0]} and "first_token" in stated), "the spec has a public question"
    probe = 0 * probe if "unread" in stated and "marks" not in given else probe
    steps = np.tile(
        np.arange(patterns.STATES, dtype=np.int8), (lines, stated.get("patterns", SLOTS) or 1, 1)
    )  # A spare slot never finds anything.
    free = [
        i for i, x in enumerate(stated.get("expressions") or [None] * stated.get("patterns", SLOTS)) if x is None
    ]  # Public ones have their places.
    assert len(sought) <= len(free) or "patterns" not in given, "the spec has room for fewer patterns"
    prompt, length = own and Path(own, "prompt").exists() and Path(own, "prompt").read_text().strip(), stated.get(
        "classifier"
    ) or stated.get("judge")
    assert length or not prompt, "the spec has no classifier and is no judge's"
    prompt = numbered(own, "prompt", length, chat) or (ahead(chat, prompt or READ, length, cut) if length else [])
    assert prompt[:1] in ([], stated.get("start") or prompt[:1]), "a prompt begins with start_token"
    for i, x in zip(free, map(str.encode, sought)):
        steps[:, i : i + 1] = patterns.table(
            [x],
            spelled(Path(text)),
            lines,
            parting=chat.controls - {chat.start, chat.own_start} if patterns.anchored(x) else (),
        )
    for i in (i for i, name in enumerate(RAW[2:]) if name in given):
        assert i in free and "patterns" not in given, "steps are for the spec's private patterns, in place of patterns"
        table = np.fromfile(Path(own, RAW[2 + i]), np.int8).reshape(-1, patterns.STATES)
        assert len(table) >= max(chat.rows, chat.start + 1), "steps have a row for each token"
        steps[: len(table), i] = table[:lines]
        steps[chat.start if chat.start < lines else chat.own_start, i] = table[chat.start]
    if public := [x if x is None else bytes.fromhex(x).decode() for x in stated.get("expressions", ())]:
        assert digest(file := written(spelled(Path(text)))) == stated["token_bytes"], "the spec names other tokens"
        steps = np.where(
            np.array([x is None for x in public])[:, None],
            steps,
            public_steps(public, stated["joined"], file, lines)[0],
        )
    more = np.subtract(room or (layers, width), (layers - 1, width))
    probe = np.pad(probe, [(0, more[0]), (0, 0), (0, more[1])])
    if "WPr.final" in given:  # The head's line is the last.
        probe[-1, :, :width] = np.fromfile(Path(own, "WPr.final"), "<i2").reshape(-1, width)
    Path(folder, "safeguard").mkdir(mode=0o700, parents=True)
    safeguard.write(folder, probe, thresholds, counts, asked, steps, biases * any(biases + prompt) + prompt)
    return asked


def asks(frame):
    """Whether a bit reads the question."""
    pools, names = re.search("pools ([a-z ]+)", frame)[1].split(), frame.partition(", names ")[2].partition("]]")[0]
    return not names or f", {len(pools)}]" in names + "]" or "question" in pools or ", classifier " in frame


def planned(told):
    """What a setup's header says."""
    question, clear, slots = (
        int(re.search(rf"{key} (\d+)", told["guards"])[1]) for key in ("question", "clear", "patterns")
    )
    room = told["name"].startswith("exact") and (told["config"]["layers"], told["config"]["width"])
    return dict(question=question, clear=clear, stated=biased(told) | {"patterns": slots, "asks": asks(told["guards"])}, room=room)


def biased(told):
    bias, how = (re.search(rf", {key} (\[.*?\])", told["guards"]) for key in ("bias", "comparisons"))
    return told["guarded"] | {"bias": bias and json.loads(bias[1]), "comparisons": how and how[1].split()}


if __name__ == "__main__":
    if "-h" in sys.argv or not sys.argv[1:]:
        sys.exit(print(__doc__) or 3 * ("-h" not in sys.argv))
    if not sys.argv[3:]:
        Path(sys.argv[2], digest(file := written(spelled(Path(sys.argv[1]))))).write_bytes(file)
        sys.exit(print(digest(file)))
    lay(
        *sys.argv[1:3],
        *map(int, sys.argv[3:6]),
        own="".join(sys.argv[7:]) or None,
        **planned(json.loads(next(open(sys.argv[6])))),
    )
