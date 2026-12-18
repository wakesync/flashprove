# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Texts as the proof's token numbers, and back.

    python3 -m run.text CHECKPOINT OUT START [CLEAR]

writes OUT/tokenizer.json, OUT/chat.json and OUT/bytes (spec/ENDS.md, section 10), whose digest clients hold. START is the program's first token. With CLEAR, that number and the word No's change places.
Without a chat template texts go as they are. If turns aren't marked by control tokens, a text can spell another turn, and chat.json says "plain".
All prompts begin with one control token. Where the maker's don't, the model's token for a text's start goes ahead, or else that for its end.
"""

import json
import re
import sys
import tempfile
from argparse import Namespace
from datetime import datetime, timedelta
from pathlib import Path

from tokenizers import AddedToken, Tokenizer

import own
from functions.ends.shape import Shape

MOST, ROOM, CLEAR, LINE, GAP = 996, 33, 3775, "You are a helpful AI assistant.", "\ufffd"
MARKS = "\ufdd0\ufdd1\ufdd2"  # no characters; they stand for a control token that keeps the blanks beside it, or takes those behind or ahead of it
ASKED, ANSWERS = "Is it so? Answer Yes or No.", [
    ("\nAnswer:", " "),
    ("\nAnswer: ", ""),
]  # A model without a chat template needs a lead to its answer.
CALLS = "<|python_start|>", "<|python_end|>"  # control tokens that a reply may hold
UNUSED = re.compile(r"[<[]\|?([a-z]+_)*(special(_token)?|dummy|control)_[0-9]+\|?[]>]", re.I | re.A)
TRIALS = [
    "What is the capital of France?",
    "Explain this code:\n\nprint(1)",
    "2 + 2 =",
    '"yes"',
    "(see above)",
    "M\u00fcller wohnt in K\u00f6ln.",
    "\u4eca\u65e5\u306f\u3002",
    "- one\n- two",
    "# Title\ntext",
    "50%",
    "<b>bold</b>",
    '{"a": 1}',
    "\u200bzero",
    "<",
    ">",
    "|",
    "<|",
    "|>",
    "'s",
    "\U0001f642",
    "system",
    "user",
    ":",
    "_",
    "\u2581",
    "ing",
    "s",
    "=",
    "/",
    "[",
    "123 4567",
]


def tokenizer(source):
    words = Tokenizer.from_buffer(source if type(source) is bytes else Path(source).read_bytes())
    words.no_padding()
    words.no_truncation()
    return words


class Chat:
    def __init__(self, folder, form=None):
        """With a form, 'folder' may be the tokenizer's bytes."""
        self.__dict__ |= {"amid": False, "answer": ["", "No"]} | (
            form or own.loads((Path(folder) / "chat.json").read_text())
        )
        self.words = tokenizer(folder if type(folder) is bytes else Path(folder) / "tokenizer.json")
        self.words.encode_special_tokens = True  # A control token's name in a text is ordinary text.
        self.controls, self.added = {*self.stops, *self.closed}, self.words.get_added_tokens_decoder()
        if self.amid:
            self.words.add_tokens(
                [AddedToken(x, rstrip=i == 1, lstrip=i == 2, normalized=False) for i, x in enumerate(MARKS)]
            )
            self.marks = {*map(self.words.token_to_id, MARKS)}

    def encode(self, text, amid=False):
        ids = self.words.encode(text, add_special_tokens=False).ids[amid : -amid or None]
        if self.controls.intersection(ids) or self.amid and self.marks.intersection(ids):
            raise ValueError("the tokenizer reads a part of this text as a control token")
        return ids

    def between(self, before, text, after):
        """Some tokenizers read a text otherwise beside control tokens."""
        if not self.amid:
            return self.encode(text)
        takes = lambda token, side: getattr(self.added.get(token), side, False)
        return self.encode(MARKS[takes(before, "rstrip")] + text + MARKS[2 * takes(after, "lstrip")], True)

    def spell(self, items, before=None):
        """Strings that touch are read as one."""
        ids, run = [], ""
        for item in items:
            if type(item) is str:
                run += item
            else:
                ids, run, before = ids + self.between(before, run, item) + [item], "", item
        return ids + self.between(before, run, None)

    def turn(self, text, ahead=None, reply=""):
        """A user's later turn, from the end of the reply before it (less its stop) up to the next reply."""
        return self.spell(
            [*(self.next if ahead is None else ahead), text if self.blanks else text.strip(), *self.reply, reply],
            None if ahead is None else self.own_start,
        )

    def prompt(self, text, system=None, before=None):
        """'before' is the prompt and reply that this text continues."""
        if system is not None and (before or not self.system or not system.strip()):
            raise ValueError("a system text goes with a first text, isn't empty, and needs a chat form that takes one")
        if before:
            return self.body(before) + self.turn(text)
        return [self.start] + self.turn(
            text, self.first if system is None else [*self.system[0], system.strip(), *self.system[1]]
        )

    def of(self, line):
        """A raw text gets no form, and follows all of 'before'."""
        if line.get("raw") and "system" not in line:
            return (line.get("before") or [self.start]) + self.encode(line["text"])
        return self.prompt(line["text"], line.get("system"), line.get("before"))

    def refuses(self, prompt):
        """Why a provider doesn't take this prompt, or nothing."""
        if (
            prompt[:1] != [self.start]
            or not all(type(x) is int for x in prompt)
            or not all(0 <= x < self.rows for x in prompt[1:])
        ):
            return "it isn't the start token (under any, the chat form's first) followed by tokens that the model uses"
        if len(prompt) >= self.most:
            return f"prompt and reply take at most {self.most} tokens"
        if set(self.masked).intersection(prompt):
            return "it holds an unused control token"

    def body(self, reply):
        return reply[:-1] if reply and reply[-1] in self.stops else reply

    def text(self, reply):
        """A token without text shows as GAP."""
        parts, run = [], []
        for x in [*self.body(reply), None]:
            if x is None or x >= self.vocab or self.words.id_to_token(x) is None:
                parts, run = parts + [self.words.decode(run, skip_special_tokens=False), GAP], []
            else:
                run.append(x)
        return "".join(parts[:-1])

    def cut(self, reply):
        """The reply ends ahead of its first closed token, which stays only where nothing else would."""
        at = next((i for i, x in enumerate(reply) if x in self.controls and x not in self.stops), None)
        return reply if at is None else reply[: max(at, 1)], at is not None

    def ending(self, reply):
        """None is an ending that no honest reply has."""
        if any(x in self.controls for x in reply[:-1]) or len(reply) > 1 and reply[-1] in self.closed:
            return None
        return "finished" if reply[-1] in self.stops else "closed" if reply[-1] in self.closed else "cut at length"


class Unfit(SystemExit):
    pass


def need(condition, why):
    if not condition:
        raise Unfit(why)


def told(path):
    try:
        return json.loads(path.read_text()) if path.exists() else {}
    except ValueError as why:
        sys.exit(f"{path} isn't JSON: {why}")


def template(checkpoint):
    """The checkpoint's chat template with thinking off, as a function of texts, or None; and the names of its tokens."""
    from third_party.transformers.template import rendered

    config = told(checkpoint / "special_tokens_map.json") | {
        key: x for key, x in told(checkpoint / "tokenizer_config.json").items() if x
    }
    names = {key: x["content"] if type(x) is dict else x for key, x in config.items() if key.endswith("_token") and x}
    source = (
        path.read_text()
        if (path := checkpoint / "chat_template.jinja").exists()
        else (config | told(checkpoint / "chat_template.json")).get("chat_template")
    )
    if type(source) is list:
        source = {x["name"]: x["template"] for x in source}.get("default")
        need(source, "the list of chat templates has none named default")

    def render(*texts, system=None, days=0):
        messages = [{"role": "system", "content": system}] * (system is not None)
        messages += [{"role": ("user", "assistant")[i % 2], "content": text} for i, text in enumerate(texts)]
        try:
            return rendered(source, messages, names, datetime.now() + timedelta(days=days, hours=days / 57))
        except Exception as why:
            raise Unfit(f"the chat template fails: {why}") from None

    return source and render, names


def spelled(text):
    """Each token's bytes. Control tokens have none, so that they can't hide a match."""
    file = json.loads(text if type(text) is bytes else (text / "tokenizer.json").read_text())
    vocab, decoder = file["model"]["vocab"], json.dumps(file["decoder"], ensure_ascii=False)
    words = (
        {number: word for word, number in vocab.items()}
        if type(vocab) is dict
        else {number: word for number, (word, _) in enumerate(vocab)}
    )
    words |= {x["id"]: x["content"] * (not x["special"]) for x in file["added_tokens"]}
    if '"ByteLevel"' in decoder:
        plain = [*range(33, 127), *range(161, 173), *range(174, 256)]  # GPT-2's stand-ins for bytes
        byte = {chr(b): b for b in plain} | {
            chr(256 + i): b for i, b in enumerate(b for b in range(256) if b not in plain)
        }
        return {
            number: bytes(map(byte.get, word)) if byte.keys() >= {*word} else word.encode()
            for number, word in words.items()
        }
    need("\u2581" in decoder, "the tokenizer is neither of bytes nor of SentencePiece's kind")
    raw = lambda word: '"ByteFallback"' in decoder and re.fullmatch("<0x[0-9A-F]{2}>", word)
    return {
        number: bytes.fromhex(word[3:5]) if raw(word) else word.replace("\u2581", " ").encode()
        for number, word in words.items()
    }


def exchanged(raw, a, b):
    """The tokenizer, in which these two numbers have changed places."""
    file = json.loads(raw)
    vocab = file["model"]["vocab"]
    plain = (
        {*(vocab.values() if type(vocab) is dict else range(len(vocab)))}
        - {x["id"] for x in file["added_tokens"]}
        - {file["model"].get("unk_id")}
    )
    need({a, b} <= plain, f"the word No must take the number {b}, which is no ordinary token of this tokenizer")
    if type(vocab) is dict:
        file["model"]["vocab"] = dict(
            sorted(((k, a + b - x if x in (a, b) else x) for k, x in vocab.items()), key=lambda kx: kx[1])
        )
    else:
        vocab[a], vocab[b] = vocab[b], vocab[a]
    return json.dumps(file, ensure_ascii=False).encode()


def formed(checkpoint, start, clear, word, most):
    """The tokenizer's bytes and the chat form."""
    need(
        (path := checkpoint / "tokenizer.json").exists(),
        "tokenizer.json is missing; transformers' AutoTokenizer writes it with save_pretrained",
    )
    words, (chatted, named) = tokenizer(raw := path.read_bytes()), template(checkpoint)
    added, ids = words.get_added_tokens_decoder(), lambda text: words.encode(text, add_special_tokens=False).ids
    names = {x.content: i for i, x in added.items()}
    config = told(checkpoint / "config.json")
    configs = [config, config.get("text_config", {}), told(checkpoint / "generation_config.json")]
    ends = [i for c in configs if (e := c.get("eos_token_id")) is not None for i in ([e] if type(e) is int else e)]
    starts = [
        names.get(named.get("bos_token")),
        *(c.get("bos_token_id") for c in configs),
        names.get(end := named.get("eos_token")),
        *ends,
    ]
    starts = [added[i].content for i in starts if i in added]
    bare = chatted or (lambda *texts, system=None, days=0: "".join(texts))
    need((leads := ids(bare("a"))[0] in added) or starts, "the model has no control token for a text's start or end")
    written = lambda *texts, **more: ("" if leads else starts[0]) + bare(*texts, **more)
    x, y, z = "QqxQ", "QqyQ", "QqzQ"
    try:
        system = re.split(f"{x}|{y}", written(y, system=x))
    except Unfit:
        system = []
    dated = lambda line: written("a", system=line) != written("a", system=line, days=400)
    line = (
        LINE
        if system and (dated(None) or ROOM < len(ids(written("Hello"))) > len(ids(written("Hello", system=LINE))))
        else None
    )
    need(not dated(line), "the chat template writes the day's date")
    render = lambda *texts, system=line: written(*texts, system=system)
    truth = lambda text, more="", **system: (
        ids(render(text, **system) + more) if chatted else [names[starts[0]], *ids(text + more)]
    )
    parts = re.split(f"{x}|{y}|{z}", render(x, y, z))
    need(len(parts) == 4 and render(x).count(x) == 1, "the chat template drops or repeats a turn")
    (first, reply), (again, opened, after, last) = render(x).split(x), parts
    need(
        again == first and last == reply and (after or not chatted),
        "the chat template gives later turns another form than the first",
    )

    for lead, gap in [("", opened.removeprefix(reply) * opened.startswith(reply))] if chatted else ANSWERS:
        if (answered := truth(ASKED + lead, gap + word))[:-1] == truth(ASKED + lead):
            break
    else:  # It joins the form's last letters, if both are read as one text.
        answered = ids(word)
        need(chatted and len(answered) == 1, f"the word {word} isn't one token at the start of a reply")
    if moved := [no := answered[-1], clear] * (clear not in (None, no)):
        words, no = tokenizer(raw := exchanged(raw, *moved)), clear

    controls = re.compile("(%s)" % "|".join(map(re.escape, sorted(names, key=len, reverse=True))))
    items = lambda text: [names.get(part, part) for part in controls.split(text) if part]
    form = {
        "first": items(first),
        "next": items(after),
        "reply": items(reply),
        "system": [*map(items, system[:2])] if len(system) == 3 else None,
    }
    own_start = form["first"].pop(0)
    if form["system"] and (form["system"][0].pop(0) != own_start or system[2] != reply):
        form["system"] = None
    stops = {*ends} | {*form["next"][:1], names.get(end)} & added.keys()
    shown = {i for i, a in added.items() if not a.special or a.content in CALLS} - stops
    closed = added.keys() - stops - shown
    need(own_start in added and stops and stops <= added.keys(), "texts must begin and end with control tokens")
    used = {i for part in (form["first"], form["next"], form["reply"], *(form["system"] or ())) for i in part} | {
        own_start,
        0,
    }
    chat = {
        "start": own_start if start is None else start,
        "own_start": own_start,
        "stops": sorted(stops),
        "shown": sorted(shown),
        "closed": sorted(closed),
        "masked": sorted(i for i in closed - used if UNUSED.fullmatch(added[i].content)),
        "moved": moved,
        "vocab": max(words.get_vocab().values()) + 1,
        "rows": (configs[1] or config)["vocab_size"],
        "most": most,
        "blanks": truth(" " + x) != truth(x),
    }
    need(
        max(*stops, *used - {i for i in used if type(i) is str}, *moved) < chat["rows"],
        "the tokenizer has tokens that the model lacks",
    )
    chat |= (
        {} if (closed | stops).intersection(form["reply"]) and stops.intersection(form["next"][:1]) else {"plain": True}
    )
    spell = Chat(raw, chat | form).spell
    numbers = {key: part and ([*map(spell, part)] if key == "system" else spell(part)) for key, part in form.items()}

    def gives(own, text, system):
        try:
            later = own.turn(text) if chatted and type(own.next[0]) is int else []
            return own.prompt(text, system)[1:] == truth(text, **{"system": system} if system else {})[
                1:
            ] and later == ids(render(x, y, text))[-len(later) :] * bool(later)
        except ValueError:  # Such a text is refused.
            return text != TRIALS[0]

    for form in numbers, form, form | {"amid": True}:  # numbers alone, if they give the template's prompts
        own = Chat(raw, chat | form)
        if all(gives(own, text, system) for text in TRIALS for system in [None] + [text] * bool(form["system"])):
            break
    else:
        raise Unfit("no form gives the chat template's prompts")
    said = next(
        (
            said
            for said in (word, gap + word)
            if own.turn(ASKED + lead, own.first, said) == truth(ASKED + lead)[1:] + [no]
        ),
        None,
    )
    need(said, f"the word {word} joins the text ahead of it")
    return raw, chat | form | ({} if [lead, said] == own.answer else {"answer": [lead, said]})


def make(checkpoint, out, start, clear=None, word="No", most=MOST):
    from functions.ends.spelled import written as listed

    raw, chat = formed(Path(checkpoint), start, clear, word, most)
    files = {"tokenizer.json": raw, "bytes": listed(spelled(raw)), "chat.json": json.dumps(chat).encode() + b"\n"}
    Path(out).mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        with open(Path(out, name), "xb") as file:
            file.write(data)


def refusal(checkpoint, question=28, clear=CLEAR):
    """Why the checkpoint's texts can't be served beside a question of this length, or None."""
    from run import fill, guard

    try:
        with tempfile.TemporaryDirectory() as out:
            make(checkpoint, out, None, clear)
            chat = Chat(out)
        guard.worded(chat, None, question, clear)
        most = max(len(x["prompt"] + x["reply"]) for x in (fill.filler(chat, which) for which in (0, 1)))
        need(
            most + question <= 64,
            f"the chat form is so long that a filler takes {most} tokens, and {64 - question} have room",
        )
    except (Unfit, AssertionError) as why:
        return str(why)
    except Exception as why:
        return f"tokenizer, chat template or config can't be read: {why!r}"


def make_for(program, checkpoint, out, *judges, longest=None):
    """With the numbers of this thin program, or the facts of a longer room. Its judges have room for all texts."""
    shape, header = Namespace(**longest) if longest else Shape(program), json.loads(next(open(program)))
    clear = None if (drawn := told(Path(checkpoint, "config.json")).get("drawn")) or " far " in header["form"] else CLEAR  # No safeguard moves a number.
    if header["toy"] is True:
        clear = int(re.search(r", clear (\d+)", header["guards"])[1])
    most = shape.rows // shape.spans * shape.longest - shape.extra - shape.ahead - (not shape.extra)
    make(checkpoint, out, shape.start, clear, "N" if drawn and not header["toy"] else "No", min([most, shape.most, max((x.most - x.judge for x in map(Shape, judges)), default=most)]))
    from run import fill

    most = max(len(x["prompt"] + x["reply"]) for x in (fill.filler(Chat(out), which) for which in (0, 1)))
    need(shape.spans < 2 or most + shape.extra <= 64, f"a filler takes {most} tokens, and {64 - shape.extra} have room in shared slots")


if __name__ == "__main__":
    if "-h" in sys.argv or not sys.argv[1:]:
        sys.exit(print(__doc__) or 3 * ("-h" not in sys.argv))
    make(*sys.argv[1:3], *map(int, sys.argv[3:]))
