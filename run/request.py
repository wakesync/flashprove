# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A verifier's own requests in tokens, for one proof without the service.

    python3 run/request.py ask TEXT COMMITMENTS FILE ASKED [--limit 256] [--raw] [--hands SHEET]    writes a request for each line of FILE, for the provider's run/reply.py
    python3 run/request.py take TEXT COMMITMENTS ASKED REPLIES REQUESTS             takes nothing but replies and shares from the provider's file, shows them, and writes check.py's REQUESTS

TEXT is the folder "text" of the site, with tokenizer and chat form. COMMITMENTS is check.py's file, which you hold ahead of the requests and give to all three calls. It has the folder's digest as "text". A fresh seed keeps older proofs out. ASKED and REQUESTS are new files.
Requests are greedy, or with --hands sampled at temperature 1, under a seed that neither side picks alone. SHEET comes from the provider (run/seeds.py). Both calls leave notes in ~/.local/state/proved-inference/asks, by which check.py knows these requests, all together, as your own under these commitments, with the first replies that came. To decline or fail a whole file is a further try for the provider, so the last line counts such files under this model, and behind a no or an alarm no file with hands passes.
Check these with --text TEXT and --exact, but without --exact under keys of long bf16, where vLLM writes (run/reply.py).
"""

import json
import os
import re
import sys
from functools import cache
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parent.parent)
from own import STATE, No, handed, loads, private, usage
from record import tagged
from run import seeds
from run.ask import TEXT, add, lines, text_sum
from run.board import HEX, hashed
from run.text import Chat


def seed(fresh, pins):
    return fresh + hashed(fresh, sorted(pins.items()))[:32]


def names(requests, pins):
    """Of pins, requests and replies, as in client/src/road/client.rs."""
    keys = lambda r: ("hand", "mine" if "hand" in r else "seed", "temperature", "limit", "stops", "prompt")
    own = [pins.get(key) for key in ("weights", "root", "safeguard", "kit", "text")]
    own += sorted(f"judges {key} {x}" for key, x in pins.get("judges", {}).items())
    parts = own, [r.get(key) for r in requests for key in keys(r)], [r.get("reply") for r in requests]
    return [tagged(" ".join(map(json.dumps, x)).encode()) for x in parts]


def theirs(path):
    """The provider's file. No link at its name is followed."""
    return handed(Path(path).absolute().parent, Path(path).name) or b""


def note(*rows):
    with notes.open("a") as file:
        print(*rows, sep="\n", file=file)


def asked(chat, text, limit, raw, pins={}, hand=None):
    if why := chat.refuses(prompt := chat.of({"text": text, "raw": raw})):
        raise No(why)
    limit = min(limit, chat.most - len(prompt))
    own = seed(os.urandom(16).hex(), pins)
    drawn = {"hand": hand, "mine": own, "temperature": 256} if hand else {"seed": own, "temperature": 0}
    return {"prompt": prompt, **drawn, "limit": limit, "stops": chat.stops}


def take(chat, own, replies, pins):
    if any(x != seed(x[:32], pins) for x in (r.get("mine") or r["seed"] for r in own)):
        raise No("the requests were written under other commitments")
    given = [*map(loads, replies.splitlines())]
    if len(given) != len(own) or not all(
        type(x) is dict and type(y := x.get("reply")) is list and y and all(type(n) is int and 0 <= n < chat.rows for n in y)
        for x in given
    ):
        raise No("the replies don't fit the requests")
    if not all(chat.ending(y := x["reply"]) and all(n < chat.vocab and chat.words.id_to_token(n) for n in chat.body(y)) for x in given):
        raise No("a reply holds a control token, or one without text")
    for r, share in ((r, str(x.get("share"))) for r, x in zip(own, given) if "hand" in r):
        if not (HEX(share) and seeds.fits(r, share)):
            raise No("a share doesn't fit its hand")
        r.update(share=share, seed=seeds.seed(pins.get("root") or pins["weights"], r, share, r["prompt"]))
    return [r | {"reply": x["reply"]} for r, x in zip(own, given)]


if __name__ == "__main__":
    words = [x for x in sys.argv[1:] if x != "--raw"]
    limit, sheet = (words.pop(words.index(x) + 1) if x in words[:-1] else None for x in ("--limit", "--hands"))
    limit = int(limit) if (limit := limit or "256").isdecimal() and int(limit) else usage(__doc__)
    words = [x for x in words if x not in ("--limit", "--hands")]
    len(words) == dict(ask=5, take=6).get("".join(words[:1])) or usage(__doc__)
    task, text, pins, *files, out = words
    try:
        pins = {dict(model="weights", safeguards="safeguard", vk="kit").get(key, key): x for key, x in loads(Path(pins).read_text()).items() if key != "vouched"}
        if not pins.keys() & {"weights", "root"}:
            raise No("the model's commitment must be given first")
        if (text := Path(text).resolve()).name != "text" or text_sum(text, once := cache(handed)) != pins.get("text"):
            raise No(f"{text} doesn't have the given digest")
        if os.path.lexists(out):
            raise No(f"{out} exists")
        words, form = (once(text.parent, x) for x in TEXT[:2])
        chat, _ = Chat(words, loads((form or b"").decode())), (notes := private(STATE) / "asks").touch(mode=0o600)
        if task == "ask":
            texts, known = [x.removesuffix("\n") for x in Path(*files).open()], notes.read_text()
            hands = [x for x in dict.fromkeys(theirs(sheet).decode().split()) if f"hand {x}" not in known] if sheet else [None] * len(texts)
            if len(hands) < len(texts) or sheet and not all(map(HEX, hands)):
                raise No("the sheet is malformed, or its hands are used up")
            own = [asked(chat, x, limit, "--raw" in sys.argv, pins, hand) for x, hand in zip(texts, hands)]
            note("asked {} {} {}".format(pins.get("root") or pins["weights"], *names(own, pins)), *(f"hand {r['hand']}" for r in own if sheet))
            add(Path(out), own)
            [print(f"limit {r['limit']}:", ascii(chat.text(r["prompt"]))) for r in own]
        else:
            _, ask, replies = names(own := take(chat, lines(Path(files[0])), theirs(files[1]), pins), pins)
            if (known := re.findall(f"^taken {ask} (.*)", notes.read_text(), re.M)) and known != [replies]:
                raise No("other replies to these requests were taken before")
            known or note(f"taken {ask} {replies}")
            add(Path(out), own)
            [print(ascii(chat.text(r["reply"]))) for r in own]
    except (No, OSError, ValueError) as why:
        sys.exit(print(f"Nothing is written: {why}") or 3)
