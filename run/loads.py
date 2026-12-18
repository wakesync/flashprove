# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Texts for run/ask.py, fixed ahead.

    python3 run/loads.py turn PROMPTS TEXT COUNT CLIENTS OUT [drawn]    a full turn: OUT/0 to OUT/CLIENTS-1; with drawn, none is greedy
    python3 run/loads.py sets OUT                               honest groups by language and kind: OUT/NAME

PROMPTS has a JSON string a line, or is - for the groups' texts. TEXT is SITE/text.
The prompts that leave room for
32 tokens repeat in their order, half of them greedy, and no reply has a limit of its own.
A group has 30 or more different texts, and comes once greedy and once drawn. All were typed by AI agents or come from Python's library;
none is a person's request.
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import own
from run import prompts as typed
from run.text import Chat

LANGUAGES = (
    """Spanish French German Portuguese Chinese Russian Japanese Polish Turkish Hindi Finnish Tagalog Kyrgyz Malagasy
Yoruba Zulu Somali Amharic Hausa Wolof Xhosa Pashto""".split()
)


def put(path, lines):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "x") as file:
        file.writelines(json.dumps({"text": text, "temperature": temperature}) + "\n" for text, temperature in lines)


def turn(prompts, text, count, clients, out, kind=None):
    assert kind in (None, "drawn")
    chat = Chat(text)
    fit = [
        x
        for x in (sum(groups().values(), []) if prompts == "-" else map(json.loads, open(prompts)))
        if len(chat.prompt(x)) <= chat.most - 32
    ]
    lines = [(fit[j % len(fit)], 1 if kind else (j % len(fit) * 5 // 4 + j // len(fit)) % 2) for j in range(int(count))]
    for k in range(int(clients)):
        put(Path(out) / str(k), lines[k :: int(clients)])


def groups():
    texts = {
        path.name: [x.replace("\\n", "\n") for x in path.read_text().splitlines() if x and x[0] != "#"]
        for path in sorted((Path(__file__).parent / "texts").iterdir())
    }
    topics, english = texts.pop("topics"), [text for text, _ in typed.english()]
    texts |= {
        "code": english[:32],
        "asks": typed.ASKS,
        "pages-and-sums": english[32:45] + typed.THOUGHT,
        "forty-languages": [f"In {name} only: {topics[i % len(topics)]}." for i, name in enumerate(typed.LANGUAGES)],
    }
    return texts | {
        "in-" + name.lower(): [f"In {name} only: {topic}." for topic in topics] for name in ["English", *LANGUAGES]
    }


def sets(out):
    for name, group in groups().items():
        assert len(set(group)) == len(group) >= 30
        for temperature, kind in enumerate(("greedy", "drawn")):
            put(Path(out) / f"{name}-{kind}", [(text, temperature) for text in group])


if __name__ == "__main__":
    if "-h" in sys.argv or not sys.argv[1:]:
        own.usage(__doc__)
    {"turn": turn, "sets": sets}[sys.argv[1]](*sys.argv[2:])
