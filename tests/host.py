# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Records follow from canonical texts, without examples/ and plan/pinned.py; frames fit their served models. python3 tests/host.py [frames]"""

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from functions.menu import classes, look
from run import examples
from statement import derive, schemes, spec, specified

given = {x: examples.listed(x) for x in examples.plans() if ("public" in x) == ("frames" in sys.argv) and not re.match("fastest-[8a-z]", x)}
given = {name: x for name, x in given.items() if not schemes.missing(x[0])}  # Fastest's constants may be left out.
found = {name: json.dumps(derive.derive(*x)) for name, x in given.items()}
sys.modules["plan.pinned"] = None
sys.addaudithook(lambda event, words: event in ("open", "os.scandir", "os.listdir") and "examples" in str(words[0]) and sys.exit(f"read: {words[0]}"))
for name, (s, par) in given.items():
    *own, par = specified.texts(s, par).values()
    assert json.dumps(derive.derive(spec.whole("".join(own), s.files), spec.read(par))) == found[name], name
    if "public" in name:
        [family] = (c := json.loads(found[name])["frame"])["families"]
        look.count_budgets(c, next(x for x in classes.served(c) if x["family"] == family))
    elif name == "hidden-128K":
        for old, new, said in ("<= 48", "<= 46", "multiples of 4"), (r"256 <= (v\d+) <= 8192 step 256", r"384 <= \1 <= 7680 step 384", "expert.hidden"), (r"  require weights.*\n", "", "weights"), (r"  require activations.*causal_weight = 4.*\n", "", "32768"):
            try:
                sys.exit(f"taken: {derive.derive(spec.whole(re.sub(old, new, ''.join(own)), s.files), spec.read(par)).keys()}")
            except spec.Error as why:
                assert said in str(why), why
    elif name == "hidden":  # A toy's host and cards don't move a class's lines.
        c, bare = json.loads(found[name])["frame"], s._replace(requires=())
        free = {key: x for key, x in c.items() if key != "require"}
        for text, cards, host in (s, 4, free), (s, 4, c), (bare, 8, c), (bare, 8, free):
            toy = re.sub(r"work = \d+", "work = 12", par.replace("proofs =", f"cards = {cards}, toy = true, proofs ="))
            try:
                assert derive.derive(text, spec.read(toy), host) and (text, cards, host) == (bare, 8, free)
            except spec.Error as why:
                assert "require" in str(why) and (text, cards, host) != (bare, 8, free), why
print("ok")
