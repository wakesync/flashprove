# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""What keys name: commit keys read their own block alone, the road reads the examples alike and its lists name them, and a key with other texts is refused.

python3 tests/keys.py DIR
"""

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(ROOT := Path(__file__).resolve().parent.parent))
from plan.pinned import PINS
from run import examples
from statement import guards, joined, keys, spec, specified


def texts(plan):
    return specified.texts(*examples.listed(plan))


def rated(plan):
    return str(spec.start(examples.listed(plan)[0])).replace("any", "null") + " " + " ".join(keys.digest(x) for name, x in texts(plan).items() if name in ("model", "prove"))


def road(own, kit, odd={}, **changes):
    """Whether it takes facts that follow from these texts. It then misses the commitments."""
    (s, _), names = keys.read(own), keys.named_keys(spec.read(own["par"]))
    facts = keys.digests(own | odd) | dict(zip(("grades", "hottest", "extra", "ahead"), (*spec.listed(s.blocks), *guards.lengths(s))))
    facts |= dict(bits=guards.revealed(s), judge=0, judges=joined.judges(own), policy=joined.policy(own), score=1)
    facts |= dict(spans=1 + ("= shared" in own["par"]), far="program" in own["par"] or None)
    facts |= dict(start=None if (x := spec.start(s)) == "any" else x, vocabulary=spec.get(s.families[0].fields, "vocab"))
    files = own | odd | dict(facts=json.dumps(dict(rooms=dict.fromkeys(names, 1))))
    for name, key in names.items():
        text = keys.key_file(own | odd | changes, name)
        facts |= dict(slots=spec.get(key, "slots"), most=spec.get(key, "length") - sum(guards.lengths(s)))
        files |= {f"{name}.spec".lstrip("."): text, f"{name}.facts".lstrip("."): json.dumps(facts | dict(states=spec.hashed(text.encode())))}
    kit.mkdir()
    [(kit / name).write_text(x) for name, x in files.items()]
    (ids := kit.with_suffix(".ids")).write_text("{}")
    words = sys.executable, ROOT / "check.py", kit, ids, ROOT / "examples/stored/given", "--once"
    return b"commitment must be given" in subprocess.run(words, capture_output=True).stdout


if __name__ == "__main__":
    top = Path(sys.argv[1])
    for path in ROOT.glob("client/src/road/[et]*.txt"):
        assert all(own == rated(plan) for own, plan in re.findall(r"score 1 (.*) # (.*)", path.read_text())), path
    frames = {}
    for plan in examples.plans():
        own = texts(plan)
        assert (rated(plan) in (ROOT / "client/src/road/edges.txt").read_text()) >= (plan in PINS), plan
        frames.setdefault(own["model"], set()).add(keys.states(own)["model"])
        names = keys.named_keys(spec.read(own["par"]))
        assert len({keys.key_file(own, name) for name in names}) == len(names)
        assert all(keys.states(own, name) == keys.states(own | {"par": keys.linked(own["par"], 100)}, name) for name in names)
        assert road(own, top / plan), plan
        assert "prove" not in own or not road(own, top / f"{plan}-more", {"prove": own["prove"] + "PASSED\n"})
    assert all(len(x) == 1 for x in frames.values()), "a model has two commit keys"
    own = texts("fastest")
    other = own | {"constraints": own["constraints"].replace("320", "256")}
    assert [x == y for x, y in zip(*(keys.states(x, "").values() for x in (own, other)))] == [True, False, False]
    judge = f"j = Judge(model = file(0x{'0' * 64}), max_input = 64, prompt_length = 9, question_length = 3, expect = 9)\n  flag = j or piece\n  reveal = [j, flag, "
    other = own | dict(constraints=own["constraints"].replace("reveal = [", judge), par=own["par"].replace("  shown", "  judge_key = Key(length = 64, slots = 8)\n  shown"))
    assert keys.states(own) == keys.states(other) and keys.states(own, "") != keys.states(other, "")
    other = {name: spec.canonical(spec.read(x)) for name, x in other.items()}
    assert road(other, top / "judged") and road(other | {"par": keys.linked(other["par"], 100)}, top / "linked")
    assert not road(own, top / "slots", par=own["par"].replace("344", "336"))

    assert specified.texts(*keys.bound(stored := ROOT / "examples/stored/kit")) == texts("toy")
    for i, (names, old, new) in enumerate(
        [
            ("model spec", "5e5", "5e4"),
            ("constraints spec", "expect = 9", "expect = 8"),
            ("constraints", "320", "256"),
            ("par spec", "work = 4", "work = 5"),
            ("par", "renewals]", "renewals, roots]\n  linked = 5"),
            ("par", "  work", "   work"),
            ("facts", '"policy": null', '"policy": "piece"'),
            ("facts", '"most": 61', '"most": 62'),
            ("proof.thin facts", "question 3", "question 2"),
            ("guard.thin", "generator 1", "generator 2"),
            ("guard-link.thin", '"safeguard":', '"guards":'),
            ("link.thin", "laid as ", "laid as 0"),
            ("ranges.thin", "ints 1", "ints 2"),
        ]
    ):
        shutil.copytree(stored, kit := top / str(i))
        [(kit / x).write_text((kit / x).read_text().replace(old, new, 1)) for x in names.split()]
        try:
            sys.exit(keys.bound(kit) and f"taken: {new}")
        except spec.Error as why:
            print(why)
    print("ok")
