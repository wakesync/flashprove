# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""What a spec gives on requests, without keys or proofs (reference/README.md).

    ./fp eval MODEL [CONSTRAINTS] [PAR] WEIGHTS REQUESTS [--words PATH] [--judge WEIGHTS] [--files DIR] [--gaps] [--ranges] [--lean KLE]

WEIGHTS has what a provider commits, as SITE/private/weights, and is taken on trust, and REQUESTS the lines of spec/ENDS.md, section 1. The files that the texts name lie beside them, or in DIR. A toy needs PAR.
Private sizes and numbers in int are in PATH.words, with PATH.names and PATH.axes, where PATH is the member's commit program, as SITE/private/programs/own/ranges.jsonl.
--ranges first tests weights and words in int, also a judge's, against the ranges of spec/semantics/.
--lean also runs the definition in Lean, by its program kle, on a copy of the weights among the temporary files, and says no if it gives another line. It is for small models.
It prints for each request the best listed score (null for a part that no level covers), the revealed bits and a digest of the logits at the reply's tokens. The exit code is 1 for a no, and 3 if something is missing. The prover names E = 1 only at a stop token, so a proof may have 0 where this prints 1.
"""

import argparse
import json
import os
import sys
from contextlib import redirect_stdout
from hashlib import blake2b

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")  # The files have threads of their own.
from reference import bf16, constraints, int_transformer, lean, ranges
from reference.member import member, run
from reference.opening import Opening
from statement import schemes, specified
from statement.arrays import Missing
from statement.derive import is_toy
from statement.spec import get, of_kind, start


def missing(what):
    print("MISSING:", what, file=sys.stderr)
    sys.exit(3)


class Served:
    """A spec with the opened commitments."""

    def __init__(self, s, weights, words=None):
        if not words and dict(s.families[0].fields[2]).get("range_check", get(s.families[0].fields, "numerics")) not in ("keygen", "bf16"):
            missing("this model takes --words, as SITE/private/programs/own/ranges.jsonl")
        self.model = member(s, opening := Opening(weights, words))
        self.opening, self.block = opening, constraints.Block(s, opening, self.model["depth"] + 1)
        self.rule, self.start = next(iter(of_kind(s.blocks, "Scored").values()), None), start(s)

    def run(self, tokens):
        return run(self.model, tokens)

    def judged(self, request, start, judge):
        """As a judge of another model's request."""
        (first, *x), own = request["prompt"] + request["reply"], constraints.Judge(judge, self.opening, self.model["depth"] + 1)
        text = [*own.prompt, first if "any" in (start, get(judge, "start_token")) else get(judge, "start_token"), *x, *own.question]
        if len(text) > get(judge, "max_input") or max(text) >= self.model["vocab"]:
            return 1
        return int(self.run(text).logits([len(text) - 1])[0].argmax()) != get(judge, "expect")

    def says(self, r, judge=None):
        under = lambda n, *x: all(type(y) is int and 0 <= y < n for y in x)
        match r:
            case {"prompt": [first, *_], "reply": [_, *_], "seed": str(seed), "temperature": T} if (
                under(self.model["vocab"], *r["prompt"], *r["reply"])
                and under(1 + (get(self.rule, "max_temperature") if self.rule else 0), T)
                and self.start in ("any", first)
                and len(seed) == 64 and bytes.fromhex(seed).hex() == seed
            ):
                pass
            case _:
                raise ValueError("the spec doesn't take this request")
        run, digest = self.run(self.block.text(r)), blake2b(digest_size=16)
        gaps = constraints.gaps(run, r, lambda logits: digest.update(repr(logits.tolist()).encode()))
        return dict(
            score=self.rule and constraints.best_score(self.rule, gaps),
            bits=self.block.bits(r, run, self.run, lambda x: judge.judged(r, self.start, x)),
            logits=digest.hexdigest(),
            gaps=gaps,
        )


def main():
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("paths", nargs="+")
    [*map(parser.add_argument, ("--words", "--judge", "--files", "--lean"))]
    parser.add_argument("--gaps", action="store_true")
    parser.add_argument("--ranges", action="store_true")
    parser.error = lambda why: parser.exit(3, f"{why}; -h has the options.\n")
    len((o := parser.parse_args()).paths) > 2 or parser.error("texts, weights and requests are due")
    *texts, weights, requests = o.paths
    if not os.path.realpath(weights).endswith("/private/weights"):
        print(f"{ascii(weights)} is no SITE/private/weights of ./fp commit, so proofs may be of other weights and safeguards.", file=sys.stderr)
    try:
        s, par = specified.given(*texts, whole=False, beside=(beside := [o.files] * bool(o.files)))
        with redirect_stdout(sys.stderr):
            schemes.check(s, True) if par and is_toy(par) else specified.checked(texts, None, False, beside)
        [missing(f"the file 0x{x}") for x in schemes.missing(s)]
        s.prove or not s.families[0].variants or parser.error("the line prove is due")
        judges = [s.files[get(x, "model")[1]] for x in of_kind(s.blocks, "Judge").values()]
        o.judge or not judges or parser.error("this takes --judge")
        served, *others = Served(s, weights, o.words), *(Served(x, o.judge) for x in judges)
        if broken := [y for x in (served, *others) if o.ranges and x.model["is"] != "bf16" for y in ranges.faults(x.model, x.opening)]:
            raise ValueError(f"out of range: {', '.join(broken[:9])}")
        second = o.lean and lean.says(o.lean, s, served, requests, *others)
        for r in map(json.loads, open(requests)):
            said = served.says(r, *others)
            second and lean.agrees(next(second), said)
            print(json.dumps({key: x for key, x in said.items() if o.gaps or key != "gaps"}), flush=True)
    except (OSError, KeyError, Missing) as why:
        missing(f"{specified.spec.said(why)} (spec/WEIGHTS.md has the files; a checkpoint must be committed first)")
    except specified.FAULTS as why:
        sys.exit(f"NO: {specified.spec.said(why)}")
    finally:
        [x.workers().shutdown(cancel_futures=True) for x in (bf16, int_transformer)]


if __name__ == "__main__":
    main()
