# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Audits each program, adds up their errors and writes the report (spec/PROTOCOL.md, section 15)."""

import json
import os
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from math import inf, log2
from multiprocessing import Pipe
from pathlib import Path
from types import SimpleNamespace

from plan import unwritten
from plan.audit import index
from plan.audit.common import TARGETS, heard, need, sides, unescaped
from plan.audit.pages import PagedAudit as Last
from plan.audit.switches import SwitchAudit as Last  # hybrid
from plan.audit.words import faults
from plan.extra import mixins
from plan.named import name_after, tagged
from plan.progress import forked


def reader(path):
    with open(path) as file:
        header = json.loads(next(file))
    return type(
        "Audit", (*(mixins("plan.chain.audit.LongAudit") if "chain" in header["config"] else ()), Last), {}
    )


def findings(path, F=None):
    """What an audit leaves to compare and add up, or its fault."""
    try:
        thin = Path(f"{str(path).removesuffix('.own')}.thin")
        need(all(map(unescaped, filter(Path.exists, (Path(path), Path(f"{path}.class"), thin)))), "a line has an escape")
        with open(path) as file:
            if json.loads(next(file))["name"] == "index":
                return index.findings(path)
        a = reader(path)(path)
        a.conclude()
        need(not (wrong := unwritten.faults(path)), wrong)
        need(
            not F or a.header["toy"] or F.engine.security()[0] >= TARGETS[0],
            "a round misses its target by the planner's count, which is nearer to Lean's",
        )
        blank, words = set(), set()
        if Path(f"{path}.class").exists():
            a.check_class(lines := [*map(json.loads, open(f"{path}.class"))][1:])
            words = {
                (x["first"], x["n"]) for x in lines if x["op"] == "words" and not x["out"]["b"].startswith("words.")
            }
            del lines
            need(
                not (
                    wrong := a.once
                    and [*faults(path, blank, getattr(F, "on_words", ()), *(Path(f"{path}.{x}").exists() for x in ("outside", "refused")))]
                ),
                wrong,
            )
        if a.tape or thin.exists():
            trees, (head, *thin) = {}, map(json.loads, open(thin))
            need(head["toy"] == a.header["toy"], "only one of the two is a toy")
            need(all("p" != x.get("who") in sides(x["op"]) for x in thin), "the thin program has another side's line")
            sizes = {x["name"]: x.get("n") for x in thin if x["op"] == "buf"}
            thin, at = [y for x in thin for y in heard(x, trees, sizes)], 0
            for i, x in enumerate(a.heard):
                wanted = [x] if thin[at : at + 1] == [x] else a.as_turns.get(i, [x])
                need(thin[at : (at := at + len(wanted))] == wanted, f"the thin program differs at {x}")
            need(at == len(thin), "the thin program goes on")
        return SimpleNamespace(
            header=a.header,
            roots=len(a.roots),
            index=a.indexed,
            words=words,
            bits=vars(a).get("bits", set()) | vars(a).get("side_names", set()),
            codes=a.kept_codes(),
            once=a.once,
            proves=a.once and "link" not in a.header,
            steps=a.steps_file,
            second=a.second_rows,
            compares={} if not a.tape else (tuple(a.header["tape"]["files"]), a.tape.gates, a.hot),
            public=a.public,
            rules=a.find_rules(F) if F else 0,
            errors=a.errors(),
            seen=vars(a).get("seen"),
            asked=vars(a).get("asked"),
            unseen=a.blank() | a.unread_by if F and a.region_of else a.unread_by | blank if F else blank,
            distance=a.distance,
            ticks=len(a.ticks),
            trees=len(a.trees),
        )
    except Exception as error:
        return error


def audit(path, F=None, results=None, found=None):
    """A report, which names the first fault if there is one.
    Its header and its three errors, in bits, are added to the list of results."""
    try:
        [a] = found or [findings(path, F)]
        if isinstance(a, Exception):
            raise a
        bits = [-log2(x) for x in (a.errors[:, 0].max(), *a.errors.sum(0))]
        if results is not None:
            results.append(
                (
                    a.header
                    | {
                        "indexed": a.index,
                        "words": a.words,
                        "bits": a.bits,
                        "codes": a.codes,
                        "proves": a.proves,
                        "steps": a.steps,
                        "once": a.once,
                        "compares": a.compares,
                        "second": a.second,
                        "public": a.public,
                    },
                    *bits,
                )
            )
        errors = "{:.1f} bits a round, {:.1f} in all, {:.1f} without work".format(*bits)
        need(a.header["toy"] or all(x >= target for x, target in zip(bits, TARGETS)), f"only {errors}")
        if distance := a.distance:
            errors += f"; hiding within 2^{log2(distance):.1f}"
            need(distance < 2**-180, f"only {errors}")
    except Exception as error:
        return f"AUDIT FAILS: {error!r}"
    return f"audit passed: {a.ticks} ticks, {a.trees + a.roots} commitments, {a.rules} rules of a function; {errors}"


def resting(F):
    """For each rule, the hashed tables that fix what it reads."""

    @cache
    def on(x):
        if isinstance(x, dict) or x.hashed:
            return set() if isinstance(x, dict) else {x.handle.planes.buffer.name}
        return set().union(*(on(y) for a in x.rules + [a for a, _ in x.wholes] for y in a.reads - {x}))

    rules = {(i,): a for i, (a, _) in enumerate(F.joined)} | {
        (i, j): a for i, t in enumerate(F.tables) for j, a in enumerate(t.rules + [a for a, _ in t.wholes])
    }
    return {key: set().union(*map(on, a.reads)) for key, a in rules.items()}


def of_class(models, found=None, rules=None):
    """For (a model's program, its function) of one class. Together they must show every region, table and rule.
    A rule must come after all that it may read, also in mixes of kinds that no model has. Their findings and the first's resting() can stand for the functions.
    """
    found, rules = found or [findings(path, F) for path, F in models], rules or resting(models[0][1])
    if "FAILS" in (report := "\n".join(audit(path, found=[x]) for (path, _), x in zip(models, found))):
        return report
    seen, unread = {key: n for x in found for key, n in x.seen.items()}, set.intersection(*(x.unseen for x in found))
    if (
        unseen := {x for x in unread if x[0] not in seen}
        | set().union(*(x.asked for x in found)) - seen.keys()
        | {key for key, on in rules.items() if max((seen.get(x, inf) for x in on), default=0) > seen.get(key, inf)}
    ):
        return f"{report}\nAUDIT FAILS: no model shows these, or they come too early: {sorted(map(str, unseen))}"
    return f"{report}\nclass passed; {len(unread)} reads of rules lie in mixes of kinds that no model has"


def aside(path, functions):
    """Audits in another process. Returns a function that waits for the findings."""
    return apart([(path, F) for F in functions])


def apart(jobs):
    def start(*job):
        near, far = Pipe(False)
        child = forked(lambda: far.send(findings(*job)), 0)
        far.close()
        return near, child

    def hear(near, child):  # at once, so that the process ends and frees its memory
        try:
            return near.recv()
        except EOFError:
            raise SystemExit("An audit broke off, most likely for want of memory.")
        finally:
            os.waitpid(child, 0)

    results = ThreadPoolExecutor().map(hear, *zip(*[start(*x) for x in jobs]))
    return lambda: list(results)


def certify(path, F=None, found=None):
    """Like audit, but a program that fails is marked, so that its yes says UNCERTIFIED."""
    if "FAILS" in (report := audit(path, F, found=found)):
        for file in filter(
            Path.exists,
            (
                Path(f"{path}{ending}")
                for ending in ("", *(".class", ".thin") * (not os.path.islink(f"{path}.class")))
            ),
        ):
            header, lines = file.read_text().split("\n", 1)
            file.write_text(
                json.dumps(json.loads(header) | {"uncertified": True}, separators=(",", ":")) + "\n" + lines
            )
        if Path(f"{path}.class").exists():
            name_after(path, Path(f"{path}.class"))
    return report


def named(frame):
    """How the safeguard's frame names the model's: by the model's text, if it has one."""
    names, _, states = frame.partition(", laid as ")[0].partition(", states ")
    return states or tagged(names.encode())


def together(paths, targets=TARGETS):
    results, found = [], apart([(path,) for path in paths])()
    report = "\n".join(f"{path}: {audit(path, results=results, found=[x])}" for path, x in zip(paths, found))
    if "FAILS" in report:
        return report
    headers, worst, *totals = zip(*results)
    if any(header.get("uncertified") and not header["toy"] for header in headers):
        return f"{report}\nAUDIT FAILS: a program was marked as uncertified when it was planned"
    if (
        len(
            {
                (header.get("model", ""), header["cards"], header["format"])
                for header in headers
                if header.get("model") or not header["once"]
            }
        )
        > 1
    ):
        return f"{report}\nAUDIT FAILS: the programs are for different models or formats"
    if len({(header["cards"], header["format"], header["toy"]) for header in headers}) > 1:
        return f"{report}\nAUDIT FAILS: the programs are for different cards or formats, or toys in part"
    told = lambda x: (x["index"], x["indexed"], x["compares"], x["steps"], x["public"])
    if any(
        "index" in header
        and (
            header["index"] not in [x.get("index") for x in headers if x["proves"]]
            if header.get("link")
            else told(header) not in [told(x) for x in headers if x["once"] == "index"]
        )
        for header in headers
    ):
        return f"{report}\nAUDIT FAILS: no program checks the index"
    if any(
        header["second"]
        and not any(
            x["proves"] and x["second"] == header["second"] and x["safeguard"] == header["safeguard"] for x in headers
        )
        for header in headers
    ):
        return f"{report}\nAUDIT FAILS: no one-time program proves the safeguard"
    if any(
        f", for {named(header.get('model', ''))}," not in header["safeguard"] + ","
        for header in headers
        if header["second"] and not header["once"]
    ):
        return f"{report}\nAUDIT FAILS: the safeguard is another model's"
    if any(header["words"] - set().union(*(x["words"] for x in headers if x["proves"])) for header in headers):
        return f"{report}\nAUDIT FAILS: no one-time program tests some words"
    if any(header["bits"] - set().union(*(x["bits"] for x in headers if x["proves"])) for header in headers):
        return f"{report}\nAUDIT FAILS: no one-time program shows the tenants' bits"
    if len(codes := set().union(*(header["codes"] for header in headers))) > len({x[:2] for x in codes}):
        return f"{report}\nAUDIT FAILS: the programs read a stack in two codes"
    bits = [min(worst), *(-log2(sum(2**-x for x in total)) for total in totals)]
    verdict = "together" if all(x >= target for x, target in zip(bits, targets)) else "AUDIT FAILS: together only"
    return "{}\n{} {:.2f} bits a round, {:.2f} in all, {:.2f} without work".format(report, verdict, *(x // 0.01 / 100 for x in bits))
