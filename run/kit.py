# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The indexer for the specs on offer: PK gets the prover and commit keys, and VK the verifier key.

    python3 run/kit.py plan PK --spec fastest|hidden|bf16|hidden-bf16 [--settings DIR] [--packed] [--length-keys all|128K|256K] [--alone] [--linked] [--samples] [run/further.py's options]    for a provider, and for whoever makes VK
    python3 run/kit.py make PK PUBLIC VK [JUDGE]    prints the key's digest; PK is the own or a listed one, PUBLIC is the folder of the provider whom you check, and JUDGE the own VK of a judge, made from PUBLIC/judge
    python3 run/kit.py index PK KEYS [JUDGE] [--seating WORD]    the same without a provider, on the cards of the prover that PROVER names (kit.py index); KEYS/kit is the verifier key
    python3 run/kit.py rooms PK PUBLIC [TABLE] [--linked]  plans the length keys of a provider with its public settings (run/rooms.py); make then makes their VK

The options pick model, constraints and parameters in examples/, and run/index.py takes others. Fastest has public settings, fitted to the weights: DIR is run/convert.py's folder, or a provider's PUBLIC/record.
With --packed requests share slots: faster, but a batch's clients see its layout. In hidden they always do up to 8K.
In bf16 short and long requests share one commitment. That takes Llama 4 Maverick's shape, and shows its order of layers. With --alone the keys have a commit key of their own, as other models need.
With --linked the weights get a commitment that further keys keep (spec/PROTOCOL.md, section 13; run/setup.py --beside). In hidden these must have the same class.
A PK of hidden that run/plans.sums lists is audited on samples by make, or with --samples while it is planned.
If run/lean.py has built Lean's programs, PK is one that they can check; without emit (build --klv) planning refuses. With --unkept, make and index take one that they haven't kept, which isn't shown sound.
"""

import os
import sys

if (
    __name__ == "__main__" and os.environ.pop("PYTHONPATH", None) is not None
):  # No module comes from the caller's folders.
    os.execv(sys.executable, sys.orig_argv)
import argparse
import atexit
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import mkdtemp

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
import kit
from own import No, begun, fence, fresh, handed, loads, sheltered, usage
from plan.extra import extra
from plan.pinned import PINS
from run import examples, further, published, rooms
from run.lean import BUILT, made as note
from statement import derive, fitted, keys, spec, specified

VERSIONS = "fastest", "hidden", "bf16"
VERSIONS += ("hidden-bf16",)


def unsampled(out):
    """A listed class whose audit on samples hasn't run, or broke off."""
    ended = b"broke off" not in (handed(out, "ranges.jsonl.audit") or b"broke off")
    return any(out.glob("*.class")) and not ended and published.sampled(out)


def offered(version, packed=False, names=None, alone=False, classifier=None):
    """Model with constraints, and parameters, from examples/. Length keys are a whole set by its longest ("all" is 8K), or some keys of one."""
    packed and version == "hidden-bf16" and usage("hidden-bf16 has whole slots.")
    ending, some = "-packed" * (packed and version != "hidden"), (names or "").split(",")
    alone = version == "bf16" and (alone or not extra("functions.far.record"))
    sets = {found[1]: name for name in PINS if (found := re.fullmatch(rf"{version}-(\d+K){ending}", name))}
    ahead = [name for name in PINS if classifier and not alone and re.fullmatch(rf"{version}-\d+K{ending}-classifier", name)]
    known = {name: [*derive.named_keys(examples.listed(name)[1])] for name in (*ahead, *sets.values())}
    if name := sets.get(names.removesuffix("-paired").replace("all", "8K")) if names else version + ending:
        some = None
    elif not (name := next((name for name, own in known.items() if len({*own} & {*some}) == len(some)), None)):
        usage(f"--length-keys takes all, or names of one set: {[*known.values()]}")
    own = f"{name}-alone" if alone else f"{name}-classifier" if classifier else name
    s, par = examples.listed(own if own in PINS else name)
    if alone and own not in PINS:  # Its keys shut no row.
        whole = tuple(spec.changed(x, length=derive.rows(x)) for x in derive.named_keys(par).values())
        s, other = examples.listed("bf16-alone")
        par = examples.searched(spec.changed(par, keys=("list", whole), commitment=spec.get(other, "commitment")))
    return s, examples.some(par, some) if some else par


def converted(s, par, folder, judges):
    """With the model that the converter's settings give. A judge's text is new, and gets their start token."""
    start = loads((folder / "settings.json").read_text()).get("words", {}).get("start", own := spec.start(s))
    if judges:
        s = s._replace(blocks=tuple(g._replace(start_token="any" if start is None else start) for g in s.blocks))
    elif start != own:
        raise spec.Error(f"the settings have another start token than {own}; ./fp index takes other constraints")
    text, files = fitted.written(folder, spec.get(s.families[0].fields, "context"))
    own = specified.with_files(spec.read(text), {spec.hashed(x): x for x in files.values()})._replace(blocks=s.blocks)
    [(folder / spec.hashed(x)).write_bytes(x) for x in {*files.values()}]
    return own, par if spec.canonical(own) == spec.canonical(s) else examples.searched(par, True)


def asked(o):
    """The record for these options."""
    further.passed(o)
    try:
        s, par = offered(o.version, o.packed, o.rooms, o.alone, o.classifier)
        if folder := o.record and next((x for x in (o.record, o.record.parent) if os.path.lexists(x / "model")), None):
            (o.classifier or o.judges) and sys.exit("The texts of --record take no further safeguards.")
            kind = lambda s, par: [
                *(spec.get(x.fields, "numerics") for x in s.families),
                derive.folds(s),
                *(spec.setting(par, key) for key in ("batching", "toy")),
                *(x[2][:2] for x in derive.named_keys(par).values()),
            ]
            usual, (s, par) = kind(s, par), specified.given(*map(folder.joinpath, keys.names(folder)))
            if kind(s, par) != usual or spec.get(par, "linked") != "none" and not o.linked:
                sys.exit("The texts are of another spec, or take other options.")
            if o.settings and spec.canonical(converted(s, par, o.settings, o.judges)[0]) != spec.canonical(s):
                sys.exit("The texts have other numbers than the settings.")
        elif o.record:
            sys.exit(f"{o.record} has no texts.")
        else:
            s, par = further.worded(*(converted(s, par, o.settings, o.judges) if o.settings else (s, par)), o, o.settings)
        return derive.recorded(s, par, folder or o.settings or examples.laid())
    except keys.FAULTS as why:
        sys.exit(f"NO: {spec.said(why)}")


def copied(folder):
    """The settings may be a stranger's."""
    try:
        (text := handed(folder, "settings.json")) and loads(text)
    except (No, ValueError) as why:
        sys.exit(f"NO: {spec.said(why)}. It must be a plain file of JSON, and no link.")
    if text:
        (copy := Path(mkdtemp(), "settings.json")).write_bytes(text)
        atexit.register(shutil.rmtree, copy.parent)
        return copy.parent


if __name__ == "__main__":
    parser, absolute = argparse.ArgumentParser(usage=__doc__), lambda path: Path(path).resolve()
    parser.add_argument("task")
    parser.add_argument("paths", nargs="+")
    parser.add_argument("--spec", "--version", dest="version", choices=VERSIONS)
    parser.add_argument("--settings", type=absolute)
    parser.add_argument("--rooms")
    parser.add_argument("--seating", default="")
    for flag in "--packed", "--linked", "--samples", "--unkept", "--alone":
        parser.add_argument(flag, action="store_true")
    further.words(parser)
    o = parser.parse_args()
    written = {0, {"make": 2, "index": 1}.get(o.task, 0)}
    o.paths = [absolute(sheltered(x) if i in written else x) for i, x in enumerate(o.paths)]
    if o.task == "plan" and (not o.version or bool(o.settings) != (o.version == "fastest")):
        usage("plan takes --spec, and --settings with fastest alone.")
    if o.task in ("make", "index") and not kit.batches(o.paths[0])[0].exists():
        usage(f"{o.paths[0]} is no prover key.")
    subprocess.run(["sh", ROOT / "build.sh", "verifier", "road"], check=True)
    match o.task, *o.paths:
        case "plan", out:
            fence(fresh(out, itself=True))
            o.settings = o.settings and (copied(o.settings) or sys.exit(f"{o.settings} has no settings.json"))
            record = asked(o)
            print(f"Planning in {out}. It says little for minutes, or with Lean for an hour or more (run/README.md).", flush=True)
            kit.planned(
                record,
                out,
                lean=(lean := BUILT if BUILT.exists() else None),
                samples=o.samples,
            )
            o.linked and kit.apart(out, lean)
            lean and not o.settings and published.tell(out)
        case "rooms", out, public, *table:
            fence(begun(out))
            if settings := copied(public):  # and the files that the provider's record names, such as the tokens' bytes
                for name in filter(
                    re.compile(r"\w[\w.-]*").fullmatch,
                    os.listdir(public / "record") if (public / "record").is_dir() else [],
                ):
                    (settings / name).exists() or (settings / name).write_bytes(handed(public, f"record/{name}"))
            rows = rooms.listed(rooms.names(public), *table)
            rooms.plan(out, settings or out, rows, rooms.specs(rows, *table))
            o.linked and rooms.link(out)
        case "make", out, public, made, *judge:
            "PROVER" in os.environ or fence(out, made.parent, note())
            wanted = published.strangers(out)
            if unsampled(out):
                kit.sample_of(out / "record/record.json", out)
            if rooms.names(public):
                rooms.make(out, public, made, wanted=wanted)
            else:
                kit.make(out, public / "keep", made, *judge)
                published.held(made, wanted)
            "--unkept" in sys.argv or note(made, *judge)
            if published.folder_sum(made) not in (ROOT / "client/kits.txt").read_text():
                told = loads(next(open(kit.batches(out)[0]))).get("guards", "none")
                print("client/kits.txt doesn't list it. Read its spec, safeguard (No is clear 3775) and record:", ascii(told), handed(out, "record/record.json"), file=sys.stderr)
        case "index", out, keys, *judge:
            kit.on_cards(out) or fence(out, fresh(keys, itself=True), note())
            wanted = published.strangers(out)
            if unsampled(out):
                kit.sample_of(out / "record/record.json", out)
            kit.settle()
            kit.index(out, fresh(keys, itself=True), *judge)
            if not (out / "proof.jsonl").exists():
                made = (keys / "kit").rename(mkdtemp(dir=keys))
                (keys / "kit").mkdir()
                published.held(keys / "kit", wanted and wanted != rooms.join(made, keys / "kit") and wanted)
                (keys / "kit/facts").unlink(missing_ok=True)
                print("kit of all length keys", rooms.join(made, keys / "kit", o.seating))
                shutil.rmtree(made)
            else:
                published.held(keys / "kit", wanted)
            o.unkept or note(keys / "kit", *judge)
        case _:
            usage(__doc__)
