# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""Options that write further constraints into a spec's texts (spec/CONSTRAINTS.md), for run/kit.py, toy.py and all.py.

--classifier L    the model reads each text again, behind a secret prompt of L tokens; this halves the batch
--judges L        the keys are a judge's, who reads another site's texts behind such a prompt
--judge SITE      the spec gets the Judge, the model and the key of this judge's site
--record FOLDER   a provider's PUBLIC/record, whose model, constraints and parameters take the place of the spec's
--record FILE     for toys: entries of record.py, such as "safeguard", over the toy's
"""

import sys
from pathlib import Path

from run import examples
from statement import joined, keys, spec, specified
from statement.spec import changed, get, of_kind

KINDS = dict(classifier=int, judges=int, judge=(absolute := lambda path: Path(path).resolve()), record=absolute)


def words(parser):
    for name, kind in KINDS.items():
        parser.add_argument(f"--{name}", type=kind)


def passed(o):
    o.judges and (o.classifier or o.judge) and sys.exit("A judge takes no further safeguards.")
    return [word for name in KINDS if (x := getattr(o, name)) for word in (f"--{name}", str(x))]


def added(s, own):
    """With this item, which is revealed, ahead of Piece and Scored."""
    [g], own = s.blocks, spec.read(f"constraints C {{ {own} reveal = [] }}").items
    order = lambda names: sorted(dict.fromkeys([*names, *own]), key=of_kind(g, "Piece", "Scored").__contains__)
    return s._replace(blocks=(g._replace(items={x: (g.items | own)[x] for x in order(g.items)}, reveal=tuple(order(g.reveal))),))


def classified(s, par, length):
    [asked], step = of_kind(s.blocks, "Question").values(), 2 * spec.setting(par, "cards")
    if (own := added(s, f"classified = Classifier(prompt_length = {length}, expect = {get(asked, 'expect')})")) == s:
        return s, par
    if single := [name for name, x in keys.named_keys(par).items() if get(x, "slots") < step]:
        sys.exit(f"A classifier takes two slots a card, which {single} lack. Leave them out of --length-keys.")
    even = tuple(changed(x, slots=get(x, "slots") // step * step) for x in get(par, "keys")[1])
    return own, examples.searched(changed(par, keys=("list", even)))


def judging(s, par, length, folder):
    """The model as a judge, with the question and the key of its own service."""
    [asked], (key, *more) = of_kind(s.blocks, "Question").values(), get(examples.searched(par), "keys")[1]
    (more or get(par, "batching") != "whole") and sys.exit("A judge has one key, in whole slots.")
    sizes = f"max_input = {get(key, 'length')}, prompt_length = {length}, question_length = {get(asked, 'length')}"
    own = f"judge = Judge(model = file(0x{spec.digest(s)}), start_token = {spec.start(s)}, {sizes}, expect = {get(asked, 'expect')})"
    (folder / spec.digest(s)).write_text(spec.canonical(s))
    return next(joined.judged(added(s, own)._replace(files={spec.digest(s): s}), changed(par, judge_key=key)))


def judged(s, par, site, folder):
    (own, theirs), files = keys.read(keys.inputs(site / "public")), keys.beside(site / "public/record")
    [(folder / name).write_bytes(x) for name, x in files.items()]
    [(name, x)] = own.blocks[0].items.items()
    s = added(s, f"{name} = {spec.shown(x)}")._replace(files=s.files | {spec.digest(own): specified.with_files(own, files)})
    par = changed(keys.showing(par, "pairs", on=True), judge_key=get(theirs, "keys")[1][0])
    meets(specified.texts(s, par), site)
    return s, par


def worded(s, par, o, folder):
    """Spec and parameters with these options. The folder gets the files that they name."""
    if (o.judge or o.judges) and not folder:
        sys.exit("Only fastest takes a judge or is one.")
    if o.judges:
        return judging(s, par, o.judges, folder)
    s, par = classified(s, par, o.classifier) if o.classifier else (s, par)
    return judged(s, par, o.judge, folder) if o.judge else (s, par)


def meets(texts, site):
    """The site must have committed under the key for the judge that the texts name."""
    names = [*joined.judges(texts)]
    if len(names) != bool(site) or site and not (site / "public/ids.json").exists():
        sys.exit("--judge names the finished site of a judge, just if the spec has one.")
    try:
        [joined.compare(texts, name, keys.inputs(site / "private/kit")) for name in names]
    except keys.FAULTS as why:
        sys.exit(f"NO: {spec.said(why)}. run/index.py makes it from the served texts.")
