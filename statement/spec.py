# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""Models, constraints and protocol parameters: reading, canonical form and digest (spec/LANGUAGES.md)."""

from collections import namedtuple

from statement import models, protocol, safeguards
from statement.arrays import at, placed
from statement.constants import filled
from statement.models import Model, Spec, depth, is_open, mixes, nodes, options, picked, places, replaced, span
from statement.protocol import setting
from statement.safeguards import LEVELS, Block, listed, named, of_judge, of_kind, served
from statement.syntax import block_text, blocks_of, braced, formula, models_text, parse, protocol_text, prove_text, shown
from statement.values import DEEPEST, LARGEST, LONGEST, SHOWN, Error, changed, digest as hashed, filed, get, kind, mapped, parts, said, unfiled

FILES = 56  # The count of errors wants few digests in a hashed text.
Told = namedtuple("Told", "name model families files")  # model, prove, constraints or par, and what the canonical form drops


def typed(text, loose):
    found, files = parse(text)
    for keyword, name, items in found:
        notes, families = [], None
        if keyword == "model":
            own, families = models.read(name, items, notes)
            notes += ["numerics = real only describes a model"] * (get(own.families[0].fields, "numerics") == "real")
        else:
            own = protocol.read(items) if keyword == "protocol" else safeguards.read(items, loose) if keyword == "constraints" else items
        if notes and not loose:
            raise Error(f"{notes[0]} (./fp lower writes a spec from a source)")
        yield own, Told(keyword.replace("protocol", "par"), name, families, files)


def blocks(text, loose=False):
    """Each with what it has told. A loose text is a source. The line prove gives the variant's name."""
    try:
        for own, told in (found := [*typed(text, loose)]):
            assert told.name == "prove" or [canonical(x) for x, _ in typed(canonical(own), loose)] == [canonical(own)]  # It has the same limits.
    except RecursionError:
        raise Error(f"the text nests deeper than {DEEPEST}")
    return found


def read(text, told=False, loose=False):
    """A Spec without constraints, a Block or a protocol."""
    if len(found := blocks(text, loose)) > 1 or found[0][1].name == "prove":
        raise Error("one block is due")
    return found[0] if told else found[0][0]


def source(text):
    return read(text, loose=True)


def paired(model, *more):
    """The Spec with its variant and constraints, from what blocks gives."""
    s, told = model
    if others := [x.model for _, x in more if x.model not in (None, told.model)]:
        raise Error(f"a block is for {others[0]}, and the model is {told.model}")
    match [x for x, y in more if y.name == "prove"]:
        case [name] if name in (names := told.families[0][2]):
            s = picked(s, names.index(name) + 1)
        case [name, *_]:
            raise Error(f"prove stands once and names a variant, not {name}")
    if len(files_in(s := s._replace(blocks=tuple(x for x, y in more if y.name == "constraints")))) > FILES:
        raise Error(f"a spec names at most {FILES} files")
    if s.blocks[1:]:
        raise Error("a spec has one block of constraints")
    return s


def start(s):
    """The start token. Without constraints the last token stands in, where a number is due."""
    if s.blocks:
        return s.blocks[0].start_token
    own = s.families[0].fields
    return "any" if get(own, "numerics") == "bf16" and not mixes(own) else get(own, "vocab") - 1


def files_in(s):
    own = (*(x for m in s.families for x in (m.fields, *m.once.values())), *(x for g in s.blocks for x in (g.tokenizer, *g.items.values())))
    return {y[1] for x in own for y in parts(x) if kind(y) == "file"}


def whole(text, files={}):
    """The Spec of a text that has all its blocks."""
    if (found := blocks(text))[0][1].name != "model":
        raise Error("a model is due")
    return filled(proved(paired(*found)._replace(files=files)))


def proved(s):
    if s.families[0].variants and not s.prove:
        raise Error("the model has variants, so the line prove is due")
    return s


def canonical(x):
    """Of a Spec, that of its model as written."""
    if type(x) is Spec and x.written and x.written[:2] == (x.families, x.requires):
        return x.written[2]
    return models_text(x) if type(x) is Spec else block_text(x) if type(x) is Block else protocol_text(x)


def arrays_in(s, known):
    """The bytes of its files of numbers."""
    return {x: filed(known.files[x])[0] for x in files_in(s) if type(known.files.get(x)) is list}


def full(s):
    """The model's text with its constants put in. Long arrays are files."""
    return models_text(s)


def texts(s):
    """By their names in a key."""
    found = ({"model": canonical(s)} if s.families else {}) | ({"prove": prove_text(s.prove)} if s.prove else {})
    return found | {"constraints": canonical(x) for x in s.blocks}


def digest(x):
    """Of a block, or its canonical form."""
    return hashed(f"spec 3\n{x if type(x) is str else canonical(x)}".encode())


def whole_digest(s):
    return hashed(f"spec 3 whole\n{''.join(texts(s).values())}".encode())
