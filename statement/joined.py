# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Bits that rest on other proofs (spec/ENDS.md, section 11), from a key's texts."""

from statement import keys, spec, specified
from statement.values import Error, get


def judges(texts):
    return {name: get(x, "max_input") for name, x in keys.judges(texts).items()}


def policy(texts):
    """The flag, as nested lists of names, if the verifier works it out."""
    unfolded = lambda x: x if type(x) is str else [x[0], *map(unfolded, x[1:])]
    own = spec.read(texts["constraints"])
    return unfolded(own.flag) if "flag" in own.reveal and not spec.read(keys.served(texts)).flag else None


def judged(s, par):
    """Spec and parameters of each judge's own key."""
    for name, x in keys.judges(texts := specified.texts(s, par)).items():
        if not (model := s.files.get(file := get(x, "model")[1])):
            raise Error(f"the file 0x{file}, a judge's model, is missing")
        yield model._replace(blocks=(spec.of_judge(*s.blocks, name),)), spec.read(keys.of_judge(texts, name, spec.canonical(model))["par"])


def compare(texts, name, own):
    """The judge's key must follow from these texts."""
    if not own or own != keys.of_judge(texts, name, own["model"]) or keys.digest(own["model"]) != get(keys.judges(texts)[name], "model")[1]:
        raise Error(f"the key for {name} has another spec or other parameters")
