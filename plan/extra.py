# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Parts that a tree may lack."""

from importlib import import_module
from pathlib import Path


def extra(name):
    """The module of this name, or None if its folder is missing."""
    return (
        import_module(name)
        if (Path(__file__).parent.parent / name.rpartition(".")[0].replace(".", "/")).is_dir()
        else None
    )


def mixins(*names):
    """The classes "module.Class" that the tree has."""
    return [getattr(module, name.rpartition(".")[2]) for name in names if (module := extra(name.rpartition(".")[0]))]
