-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Run.Packed
open Readable
set_option maxRecDepth 1000000
set_option compiler.extract_closed false
namespace Sets.Hidden8K
def ranges : Choices := choices% "Sets/Hidden8K/choices/ranges"
def to1K : Choices := choices% "Sets/Hidden8K/choices/to1K"
def to4K : Choices := choices% "Sets/Hidden8K/choices/to4K"
def to8K : Choices := choices% "Sets/Hidden8K/choices/to8K"
end Sets.Hidden8K
