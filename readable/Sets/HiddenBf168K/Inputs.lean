-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.HiddenBf16.Common
import Sets.HiddenBf168K.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.HiddenBf168K
def to1K : Choices := choices% "Sets/HiddenBf168K/choices/to1K"
def to2K : Choices := choices% "Sets/HiddenBf168K/choices/to2K"
def to4K : Choices := choices% "Sets/HiddenBf168K/choices/to4K"
def to8K : Choices := choices% "Sets/HiddenBf168K/choices/to8K"
@[reducible] def inputs : Fin count → Inputs
  | 0 => HiddenBf16.inputsOf (lineup 0) (terms 0) (slots 0) 1900 to1K
  | 1 => HiddenBf16.inputsOf (lineup 1) (terms 1) (slots 1) 1901 to2K
  | 2 => HiddenBf16.inputsOf (lineup 2) (terms 2) (slots 2) 1902 to4K
  | 3 => HiddenBf16.inputsOf (lineup 3) (terms 3) (slots 3) 1903 to8K
end Sets.HiddenBf168K
