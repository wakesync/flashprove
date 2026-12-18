-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Common
import Sets.Bf168KAlone.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Bf168KAlone
def ranges : Choices := choices% "Sets/Bf16Alone/choices/ranges"
def to1K : Choices := choices% "Sets/Bf168K/choices/to1K"
def to2K : Choices := choices% "Sets/Bf168K/choices/to2K"
def to4K : Choices := choices% "Sets/Bf168K/choices/to4K"
def to8K : Choices := choices% "Sets/Bf168KAlone/choices/to8K"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Bf16.inputsOf (lineup 0) (terms 0) (slots 0) 1700 to1K (ranges := ranges) (modelFile := 12)
  | 1 => Bf16.inputsOf (lineup 1) (terms 1) (slots 1) 1701 to2K (ranges := ranges) (modelFile := 12)
  | 2 => Bf16.inputsOf (lineup 2) (terms 2) (slots 2) 1702 to4K (ranges := ranges) (modelFile := 12)
  | 3 => Bf16.inputsOf (lineup 3) (terms 3) (slots 3) 1703 to8K (ranges := ranges) (modelFile := 12)
end Sets.Bf168KAlone
