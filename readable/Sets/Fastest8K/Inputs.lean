-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Common
import Sets.Fastest8K.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Fastest8K
def to1K : Choices := choices% "Sets/Fastest8K/choices/to1K"
def to2K : Choices := choices% "Sets/Fastest8K/choices/to2K"
def to4K : Choices := choices% "Sets/Fastest8K/choices/to4K"
def to8K : Choices := choices% "Sets/Fastest8K/choices/to8K"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Fastest.inputsOf (lineup 0) (terms 0) (slots 0) 500 to1K
  | 1 => Fastest.inputsOf (lineup 1) (terms 1) (slots 1) 501 to2K
  | 2 => Fastest.inputsOf (lineup 2) (terms 2) (slots 2) 502 to4K
  | 3 => Fastest.inputsOf (lineup 3) (terms 3) (slots 3) 503 to8K
end Sets.Fastest8K
