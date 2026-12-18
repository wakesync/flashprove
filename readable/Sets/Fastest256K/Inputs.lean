-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Common
import Sets.Fastest256K.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Fastest256K
def to16K : Choices := choices% "Sets/Fastest256K/choices/to16K"
def to32K : Choices := choices% "Sets/Fastest256K/choices/to32K"
def to64K : Choices := choices% "Sets/Fastest256K/choices/to64K"
def to128K : Choices := choices% "Sets/Fastest256K/choices/to128K"
def to256K : Choices := choices% "Sets/Fastest256K/choices/to256K"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Fastest.inputsOf (lineup 0) (terms 0) (slots 0) 800 to16K
  | 1 => Fastest.inputsOf (lineup 1) (terms 1) (slots 1) 801 to32K
  | 2 => Fastest.inputsOf (lineup 2) (terms 2) (slots 2) 802 to64K
  | 3 => Fastest.inputsOf (lineup 3) (terms 3) (slots 3) 803 to128K
  | 4 => Fastest.inputsOf (lineup 4) (terms 4) (slots 4) 804 to256K
end Sets.Fastest256K
