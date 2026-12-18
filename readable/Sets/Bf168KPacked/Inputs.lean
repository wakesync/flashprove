-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Common
import Sets.Bf168KPacked.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Bf168KPacked
def to1K : Choices := choices% "Sets/Bf168KPacked/choices/to1K"
def to2K : Choices := choices% "Sets/Bf168KPacked/choices/to2K"
def to4K : Choices := choices% "Sets/Bf168KPacked/choices/to4K"
def to8K : Choices := choices% "Sets/Bf168KPacked/choices/to8K"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Bf16.inputsOf (lineup 0) (terms 0) (slots 0) 1300 to1K (packed := true)
  | 1 => Bf16.inputsOf (lineup 1) (terms 1) (slots 1) 1301 to2K (packed := true)
  | 2 => Bf16.inputsOf (lineup 2) (terms 2) (slots 2) 1302 to4K (packed := true)
  | 3 => Bf16.inputsOf (lineup 3) (terms 3) (slots 3) 1303 to8K (packed := true)
end Sets.Bf168KPacked
