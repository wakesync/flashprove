-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Common
import Sets.Fastest8KPacked.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Fastest8KPacked
def to1K : Choices := choices% "Sets/Fastest8KPacked/choices/to1K"
def to2K : Choices := choices% "Sets/Fastest8KPacked/choices/to2K"
def to4K : Choices := choices% "Sets/Fastest8KPacked/choices/to4K"
def to8K : Choices := choices% "Sets/Fastest8KPacked/choices/to8K"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Fastest.inputsOf (lineup 0) (terms 0) (slots 0) 600 to1K (packed := true)
  | 1 => Fastest.inputsOf (lineup 1) (terms 1) (slots 1) 601 to2K (packed := true)
  | 2 => Fastest.inputsOf (lineup 2) (terms 2) (slots 2) 602 to4K (packed := true)
  | 3 => Fastest.inputsOf (lineup 3) (terms 3) (slots 3) 603 to8K (packed := true)
end Sets.Fastest8KPacked
