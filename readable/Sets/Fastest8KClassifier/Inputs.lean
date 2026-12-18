-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Common
import Sets.Fastest8KClassifier.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Fastest8KClassifier
def guard : Choices := choices% "Sets/FastestClassifier/choices/guard"
def to1K : Choices := choices% "Sets/Fastest8KClassifier/choices/to1K"
def to2K : Choices := choices% "Sets/Fastest8KClassifier/choices/to2K"
def to4K : Choices := choices% "Sets/Fastest8KClassifier/choices/to4K"
def to8K : Choices := choices% "Sets/Fastest8KClassifier/choices/to8K"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Fastest.inputsOf (lineup 0) (terms 0) (slots 0) 700 to1K (guard := guard) (guardFile := 21)
  | 1 => Fastest.inputsOf (lineup 1) (terms 1) (slots 1) 701 to2K (guard := guard) (guardFile := 21)
  | 2 => Fastest.inputsOf (lineup 2) (terms 2) (slots 2) 702 to4K (guard := guard) (guardFile := 21)
  | 3 => Fastest.inputsOf (lineup 3) (terms 3) (slots 3) 703 to8K (guard := guard) (guardFile := 21)
end Sets.Fastest8KClassifier
