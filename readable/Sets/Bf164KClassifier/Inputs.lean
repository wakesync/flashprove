-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Common
import Sets.Bf164KClassifier.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Bf164KClassifier
def guard : Choices := choices% "Sets/Bf16Classifier/choices/guard"
def to1K : Choices := choices% "Sets/Bf164KClassifier/choices/to1K"
def to2K : Choices := choices% "Sets/Bf164KClassifier/choices/to2K"
def to4K : Choices := choices% "Sets/Bf164KClassifier/choices/to4K"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Bf16.inputsOf (lineup 0) (terms 0) (slots 0) 1400 to1K (guard := guard) (guardFile := 23)
  | 1 => Bf16.inputsOf (lineup 1) (terms 1) (slots 1) 1401 to2K (guard := guard) (guardFile := 23)
  | 2 => Bf16.inputsOf (lineup 2) (terms 2) (slots 2) 1402 to4K (guard := guard) (guardFile := 23)
end Sets.Bf164KClassifier
