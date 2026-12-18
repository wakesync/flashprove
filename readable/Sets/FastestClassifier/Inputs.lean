-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Common
import Sets.FastestClassifier.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.FastestClassifier
def guard : Choices := choices% "Sets/FastestClassifier/choices/guard"
def proof : Choices := choices% "Sets/FastestClassifier/choices/proof"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Fastest.inputsOf (lineup 0) (terms 0) (slots 0) 400 proof (guard := guard) (guardFile := 21)
end Sets.FastestClassifier
