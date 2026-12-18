-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Common
import Sets.Bf16Classifier.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Bf16Classifier
def guard : Choices := choices% "Sets/Bf16Classifier/choices/guard"
def proof : Choices := choices% "Sets/Bf16Classifier/choices/proof"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Bf16.inputsOf (lineup 0) (terms 0) (slots 0) 1100 proof (guard := guard) (guardFile := 23)
end Sets.Bf16Classifier
