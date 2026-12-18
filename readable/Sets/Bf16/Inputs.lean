-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Common
import Sets.Bf16.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Bf16
def proof : Choices := choices% "Sets/Bf16/choices/proof"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Bf16.inputsOf (lineup 0) (terms 0) (slots 0) 900 proof
end Sets.Bf16
