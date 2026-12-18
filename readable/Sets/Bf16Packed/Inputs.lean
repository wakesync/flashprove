-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Common
import Sets.Bf16Packed.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.Bf16Packed
def proof : Choices := choices% "Sets/Bf16Packed/choices/proof"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Bf16.inputsOf (lineup 0) (terms 0) (slots 0) 1000 proof (packed := true)
end Sets.Bf16Packed
