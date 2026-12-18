-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.HiddenBf16.Common
import Sets.HiddenBf16.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.HiddenBf16
def proof : Choices := choices% "Sets/HiddenBf16/choices/proof"
@[reducible] def inputs : Fin count → Inputs
  | 0 => HiddenBf16.inputsOf (lineup 0) (terms 0) (slots 0) 1800 proof
end Sets.HiddenBf16
