-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Common
import Sets.FastestPacked.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.FastestPacked
def proof : Choices := choices% "Sets/FastestPacked/choices/proof"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Fastest.inputsOf (lineup 0) (terms 0) (slots 0) 200 proof (packed := true)
end Sets.FastestPacked
