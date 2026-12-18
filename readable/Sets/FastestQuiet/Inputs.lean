-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Common
import Sets.FastestQuiet.Terms
open Readable
set_option maxRecDepth 100000
namespace Sets.FastestQuiet
def proof : Choices := choices% "Sets/Fastest/choices/proof"
@[reducible] def inputs : Fin count → Inputs
  | 0 => Fastest.inputsOf (lineup 0) (terms 0) (slots 0) 300 proof (unshown := .range 64)
end Sets.FastestQuiet
