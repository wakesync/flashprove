-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Run.Packed
open Readable
set_option maxRecDepth 1000000
set_option compiler.extract_closed false
namespace Sets.Hidden
def ranges : Choices := choices% "Sets/Hidden/choices/ranges"
def proof : Choices := choices% "Sets/Hidden/choices/proof"
end Sets.Hidden
