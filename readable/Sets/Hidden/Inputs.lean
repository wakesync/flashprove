-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden.Common
import Sets.Hidden.Choices
import Sets.Hidden.Once
import Sets.Hidden.Terms
open Readable
namespace Sets.Hidden
@[reducible] def inputs : Fin count → Inputs
  | 0 => Hidden.inputsOf (lineup 0) (terms 0) (slots 0) true 2000 14 proof ranges _root_.Hidden.words
end Sets.Hidden
