-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden.Common
import Sets.Hidden8K.Choices
import Sets.Hidden8K.Once
import Sets.Hidden8K.Terms
open Readable
namespace Sets.Hidden8K
@[reducible] def inputs : Fin count → Inputs
  | 0 => Hidden.inputsOf (lineup 0) (terms 0) (slots 0) true 2100 15 to1K ranges _root_.Hidden8.words
  | 1 => Hidden.inputsOf (lineup 1) (terms 1) (slots 1) true 2101 15 to4K ranges _root_.Hidden8.words
  | 2 => Hidden.inputsOf (lineup 2) (terms 2) (slots 2) true 2102 15 to8K ranges _root_.Hidden8.words
end Sets.Hidden8K
