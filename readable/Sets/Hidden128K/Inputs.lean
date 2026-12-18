-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden.Common
import Sets.Hidden128K.Choices
import Sets.Hidden128K.Once
import Sets.Hidden128K.Terms
open Readable
namespace Sets.Hidden128K
@[reducible] def inputs : Fin count → Inputs
  | 0 => Hidden.inputsOf (lineup 0) (terms 0) (slots 0) false 2200 16 to16K ranges _root_.Hidden128.words
  | 1 => Hidden.inputsOf (lineup 1) (terms 1) (slots 1) false 2201 16 to32K ranges _root_.Hidden128.words
  | 2 => Hidden.inputsOf (lineup 2) (terms 2) (slots 2) false 2202 16 to64K ranges _root_.Hidden128.words
  | 3 => Hidden.inputsOf (lineup 3) (terms 3) (slots 3) false 2203 16 to128K ranges _root_.Hidden128.words
end Sets.Hidden128K
