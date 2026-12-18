-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Run.Packed
open Readable
set_option maxRecDepth 1000000
set_option compiler.extract_closed false
namespace Sets.Hidden128K
def ranges : Choices := choices% "Sets/Hidden128K/choices/ranges"
def to16K : Choices := choices% "Sets/Hidden128K/choices/to16K"
def to32K : Choices := choices% "Sets/Hidden128K/choices/to32K"
def to64K : Choices := choices% "Sets/Hidden128K/choices/to64K"
def to128K : Choices := choices% "Sets/Hidden128K/choices/to128K"
end Sets.Hidden128K
