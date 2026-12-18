-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Common
import Sets.Bf1616K128K.Terms
open Readable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Bf1616K128K
/-- The first programs share their scripts and advised operands, and so do the total ones. -/
def scripts : Choices := choices% "Sets/Bf1616K128K/choices/scripts"
def totalScripts : Choices := choices% "Sets/Bf1616K128K/choices/scripts-total"
def total16K : Choices := ⟨(choices% "Sets/Bf1616K128K/choices/bf16-16K-total").1 ++ totalScripts.1⟩
def total32K : Choices := ⟨(choices% "Sets/Bf1616K128K/choices/bf16-32K-total").1 ++ totalScripts.1⟩
def total64K : Choices := ⟨(choices% "Sets/Bf1616K128K/choices/bf16-64K-total").1 ++ totalScripts.1⟩
def total128K : Choices := ⟨(choices% "Sets/Bf1616K128K/choices/bf16-128K-total").1 ++ totalScripts.1⟩
def to16K : Choices := ⟨(choices% "Sets/Bf1616K128K/choices/bf16-16K").1 ++ scripts.1⟩
def to32K : Choices := ⟨(choices% "Sets/Bf1616K128K/choices/bf16-32K").1 ++ scripts.1⟩
def to64K : Choices := ⟨(choices% "Sets/Bf1616K128K/choices/bf16-64K").1 ++ scripts.1⟩
def to128K : Choices := ⟨(choices% "Sets/Bf1616K128K/choices/bf16-128K").1 ++ scripts.1⟩
@[reducible] def inputs : Fin count → Inputs
  | 0 => { Bf16.inputsOf (lineup 0) (terms 0) (slots 0) 1500 total16K with queryWork := 24 }
  | 1 => { Bf16.inputsOf (lineup 1) (terms 1) (slots 1) 1501 total32K with queryWork := 24 }
  | 2 => { Bf16.inputsOf (lineup 2) (terms 2) (slots 2) 1502 total64K with queryWork := 24 }
  | 3 => { Bf16.inputsOf (lineup 3) (terms 3) (slots 3) 1503 total128K with queryWork := 24 }
  | 4 => { Bf16.inputsOf (lineup 4) (terms 4) (slots 4) 1504 to16K with queryWork := 24 }
  | 5 => { Bf16.inputsOf (lineup 5) (terms 5) (slots 5) 1505 to32K with queryWork := 24 }
  | 6 => { Bf16.inputsOf (lineup 6) (terms 6) (slots 6) 1506 to64K with queryWork := 24 }
  | 7 => { Bf16.inputsOf (lineup 7) (terms 7) (slots 7) 1507 to128K with queryWork := 24 }
end Sets.Bf1616K128K
