-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Consts.Frames
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Bf168KPacked
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "bf16" "bf16" "bf16-8K-packed")
abbrev count : ℕ := 4
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := [1024, 2304, 4096, 8192].getD i 0; ⟨{ question := 23, marked := true, strict := true, anchored := true }, 262144, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := [3328, 2880, 2048, 2048].getD i 0
def spans (i : ℕ) : ℕ := [32, 72, 128, 256].getD i 0
def hottest : ℕ := 256
def lineup (i : ℕ) : Lineup := [Floats.short 7, Floats.short 7, Floats.short 4, Floats.short 8].getD i (Floats.short 7)
end Sets.Bf168KPacked
