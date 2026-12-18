-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Consts.Frames
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Bf168KAlone
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "bf16-alone" "bf16-alone" "bf16-8K-alone")
abbrev count : ℕ := 4
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := [1024, 2048, 4096, 8192].getD i 0; ⟨{ question := 23, marked := true, strict := true, anchored := true }, 262144, rows, 0⟩
def slots (i : ℕ) : ℕ := [104, 48, 16, 8].getD i 0
def spans (i : ℕ) : ℕ := 1
def hottest : ℕ := 256
def lineup (i : ℕ) : Lineup := [Floats.single 7, Floats.single 6, Floats.single 4, Floats.single 8].getD i (Floats.single 7)
end Sets.Bf168KAlone
