-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Consts.Frames
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Bf16Classifier
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "bf16" "bf16-classifier" "bf16-classifier")
abbrev count : ℕ := 1
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := 1024; ⟨{ question := 23, marked := true, strict := true, anchored := true, prompted := some 96 }, 262144, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := 96
def spans (i : ℕ) : ℕ := 0
def hottest : ℕ := 256
def lineup (i : ℕ) : Lineup := Floats.short 7
end Sets.Bf16Classifier
