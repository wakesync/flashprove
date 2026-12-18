-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Consts.Frames
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.HiddenBf16
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "hidden-bf16" "hidden-bf16" "hidden-bf16")
abbrev count : ℕ := 1
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := 1024; ⟨{ question := 28, marked := true, strict := true, anchored := true, start := some 262143 }, 262144, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := 104
def spans (i : ℕ) : ℕ := 1
def hottest : ℕ := 256
def lineup (i : ℕ) : Lineup := Blend.lineup 7
end Sets.HiddenBf16
