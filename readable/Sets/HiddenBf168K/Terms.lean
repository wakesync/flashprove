-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Consts.Frames
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.HiddenBf168K
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "hidden-bf16" "hidden-bf16" "hidden-bf16-8K")
abbrev count : ℕ := 4
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := [1024, 2048, 4096, 8192].getD i 0; ⟨{ question := 28, marked := true, strict := true, anchored := true, start := some 262143 }, 262144, rows, 0⟩
def slots (i : ℕ) : ℕ := [104, 48, 16, 8].getD i 0
def spans (i : ℕ) : ℕ := 1
def hottest : ℕ := 256
def lineup (i : ℕ) : Lineup := [Blend.lineup 7, Blend.lineup 6, Blend.lineup 4, Blend.lineup 8].getD i (Blend.lineup 7)
end Sets.HiddenBf168K
