-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Sets.Hidden8K.Lineup
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Hidden8K
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "hidden-8K" "hidden" "hidden-8K")
abbrev count : ℕ := 3
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := [1024, 4096, 8192].getD i 0; ⟨{ question := 28, marked := true, strict := true, anchored := true, start := some 262143 }, 262144, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := [9216, 6144, 4096].getD i 0
def spans (i : ℕ) : ℕ := [32, 128, 256].getD i 0
def hottest : ℕ := 256
def lineup (i : ℕ) : Lineup := Hidden8.lineup
end Sets.Hidden8K
