-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Sets.Hidden128K.Lineup
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Hidden128K
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "hidden-128K" "hidden" "hidden-128K")
abbrev count : ℕ := 4
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := [16384, 32768, 65536, 131072].getD i 0; ⟨{ question := 28, marked := true, strict := true, anchored := true, start := some 262143 }, 262144, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := [8, 4, 2, 1].getD i 0
def spans (i : ℕ) : ℕ := 1
def hottest : ℕ := 256
def lineup (i : ℕ) : Lineup := Hidden128.lineup
end Sets.Hidden128K
