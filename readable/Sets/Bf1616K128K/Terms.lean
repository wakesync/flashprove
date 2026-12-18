-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Consts.Frames
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Bf1616K128K
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "bf16" "long-bf16" "long-bf16")
abbrev count : ℕ := 8
def key (i : ℕ) : Value := (parameters.field "keys").entry [i % 4]
def text (i : ℕ) : String := texts.getD (i % 4) ""
def terms (i : ℕ) : Terms := let rows := [16384, 32768, 65536, 131072, 16384, 32768, 65536, 131072].getD i 0; ⟨{ question := 23, marked := true, strict := true, anchored := true }, 262144, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := [8, 4, 2, 1, 8, 4, 2, 1].getD i 0
def spans (i : ℕ) : ℕ := 1
def hottest : ℕ := 256
/-- Total programs come first. -/
def setting (i : ℕ) : Far.Setting := if i < 4 then ⟨256, true, 47616, 16896, 2304⟩ else { g := if i < 6 then 256 else 512, offset := 20480 }
def lineup (i : ℕ) : Lineup := Floats.long 4096 (setting i)
end Sets.Bf1616K128K
