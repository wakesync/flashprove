-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Sets.Fastest.Data
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.FastestPacked
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "fastest" "fastest" "fastest-packed")
abbrev count : ℕ := 1
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := 1024; ⟨{ question := 23, marked := true, strict := true, anchored := true, clamps := true, start := some 200000 }, 202048, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := 11008
def spans (i : ℕ) : ℕ := 32
def hottest : ℕ := 320
def lineup (i : ℕ) : Lineup := .ten _root_.Fastest.Z
end Sets.FastestPacked
