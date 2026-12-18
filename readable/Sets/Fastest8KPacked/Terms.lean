-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Sets.Fastest.Data
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Fastest8KPacked
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "fastest" "fastest" "fastest-8K-packed")
abbrev count : ℕ := 4
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := [1024, 2304, 4096, 8192].getD i 0; ⟨{ question := 23, marked := true, strict := true, anchored := true, clamps := true, start := some 200000 }, 202048, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := [11008, 9792, 8192, 6144].getD i 0
def spans (i : ℕ) : ℕ := [32, 72, 128, 256].getD i 0
def hottest : ℕ := 320
def lineup (i : ℕ) : Lineup := .ten _root_.Fastest.Z
end Sets.Fastest8KPacked
