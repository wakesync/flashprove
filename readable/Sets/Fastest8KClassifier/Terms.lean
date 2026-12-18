-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Sets.Fastest.Data
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Fastest8KClassifier
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "fastest" "fastest-classifier" "fastest-8K-classifier")
abbrev count : ℕ := 4
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := [1024, 2048, 4096, 8192].getD i 0; ⟨{ question := 23, marked := true, strict := true, anchored := true, clamps := true, prompted := some 96, start := some 200000 }, 202048, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := [336, 160, 64, 16].getD i 0
def spans (i : ℕ) : ℕ := 0
def hottest : ℕ := 320
def lineup (i : ℕ) : Lineup := .ten _root_.Fastest.Z
end Sets.Fastest8KClassifier
