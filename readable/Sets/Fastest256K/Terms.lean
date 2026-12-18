-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Sets.Fastest.Data
import Sets.Fastest256K.Plans
open KL KL.Dsl KL.Ends
set_option maxRecDepth 100000
namespace Sets.Fastest256K
run_cmd Lean.Elab.Command.liftCoreM (Consts.readKeys "fastest" "fastest" "fastest-256K")
abbrev count : ℕ := 5
def key (i : ℕ) : Value := (parameters.field "keys").entry [i]
def text (i : ℕ) : String := texts.getD i ""
def terms (i : ℕ) : Terms := let rows := [16384, 32768, 65536, 131072, 262144].getD i 0; ⟨{ question := 23, marked := true, strict := true, anchored := true, clamps := true, start := some 200000 }, 202048, rows, if rows = 8192 then 8191 else 0⟩
def slots (i : ℕ) : ℕ := [8, 4, 2, 1, 1].getD i 0
def spans (i : ℕ) : ℕ := 1
def hottest : ℕ := 320
def lineup (i : ℕ) : Lineup := [.every ⟨_root_.Fastest.Z, rfl⟩ _root_.Fastest256K.plan16 16, .every ⟨_root_.Fastest.Z, rfl⟩ _root_.Fastest256K.plan32 8, .every ⟨_root_.Fastest.Z, rfl⟩ _root_.Fastest256K.plan64 4, .every ⟨_root_.Fastest.Z, rfl⟩ _root_.Fastest256K.plan128 2, .every ⟨_root_.Fastest.Z, rfl⟩ _root_.Fastest256K.plan256 1].getD i (.every ⟨_root_.Fastest.Z, rfl⟩ _root_.Fastest256K.plan16 16)
end Sets.Fastest256K
