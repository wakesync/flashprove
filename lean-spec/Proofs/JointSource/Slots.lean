-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.BitsCourt
import KL.FinalBitsLater
/-! Simulators of the implementation that can show files later and open slot by slot. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Cards HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
open Compiler.Joint (Who who ownFace)

abbrev TurnSimulator (M P : Type) := ServiceSimulator (ownFace M P ℕ) (Option (List Bool × List ℕ)) (Option (List ℕ))
/-- It can open slot by slot. -/
abbrev BySlot {M P : Type} (S : TurnSimulator M P) := Bits.Sealed S () openingAt seatInTurn Bits.InOrder servedSlots bitsInTurn (2 ^ 24)
/-- It can also show files later. -/
def LateSlots {M P : Type} (S : TurnSimulator M P) (join : M → Unit → List Bool → Option (List Bool × List ℕ)) : Prop :=
  ∃ (O : Opening S Unit Bool) (g : Later.Good O join) (k : BySlot S), Fits g.Ahead k.opens

theorem LateSlots.kept {M P} {S : TurnSimulator M P} {join} (h : LateSlots S join) : LateSlots (S.extend (Star.same _).remembering) join :=
  let ⟨_, g, k, f⟩ := h; ⟨_, g.kept, k.kept, f.kept⟩

theorem LateSlots.ahead {M P ι} (N : Indexes p128 ι) {S : (ι → Bytes) → TurnSimulator M P} {join} (h : ∀ t, LateSlots (S t) join) :
    LateSlots (P := P × _) (N.simulator (I := ownFace M P ℕ) id S) join := by
  choose O g k f using h
  exact ⟨_, .ahead fun _ => g _, .ahead fun _ => k _, .ahead fun _ => f _⟩

theorem LateSlots.after {M P Y} (first : RandomizedOracleAlgorithm Y) {S : Y → VerifiableInference.Table → TurnSimulator M P} {join} (h : ∀ y T, LateSlots (S y T) join) :
    LateSlots (P := P × _) (ServiceSimulator.after (I := ownFace M P ℕ) first S) join := by
  choose O g k f using h
  exact ⟨_, .after g, .after k, .after f⟩

theorem LateSlots.fleet (F : Fleet p128) (blank) (few : ∀ i r, ((F.C i).best.room r).slots ≤ 2 ^ 24) (table) :
    LateSlots ((F.sites blank).simulatorFrom table) fun m _ c => m.2.map fun _ => (c, List.range c.length) := by
  have few' := Bits.Proof.fleetSlots F blank few
  refine ⟨_, Afterwards.fromTable_good F blank (fun i r => (few i r).trans (by norm_num)) table, ((Bits.sites _ few').sealedFrom (Bits.sites_start _ few') table).kept, ?_⟩
  unfold Afterwards.fromTable_good Afterwards.fleet
  refine .kept ?_
  dsimp only [Later.Good.begun]
  exact .sealed (.sites _)

end KL.Final
