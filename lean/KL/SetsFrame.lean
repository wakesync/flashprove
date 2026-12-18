-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SetsFrame.lean: what one frame of the weights fixes for kits, with and without one function. -/
import KL.SetsSystem
import KL.FinalSets
import KL.FinalKitsCheck
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)}
theorem Proof.reading (frame : ∀ kit, ((sets kit).files 0).schedules.model.frame = ((sets 0).files 0).schedules.model.frame)
    (noCollision : let text kit := let files := (sets kit).files 0; reading files.schedules files.layout false; ∀ kit, hexDigest (text 0) = hexDigest (text kit) → text 0 = text kit) (i j) :
    reading ((sets i).files 0).schedules ((sets i).files 0).layout false = reading ((sets j).files 0).schedules ((sets j).files 0).layout false :=
  have k i := noCollision i (tied_eq (Final.Proof.tie ((sets 0).setup 0)) (Final.Proof.tie ((sets i).setup 0)) false (frame i).symm)
  (k i).symm.trans (k j)
/-- Kits under one frame whose statements fix no part have one format, short of a collision. -/
theorem oneFrame_ofUnfixed (frame : ∀ kit, ((sets kit).files 0).schedules.model.frame = ((sets 0).files 0).schedules.model.frame)
    (noCollision : let text kit := let files := (sets kit).files 0; reading files.schedules files.layout false; ∀ kit, hexDigest (text 0) = hexDigest (text kit) → text 0 = text kit)
    (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) : OneFrame sets :=
  ⟨frame, noCollision, fun i j w => carried ((sets i).setup 0) ((sets j).setup 0) ((frame i).trans (frame j).symm) (fun _ => Proof.reading frame noCollision i j) w (free j _)⟩
variable (one : OneFrame sets)
include one
/-- **Under one frame** two kits have one function, unless one is short bf16 and the other long. -/
theorem same_or (kit other) : let lineup kit := ((sets kit).files 0).layout.lineup
    Same sets kit other ∨ (lineup kit matches .exact .. ∧ lineup other matches .far ..) ∨ (lineup kit matches .far .. ∧ lineup other matches .exact ..) := by
  have k := Lineup.bytes_inj (drawing_inj (Layout.bytes_apart (Proof.reading one.frame one.noCollision kit other)).2).1
  refine (em _).imp (Lineup.core_of k) fun a => ?_
  obtain ⟨_, _, _, _, _, _, ⟨u, v⟩ | ⟨u, v⟩⟩ := Lineup.afar_not k a <;> simp [u, v]
/-- The ending, which the spec fixes (KL/FinalVariant), says which: kits with the same ending have one function. -/
theorem same_iff (kit other) : Same sets kit other ↔ ((sets kit).setup 0).ending = ((sets other).setup 0).ending :=
  ⟨fun h => (Lineup.core_framed h).2, Lineup.core_of (Lineup.bytes_inj (drawing_inj (Layout.bytes_apart (Proof.reading one.frame one.noCollision kit other)).2).1)⟩
/-- All rooms read the same tensors off a vector. -/
theorem Proof.tensors (i j r s) (x : List ℕ → ZMod HashCore.F128.p128) : ((sets i).files r).layout.at .weight x x = ((sets j).files s).layout.at .weight x x := by
  obtain ⟨⟨-, -, -, -, o, b⟩, -⟩ := Layout.bytes_apart (Proof.reading one.frame one.noCollision i j)
  simp only [Bool.false_eq_true, if_false] at o b
  rw [((sets i).alike r).layout, ((sets j).alike s).layout, Layout.at, tensors_only o, Layout.branch, b trivial]; rfl
theorem Proof.vectors (i j U f c log) : (Guarded.weightsOf (Klv.pairOf ((sets i).files 0).schedules ((sets i).files 0).layout) U f c log).map (·.1) = (Guarded.weightsOf (Klv.pairOf ((sets j).files 0).schedules ((sets j).files 0).layout) U f c log).map (·.1) :=
  (Cards.framed_read U f (Proof.reading one.frame one.noCollision i j) ((one.frame i).trans (one.frame j).symm)).1 c log
theorem Proof.agree (w : Weights sets) (i j) (same : Same sets i j) : (sets i).nextToken (w.1 i) = (sets j).nextToken (w.1 j) ∧
    (∀ room room', ((w.1 i).at room).function.map (·.logits ((w.1 i).at room).tensors) = ((w.1 j).at room').function.map (·.logits ((w.1 j).at room').tensors)) ∧
    ∀ prompt output, (∃ room, ((sets j).setup room).WellFormed prompt output) → (sets i).ValidOutput (w.1 i) prompt output → (sets j).ValidOutput (w.1 j) prompt output :=
  ((Rooms.setsAgree (sets i) (sets j) ((one.frame i).trans (one.frame j).symm) fun _ => Proof.reading one.frame one.noCollision i j).2 _ _ ((w.2 i).trans (w.2 j).symm)).2 (Lineup.core_framed same).2
/-- Weights that hush one first program hush all. -/
theorem Proof.hushed {i j r s y} {x : List ℕ → ZMod HashCore.F128.p128} (a : ((sets i).files r).layout.lineup.hushed (((sets i).files r).layout.at .weight x x)) (b : ((sets j).files s).layout.lineup.hushed y) :
    ((sets j).files s).layout.lineup.hushed (((sets j).files s).layout.at .weight x x) := by
  unfold Lineup.hushed at a b ⊢
  rw [Rooms.Proof.near _ r 0] at a; rw [Rooms.Proof.near _ s 0] at b ⊢
  obtain e | e | e := same_or one i j
  · rw [← show _ = _ from e, ← tensors one i j r s]; exact a
  · exact absurd e.1 (by revert a; dsimp only; cases ((sets i).files 0).layout.lineup <;> simp [Lineup.core])
  · exact absurd e.2 (by revert b; dsimp only; cases ((sets j).files 0).layout.lineup <;> simp [Lineup.core])
end KL.Final.Sets
