-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedMany.lean: many proofs under keys, at setups that are fixed ahead and in which equal first bytes mean equal programs. After KL/FinalSetsMany. -/
import KL.PathsMember
import KL.FinalAny
import KL.SetsMove
noncomputable section
namespace KL.Final.Keyed.Proof
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
variable {J : Type} (f : J → Setup)
abbrev Seat := Σ j, (f j).Places
abbrev Brought := Σ j, (f j).KeyedProof
structure Kin : Prop where
  formed : ∀ j, (f j).Formed
  front : ∀ i j, (f i).schedules.describe.length = (f j).schedules.describe.length
  index : ∀ i j, (f i).indexFrame = (f j).indexFrame → (f i).schedules.index.labels = (f j).schedules.index.labels ∧ (f i).toPublicFiles.SameIndex (f j)
  alike : ∃ wide, Guarded.Alike (fun m : Seat f => (f m.1).kernel) (·.2) wide (fun _ => []) fun _ _ _ => True
def errorAt (total : ℚ≥0) (q n : ℕ) : ℝ≥0∞ := q / 2 ^ 128 + n * up (total + 65 / 2 ^ 132) + 2 * collisionError (q + n * 2 ^ 49)
theorem toldAt (s : Setup) (m σ) (fine : Final.Proof.Fine σ) (F) : let S := s.kernel.at (s.kernel.index.pieces.map (σ · |>.bytes)); ∀ f ∈ S.index.sure ++ S.index.far, f.Says { S.toGround with Format := F } (S.batchData m) 0 := by
  obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 s.accepted; rw [Final.Proof.ahead_eq] at yes
  have g : grants s.schedules := by
    have := (before_ok yes).2.2.2.2; clear yes; revert this; obtain ⟨⟨_, _ | _, _ | _⟩, _⟩ := s <;> exact fun this => (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 this).2).2
  obtain ⟨h, good, k⟩ := fine; have c := (Final.Proof.checked s.accepted).1
  refine List.forall_mem_append.2 ⟨Guarded.fed (S := { s.kernel with Format := F }) c.passes (fun m => ⟨fun _ => grants_ok _ g rfl _ _ (by obtain ⟨⟨_, _, _ | _⟩, _⟩ := s; exacts [blank_plain _ _, blank_under _ m.1 _]), (c.granted m).2⟩) _ m, fun f q => ?_⟩
  rw [List.map_congr_left fun x q => k x ((Guarded.pieces_ok c.passes).2.2 x q), ← evaluate_mapM]
  exact Listed.far_ok { s.meaning with Format := F } (before_ok yes).2.2.2.1 s.listed.1 good f q _
variable {f} (kin : Kin f) {total : ℚ≥0} (count : ∀ j, (f j).kernel.bounded (1 / 2 ^ 128) total)
include kin count
theorem roster : ∃ wide front, (∀ j, front = (f j).schedules.describe.length) ∧ AnyFiles.Roster (Guarded.underSeal (fun m : Seat f => (f m.1).kernel) (·.2) wide front fun m => (f m.1).indexFrame)
    (up (1 / 2 ^ 128)) (up (total + 1 / 2 ^ 140)) Final.Proof.Fine (Guarded.tagPlace front) fun _ _ _ => True := by
  obtain ⟨wide, k⟩ := kin.alike
  let front := ⨆ j, (f j).schedules.describe.length
  have e j : front = (f j).schedules.describe.length := by have : Nonempty J := ⟨j⟩; exact (iSup_congr (kin.front · j)).trans ciSup_const
  refine ⟨wide, front, e, Guarded.underSeal_roster (S := fun m : Seat f => (f m.1).kernel) (m := (·.2)) (frame := fun m => (f m.1).indexFrame) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (fun m => (Final.Proof.checked (f m.1).accepted).1.within (count _)) (fun m => kin.formed m.1)
    (fun m => by rw [e m.1, (Final.Proof.at_seats _ m.2).1]; simp) k (fun m => toldAt _ m.2) (fun i j x => ?_) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)⟩
  obtain ⟨l, a, b⟩ := kin.index _ _ x
  exact ⟨congrArg (fun q => (q.1, q.2, Word.point)) a, fun σ => by
    have : (f i.1).kernel.index.pieces = (f j.1).kernel.index.pieces := congrArg (List.flatMap _) l
    unfold Guarded.strungAt; rw [this]; exact b ..⟩
abbrev weightsAt (f : J → Setup) (c : Commitment) (log : QueryLog) := some fun j => (f j).extractor c log
/-- What a yes shows under the watched commitment to a safeguard. -/
def Right (w : ∀ j, Option (f j).Weights) (g : ∀ j, Option (f j).Safeguard) (p o : List Token) (r : Seat f × Option (List (ℕ × ℕ)) × ℕ) : Prop :=
  ∃ v ∈ w r.1.1, (f r.1.1).ValidOutput v p o ∧ ∀ l ∈ r.2.1, ∃ s ∈ g r.1.1, ∀ x, (r.2.2, x) ∈ l → (f r.1.1).IsVerdict v s p o x
end KL.Final.Keyed.Proof
