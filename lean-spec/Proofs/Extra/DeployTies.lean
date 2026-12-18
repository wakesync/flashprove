-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq

/-! What the test of ties gives. -/

noncomputable section
namespace Proofs.Extra.Deploy
open Statements

def Tested {n files plans} (X : @Ties n files plans) (batches : Fin n → ℕ) : Prop := ∃ (label : Fin n → Bytes) (label' : Fin X.count → Bytes),
  let T i := ((files i).contents 0).schedules
  let variant i := KL.Bond.seatOf (label i) (T i) (plans i)
  let ties : List KL.Bond.Placed := List.ofFn fun e => (X.setupOf e, X.masterOf e, KL.Bond.strapOf (label' e) false (T (X.setupOf e)) (X.tie e).sameWeights.contents (X.tie e).joint)
  ∃ more others, KL.Bond.circle (List.ofFn variant ++ more) others ties ∧ (∀ i, batches i ≤ KL.Bond.batchesOf ties i (variant i))

theorem passTest_gives {n files plans} {X : @Ties n files plans} {batches} (tested : Tested X batches) (one : ∀ e e', X.masterOf e = X.masterOf e' → (X.labels e).2.1 = (X.labels e').2.1 ∧ (X.labels e).2.2.1 = (X.labels e').2.2.1) :
    X.Consistent ∧ n ≤ 16 ∧ X.Fit ∅ ∧ ∀ i, let T := ((files i).contents 0).schedules
      max (batchOpens T) (X.opens i) * (batches i + 1) ≤ batchOpens T * batchesPerCopy T (plans i) := by
  obtain ⟨label, label', more, others, yes, counts⟩ := tested
  have moved {l more others} {ties : List KL.Bond.Placed} (yes : KL.Bond.circle (l ++ more) others ties) (own : ∀ b ∈ ties, b.1 < l.length) :
      KL.Bond.circle l (more ++ others) ties := by
    obtain ⟨⟨a, b⟩, c, d⟩ := of_decide_eq_true yes
    refine decide_eq_true ⟨⟨by rw [List.length_append] at a; omega, b⟩, fun x m => c x (by rw [List.zipIdx_append]; exact List.mem_append_left _ m), fun t m => ?_⟩
    have k := d t m
    rwa [List.getElem?_append_left (own t m), List.append_assoc] at k
  obtain ⟨sizes, room, each⟩ := KL.Bond.circle_gives (moved yes (by simp))
  refine ⟨fun e e' same => ?_, sizes.1, ⟨sizes.2, fun _ _ => False.elim, fun j => ?_⟩, fun i => ?_⟩
  · obtain ⟨-, told⟩ := (each e).2.2 e' same.symm
    exact ⟨congrArg Prod.fst told, congrArg Prod.snd told, one e e' same⟩
  · have le := (each (X.maker j)).2.1
    rw [X.makes] at le
    simp only [Counts.opens_eq, Counts.serves_eq]
    exact le
  · obtain ⟨places, ⟨own, tied⟩, le⟩ := room i _ (counts i)
    simp only [Ties.opens, Counts.opens_eq, Counts.serves_eq]
    exact (Nat.mul_le_mul_right _ (max_le own (le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun _ _ => (and_iff_left rfl).symm) fun _ _ => rfl) (tied false)))).trans le

end Proofs.Extra.Deploy
