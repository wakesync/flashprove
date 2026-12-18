-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Free variables of the rules on ranked experts. -/
import Direct.MenuWide
namespace Readable.Direct.Broader
open KL KL.Spec KL.Ints Nemotron KL.Broad
open KL.Menu (Depth)
open KL.Wide (leader)
attribute [local instance] KL.Broad.aimed
variable [Setting] [Booked] [Depth] [M : Outline] {B : Batch} [S : Classy B]
set_option maxHeartbeats 400000 in
theorem rank_syntax (j : ℕ) (A A' : Axes) : let K := partK j; let D := Seats.dict B; let f (D : Dict) z := Loose K z ∧ Exactly K D (Spec.Ex.free z)
    let q k := (ranking B j).zero.getD k 0; let o k := (lines B j).own.zero.getD k 0; let u k := (sharing B j).zero.getD k 0
    (∀ z ∈ [q 0, q 1, q 4, q 6, u 3, u 4, u 5], f ((rank, A) :: D) z) ∧ (∀ z ∈ [o 0, o 2, o 3, q 3], f ((expert, A) :: D) z) ∧ f D (q 2) ∧
    ∀ z ∈ [u 0, u 1], f ((leader, A) :: (other, A') :: D) z := by
  have ne : (Ints.share.finer 8).2 ≠ [] := by decide
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, ranking, lines, sharing, tab, List.getD_cons_succ, List.getD_cons_zero]
  constructorm* _ ∧ _ <;> first
    | (with_reducible apply Loose.sub); rfl | (with_reducible apply Loose.add); first | exact Masks.head_add | exact Masks.head_number_mul (by omega)
    | exactly [KL.Broad.parts, ne]
end Readable.Direct.Broader
