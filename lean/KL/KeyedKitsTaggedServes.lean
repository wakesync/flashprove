-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsTaggedServes.lean: completeness with links for kits whose batches hash a tag, and what their indexer makes and asks. -/
import KL.KeyedKitsServes
import KL.KeyedKitsIndexed
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing (Completeness renewing)
variable {J : Final.Beside} (rule : Rule J)
variable (formed : J.Formed)
include formed

/-! ## The indexer -/

variable [Lifetime] {Key : Type} (room : Key → Σ kit, (J.sets kit).Room)
omit rule
omit formed in
/-- Each key's index is that of its room. -/
theorem at_index (h name) : let setup := (J.sets (room name).1).setup (room name).2
    (index J room).evaluate h name = (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h := by
  have e : (index J room).evaluate h name = (Indexed.Rooms.index (J.sets (room name).1) (Key := ℕ) (.ofNat _)).evaluate h (room name).2 := by
    simp [index, evaluate_mapM, List.getElem?_eq_getElem (show (room name).1.1 < (List.finRange (J.last + 1)).length by simp [Fin.is_le])]
  rw [e, Indexed.Rooms.Proof.at_index, Fin.ofNat_val_eq_self]
theorem index_honest (h name places) : (J.sets (room name).1).sealing.Honest h ((index J room).evaluate h name) ⟨(room name).2, places⟩ :=
  ((Indexed.Rooms.Proof.at_index id h (room name).2).trans (at_index room h name).symm :) ▸ Indexed.Rooms.Proof.honest (formed (room name).1) id h (room name).2 places
/-- The rule changes none of its queries. -/
theorem index_plain : (index J room).underRule endRule = index J room :=
  have each kit : Credit.Only (HashCore.Game.use · ≠ 44) (Indexed.Rooms.index (J.sets kit) (Key := ℕ) (.ofNat _)) Any :=
    (Credit.Only.each fun i _ => Final.Keyed.Proof.plainIndex (formed kit i).1 _).seq fun _ _ => trivial
  Credit.Only.ruled (Q := Any) ((Credit.Only.each fun kit _ => each kit).seq fun _ _ => trivial)
/-- Its queries, and those of pasting. -/
theorem index_counted (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) : FewAlg (index J room) (2 ^ 54) Any ∧
    ∀ place made heads proof, FewAlg ((seals J).pasted place made heads proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any := by
  refine ⟨(Indexed.Proof.few_map _ (Indexed.Rooms.Proof.few_each (c := fun kit => ((J.sets kit).last + 1) * 2 ^ 49) (fun kit => ?_) _)).mono (fun _ => id) ?_,
    fun place _ _ _ => (Indexed.Rooms.Proof.counted (formed place.1) id).2 ..⟩
  · exact (Indexed.Proof.few_map _ (Indexed.Rooms.Proof.few_each (fun i => Indexed.Proof.shortIndex ((J.sets kit).setup i) (formed kit i).1 _) _)).mono (fun _ => id) (by simp)
  rw [List.sum_map_mul_right, ← Fin.sum_univ_def]; omega
end KL.Keyed.Beside
