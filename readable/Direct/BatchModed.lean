-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The public lists of a batch tell its layout. -/
import Direct.Valid
noncomputable section
namespace Readable.Roll
open KL KL.Klv KL.Bridge
/-- The layout that the lists show. -/
def Job.layoutIn (J : Job) (σ : Leaves Direct.F) : Bool → Array ℕ := Classical.epsilon fun l => ∃ m, l = J.lay m ∧ Inside J.lists σ (J.M.data m)
/-- The lists tell the layout. Behind a prompt, half of the slots are for clients. -/
structure Job.Moded (J : Job) (K : Key) (N : Labels) : Prop extends J.Lists K N where
  (shapes : J.lists ⊆ K.batch.shapes) (mode : ∀ m m', Inside J.lists (J.M.data m) (J.M.data m') → J.E m = J.E m' ∧ J.lay m = J.lay m')
  few : K.terms.prompted.isSome → ∀ m t, J.places m t → t.length ≤ K.slots / 2
variable {J : Job} {K : Key} {N L S Y H A v}
theorem Job.Moded.layoutIn (h : J.Moded K N) {σ m} (i : Inside J.lists σ (J.M.data m)) : J.layoutIn σ = J.lay m :=
  let ⟨_, e, j⟩ := Classical.epsilon_spec (p := fun l => ∃ m, l = J.lay m ∧ Inside J.lists σ (J.M.data m)) ⟨_, m, rfl, i⟩
  e.trans (h.mode _ _ fun q u l v => (j q u l v).symm.trans (i q u l v)).2
theorem Job.Moded.told (h : J.Moded K N) {T X D} : (J.told T X D).Moded K N := ⟨⟨h.data, h.sub, h.apart⟩, h.shapes, h.mode, h.few⟩
theorem full_moded (f : K.Formed N L) (s : Snug (K.slim N) L)
    (c : K.terms.prompted = none → K.shared → packedSizes { (K.papers N H A).unfed with verdicts := v } L = []) : (K.fullJob N L S Y).Moded K N := by
  have apart := (f.orderly s).apart.of_cons; have kind := f.kind (H := H) (A := A)
  unfold Key.fullJob Key.job; cases p : K.terms.prompted; cases e : K.shared
  · exact ⟨flat_lists apart (by simpa [e, Key.papers, Key.thin, Key.papersBy, p] using kind), nofun, fun _ _ _ => ⟨rfl, rfl⟩, by simp [p]⟩
  · have l := packed_lists (S := S) (Y := Y) apart p
    refine ⟨l, fun q m => ?_, fun m m' i => ?_, by simp [p]⟩
    · obtain ⟨r, u, k⟩ := List.mem_map.1 (l.sub q m); obtain ⟨y, n, rfl⟩ := List.mem_map.1 m
      have := (data_apart apart).2.2 _ (List.mem_map_of_mem u)
      have z := ((of_decide_eq_true (Even.need_nil.1 (c p e))).2.2.2.2.2.2.2.2 y n).2.1
      exact List.mem_map.2 ⟨r, u, Prod.ext k (Option.some.inj (this.symm.trans (k ▸ z)))⟩
    · obtain ⟨q, a, b⟩ := first_list (c p e)
      have size (m : (layouts (K.slim N).unfed).Mode) : (Papers.entries m.1).size ≤ K.slots := by
        simp only [Papers.entries, m.2.1, Array.size_map, Array.size_range]; split; exacts [by simp, (Nat.mul_div_cancel_left _ four_pos).le]
      have : Papers.entries m.1 = Papers.entries m'.1 := Array.ext (by simp only [Papers.entries, m.2.1, m'.2.1, Array.size_map]) fun y u w => by
        have lt := u.trans_le (size m)
        have := i _ (List.mem_map_of_mem a) _ (.cons (Nat.le_sub_one_of_lt lt) (.cons (b m _ lt).1 .nil))
        replace this := ((b m _ lt).2 _ (b m _ lt).1).symm.trans (this.trans ((b m' _ lt).2 _ (b m _ lt).1))
        simpa [u, w] using of_not_not fun e => one_ne_zero ((if_pos rfl).symm.trans (this.trans (if_neg e)))
      exact ⟨congrArg (packedBatch _).layout (by unfold Bridge.starts; rw [this]), by simp only [Option.elim, cond, packedJob, this]⟩
  · exact ⟨behind_lists apart (f.spans.2.2.2.2 (p ▸ rfl)) (p ▸ rfl) fun q m e => absurd (e ▸ (f.tidy.batch.1.listed.2 q m).1) (by decide),
      nofun, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ h => ((if_pos (if_pos (p ▸ rfl))).mp h).1⟩
end Readable.Roll
