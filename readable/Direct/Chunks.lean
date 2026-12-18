-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A table is live where its chunks are. -/
import Direct.ChunkDigits
import Direct.TensorForms
import Protocol.Relation
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open List
variable [Setting] {j1 along j2 : Axes} {η : Place} {t : Grid.V}
theorem chunksOf_live (f : Fitted (j1 ++ along ++ j2)) (p : ∀ a ∈ j1 ++ along ++ j2, 0 < a.size)
    (s : ∀ a ∈ along, ∀ m ∈ a.masks, m.switch.isSome) (r : InRange η) :
    (chunksOf j1 along j2).elim 1 (·.liveAt (index (Readable.bare (j1 ++ j2)) η)) = ind (Alive (j1 ++ along ++ j2) η) ∧
    ∀ x ∈ chunksOf j1 along j2, x.bounds.prod = Readable.volume (j1 ++ j2) := by
  obtain ⟨y, a⟩ := exists_spelt r (A := j1) fun v m => p v (by simp [m])
  obtain ⟨z, b⟩ := exists_spelt r (A := j2) fun v m => p v (by simp [m])
  have h := a.append b; clear a b
  unfold chunksOf; extract_lets _ all masks; change Spelt _ _ all _ at h; generalize y ++ z = y at h
  have mem v (n : v.masks ≠ []) : v ∈ all ++ along ↔ v ∈ j1 ++ along ++ j2 := by simp only [mem_append, h.same v n]; tauto
  have on v (k : v ∈ all ++ along) m (c : m ∈ v.masks) : let x := m.switch.elim (m.words, all.idxOf v) (·.2, all.length)
      maskValue x.1 (y.getD x.2 0) = ind (m.On (η { v with masks := [] })) := by
    have k' := (mem v (ne_nil_of_mem c)).1 k; have F := f v k' m c; have lt : η { v with masks := [] } < v.size := r _ (p v k')
    rw [← F.value lt]; cases e : m.switch with
    | none => exact congrArg _ (h.at ((mem_append.1 k).resolve_right fun k => by simpa [e] using s v k m c) (ne_nil_of_mem c))
    | some w => rw [F.2 w e _ lt]; simp [← h.digits.length_eq]
  have all' : (∀ x ∈ masks, maskValue x.1 (y.getD x.2 0) = 1) ↔ Alive (j1 ++ along ++ j2) η := by
    simp only [masks, forall_mem_flatMap, forall_mem_map]
    exact ⟨fun u v k m c => have k := (mem v (ne_nil_of_mem c)).2 k; ind_eq_one.1 ((on v k m c).symm.trans (u v k m c)),
      fun u v k m c => (on v k m c).trans (ind_pos (u v ((mem v (ne_nil_of_mem c)).1 k) m c))⟩
  rw [← all']; split
  · simp [*]
  refine ⟨?_, by rintro _ ⟨⟩; exact h.volume⟩
  rw [← h.index]; refine (overAll_at h.box _).trans ?_
  rw [map_congr_left (g := fun x => ind (maskValue x.1 (y.getD x.2 0) = 1)), prod_ind]; · simp only [mem_sortBy, mem_eraseDups]
  simp only [mem_sortBy, mem_eraseDups, masks, forall_mem_flatMap, forall_mem_map]
  exact fun v k m c => (on v k m c).trans (by rw [on v k m c, ind_eq_one])
/-- **The grid that a function declares.** -/
theorem fair_table {x : Table.V} {card slots lanes fields} (e : t = ⟨x, card, Readable.bare j1, Readable.bare along, Readable.bare j2,
      Readable.bare slots, lanes, fields, (card :: j1 ++ along ++ j2 ++ slots).map (·.masks)⟩) (paged : x.paged = chunksOf j1 along j2)
    (axes : proper (Grid.axes.V t)) (bare : card.masks = []) (able : pageable j1 along j2 (slots ++ lanes))
    (cut : x.paged.isSome → x.slots = Readable.volume slots)
    (f : Fitted (j1 ++ along ++ j2)) (lanes' : Readable.volume lanes = 32)
    (sizes : x.J1 = Readable.volume j1 ∧ x.A = Readable.volume along ∧ x.J2 * x.slots = Readable.volume (j2 ++ slots))
    (plain : x.zeros = 0 ∧ x.coded = [] ∧ x.aside = false) (align : 0 < x.align) :
    t.Fair ∧ Grid.sized.V t = card :: (j1 ++ along ++ j2) ++ slots ++ lanes := by
  have ax : Grid.axes.V t = card :: Readable.bare (j1 ++ along ++ j2) ++ Readable.bare slots ++ lanes := by simp [e, Grid.axes.V, Grid.place.V, bare_append]
  simp only [pageable, proper, decide_eq_true_eq, all_eq_true] at able axes
  have u : Unmasked (Grid.axes.V t) := ax ▸ forall_mem_cons.2 ⟨bare, forall_mem_append.2 ⟨forall_mem_append.2 ⟨unmasked_bare, unmasked_bare⟩, fun v m => able.1 v (mem_append_right _ m)⟩⟩
  replace axes : Proper (Grid.axes.V t) := ⟨axes.1, fun a m => ⟨(axes.2 a m).2, u a m⟩, fun a m => (axes.2 a m).1⟩
  have p := axes.2.2
  simp only [ax, Unmasked, cons_append, forall_mem_cons, forall_mem_append (l₂ := lanes), forall_mem_append (l₂ := Readable.bare slots)] at u p
  have sized : Grid.sized.V t = card :: (j1 ++ along ++ j2) ++ slots ++ lanes := by
    have k (A : Axes) : masked (Readable.bare A ++ lanes) (A.map (·.masks)) = A ++ lanes := by
      induction A with
      | nil => exact (Unmasked.bare (unmasked_masked (by simp))).symm.trans (bare_masked.trans (Unmasked.bare u.2.2))
      | cons a A ih => exact masked_cons.trans (congrArg _ ih)
    rw [← k, Grid.sized.V, ax]; simp [e, Readable.bare, unmask u.1]
  have mem v (k : v ∈ Grid.sized.V t) m (c : m ∈ v.masks) : v ∈ j1 ++ along ++ j2 := by
    simp only [sized, cons_append, mem_cons, mem_append (t := lanes), mem_append (t := slots)] at k
    obtain rfl | (k | k) | k := k; exacts [by simp [u.1] at c, k, by simp [able.1 v (mem_append_left _ k)] at c, by simp [u.2.2 v k] at c]
  have live η := chunksOf_live (η := η) f (fun a m => (p.2.1.1 _ (mem_bare m) :)) able.2.1
  refine ⟨⟨axes, fun v k m c => f v (mem v k m c) m c, e ▸ lanes', by simpa [e, volume_append] using sizes, e ▸ plain, e ▸ align,
    ⟨fun η r => ?_, fun y k => ?_⟩, fun v k m c => ?_⟩, sized⟩
  · rw [show Alive _ η ↔ _ from ⟨(·.sub (by simp +contextual [sized, subset_def, or_imp])), fun a v k m c => a v (mem v k m c) m c⟩, ← (live η r).1, e,
      Table.V.liveAt, paged, bare_append]
  · subst e; exact ⟨by simpa [volume_append] using (live 0 .zero).2 y (paged ▸ k), (cut (Option.isSome_of_mem k)).trans volume_bare.symm⟩
  replace k := mem v k m c
  refine ⟨(able.2.2 v k).resolve_left (ne_nil_of_mem c), ?_⟩
  rw [e]; simp only [mem_append] at k ⊢
  obtain (k | k) | k := k; exacts [.inl (.inl (mem_bare k)), .inr ⟨mem_bare k, able.2.1 v k m c⟩, .inl (.inr (mem_bare k))]
theorem _root_.Readable.Grid.V.Fair.bit (h : t.Fair) {n} (lt : n < Table.chunks.V t.table) : Bit (t.table.liveAt n) := by
  cases e : t.table.paged with
  | none => exact .inr (by rw [Table.V.liveAt, e]; rfl)
  | some x =>
    have s := h.sizes.2.2; have n := h.axes.1
    rw [(h.paged.2 x e).2, volume_append, Nat.mul_left_inj (a := Readable.volume t.slots)
      (prod_pos (forall_mem_map.2 fun v m => h.axes.2.2 v (by simp [Grid.axes.V, m]))).ne'] at s
    obtain ⟨η, r, -, rfl⟩ := exists_index (A := t.j1 ++ t.j2) (n.sublist (by simp only [Grid.axes.V, Grid.place.V]; grind)) .zero
      (by rwa [volume_append, ← s, ← h.sizes.1])
    rw [← h.paged.1 η r, ind]; split; exacts [.inr rfl, .inl rfl]
end Readable.Direct
