-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachNear.lean: weights in the format of a class past one slot are in the format of its families for one slot. -/
import KL.MenuLineTotal
namespace KL.Menu
open Spec
attribute [-instance] Depth.plain
attribute [local instance] Depth.reach
variable [P : Depth] {D : Llama.Dial} {W : World} {w : Tensors}
def Unwide (w : Tensors) : Prop := w 0 "mask/wide/family" [0] = 0 ∧ ∀ i < layers, w (i + 1) "mask/wide/block" [0] = 0
omit P in
theorem pruned_val {z} (h : ∀ n l e, z n l → W n (vals e l) = 0) : ∀ (a : Ex) e, (pruned z a).val W e = a.val W e
  | .leaf n l, e => by rw [pruned]; split; exacts [(h _ _ _ ‹_›).symm, rfl]
  | .add a b, e => by have x := pruned_val h a e; have y := pruned_val h b e; simp only [pruned]; split_ifs with p q <;> simp only [Ex.val, ← x, ← y]; exacts [by rw [p]; exact (add_zero _).symm, by rw [q]; exact (zero_add _).symm]
  | .mul a b, e => by
    have x := pruned_val h a e; have y := pruned_val h b e; simp only [pruned]; split_ifs with p <;> simp only [Ex.val, ← x, ← y]
    rcases p with p | p <;> simp only [p, Ex.val, mul_zero, zero_mul]
  | .sum v a, e => by have x := pruned_val h a; simp only [pruned]; split_ifs with p <;> simp only [Ex.val, ← x]; simp [p]
  | .num _, _ | .tie .., _ => rfl
omit P in
theorem among_holds {z R S more} (c : among z R S more) (h : ∀ n l e, z n l → W n (vals e l) = 0) (k : S.Hold W) (x : ∀ a ∈ more, ∀ e, Ok e → a.val W e = 0 := by nofun) : R.Hold W := fun e he => Rules.at_claims.2 fun q m => by
  have one {X : Rules} (k : X.Hold W) (m : (pruned z q.1, q.2) ∈ X.claims.map fun q => (pruned z q.1, q.2)) : Meets q.2 (q.1.val W e) := by
    obtain ⟨p, x, y⟩ := List.mem_map.1 m; obtain ⟨y, u⟩ := Prod.mk.inj y
    rw [← pruned_val h, ← y, pruned_val h, ← u]; exact Rules.at_claims.1 (k e he) p x
  by_contra no
  refine no (one k ((List.isSublist_iff_sublist.1 c).subset (List.mem_filter.2 ⟨List.mem_map_of_mem m, decide_eq_true ⟨fun ⟨a, b⟩ => no ?_, fun a => no (one (X := { zero := more }) (fun e he => ⟨fun a m => x a m e he ▸ dvd_zero _, nofun, nofun⟩) a)⟩⟩)))
  rw [← pruned_val h, show pruned z q.1 = _ from a]; cases u : q.2; exacts [dvd_zero _, b _ u]
theorem Unwide.off (h : Unwide W.weights) (n l e) (k : wideOff n l) : W n (vals e l) = 0 := by
  obtain ⟨rfl, rfl | ⟨k, le⟩⟩ := of_decide_eq_true k; · exact h.1
  have : n.layer = n.layer - 1 + 1 := congrArg Nm.layer k
  rw [k]; exact h.2 _ (by omega)
theorem unwide_of (f : Reach.unserved.Format w) : Unwide w := ⟨Reach.off f, fun i hi => by
  obtain ⟨V, b, rfl, h⟩ := f
  have := (h _ ok_zero).zero (broad.switch (i + 1) "block") (.tail _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .head _⟩)))
  exact eq_of_small (by rw [sub_zero]; exact this) (b.small ..) (by simp)⟩
theorem far_parted (f : Depth.far) : Depth.parted ∧ Depth.broad = false ∧ Depth.reach = .far := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | exact ⟨rfl, rfl, rfl⟩ | cases f
omit P in
theorem seen_eq {K L : Parts} (h : { K with cells := L.cells } = L) : K.seen = L.seen := by rw [← h]; rfl
theorem ints_seen_far (x) : (Reach.intsParts x).seen = (intsParts ⟨some x⟩).seen := seen_eq rfl
theorem pick_seen_far : Reach.pickParts.seen = pickParts.seen := seen_eq rfl
/-- The checks on the families for one slot, in any class. -/
theorem near_suited (s : fulfilled D) : suited D lone ∧ apart (nearby D) ∧ Sized.tame := by
  cases f : Depth.far
  · have k := of_decide_eq_true (fulfilled.near s f); exact ⟨checked.suited k.1, families_near (D := D) f ▸ k.2.1, k.2.2⟩
  obtain ⟨x, rfl, k, -⟩ := reached.cells (fulfilled.far s f).1; have b := of_decide_eq_true (of_decide_eq_true (fulfilled.far s f).2).2.2
  exact ⟨b.1.1, b.1.2, (far_parted f).2.2 ▸ (of_decide_eq_true (of_decide_eq_true k).2.1.2.1).2.1⟩
/-- **The bridge.** -/
theorem near_format (s : fulfilled D) (h : (body (families D)).Format w) : (body (nearby D)).Format w := by
  cases f : Depth.far; · rwa [families_near f] at h
  obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s f).1; have a := of_decide_eq_true (fulfilled.far s f).2; obtain ⟨⟨c, -⟩, ⟨b, b'⟩, -⟩ := of_decide_eq_true a.2.2
  let N := Reach.dealOf farthest; have p := far_parted f
  have u := unwide_of (h.2 _ (e ▸ (@Reach.mem_families _ x ⟨2⟩ _).2 (.inr (.inr rfl))))
  have h' : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr (e ▸ h)
  obtain ⟨V, v, rfl, H⟩ := h.1
  have near : (common (nearby ⟨some x⟩)).Passes [] V.weights := ⟨V, v, rfl, among_holds b u.off H⟩
  refine ⟨near, fun F m => ?_⟩
  obtain ⟨-, ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, -⟩⟩ | ⟨y, -⟩ := mem_nearby.1 m; rotate_left 2; exact absurd y (by simp [p]); exact absurd p.1 y
  · have := Reach.Int.format_old (w := (Reach.intsParts x).seen V.weights) (h'.2 _ ((Reach.mem_families x).2 (.inl ⟨y, rfl⟩)))
    rw [ints_seen_far, ← p.2.2] at this; exact this
  have m' := (Reach.mem_families x).2 (.inr (.inl ⟨y, rfl⟩))
  obtain ⟨U, sm, fill⟩ := (Reach.all_served k a.1.1 _ m').once _ ((chosen (of_decide_eq_true k).1.2.2 h'.1).choose_spec.tidy _ m') (h'.2 _ m')
  let X : World := fun n => if n.kind = .cell then U n else V n
  have bX : Based [] X := ⟨fun n l => by simp only [X]; split; exacts [sm .., v.small ..], nofun⟩
  exact (forced_nearby lone_broad c _ m).format X bX ((chosen (of_decide_eq_true c).2.1 near).choose_spec.tidy _ m) (among_holds b' nofun (fill X (fun n k => if_pos k.1) bX rfl))
end KL.Menu
