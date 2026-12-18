-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BudgetQuiet.lean: only the model's own layers count against the budgets. -/
import KL.BudgetRead
namespace KL.Menu
open Spec Budget
attribute [-instance] Depth.plain Spec.Reach.short
attribute [local instance] Depth.reach
variable [P : Depth] {fs : List Family} {w : Tensors} {F G : Family} {D : Llama.Dial} {i : ℕ}
/-- Outside the model's family and depth a family's kinds are off. -/
theorem Chosen.idle (C : Chosen fs w G) (m : F ∈ fs) (hi : i < layers) (n : ¬(F = G ∧ i < depth w)) : F.on (i + 1) w F.whole = 0 := by
  obtain rfl | z := C.others F m
  · exact (C.deep.2 _ hi).trans (if_neg fun x => n ⟨rfl, x⟩)
  · exact ((C.tidy F m).lead (i + 1) hi).resolve_right fun x => zero_ne_one (z.symm.trans x.2)
theorem part_off (T : F.Tidy w) (hi : i < layers) {q} (m : q ∈ F.parts) (z : F.on (i + 1) w q.1 = 0) : ∀ k ∈ q.2, F.on (i + 1) w k = 0 := (sum_bits (T.parts i hi q m).2).2.1 ((T.parts i hi q m).1.symm.trans z)
def named : Dsl.Scheme → String | .transformer => "ints" | .hybrid => "super" | _ => "wide"
/-- Its kinds lie in its layers, and tell its scheme. -/
def Plain (F : Family) (w : Tensors) (i : ℕ) : Prop := ∀ x ∈ F.whole :: F.parts.flatMap (·.2), ∀ k ≠ .stream, ¬(Depth.far ∧ ofWide k) → switchKey k = F.key x → F.name = named (schemeOf k) ∧ (F.on (i + 1) w F.whole = 0 → F.on (i + 1) w x = 0)
theorem plain_ints (T : F.Tidy w) (hi : i < layers) (e : F.name = "ints" ∧ ∀ q ∈ F.parts, q.1 = F.whole) (l : F.whole :: F.parts.flatMap (·.2) ⊆ ["block", "plain", "experts", "near", "far"]) : Plain F w i := fun x m k n _ y => by
  refine ⟨e.1.trans ?_, fun z => (List.mem_cons.1 m).elim (· ▸ z) fun m => let ⟨q, a, b⟩ := List.mem_flatMap.1 m; part_off T hi a (e.2 q a ▸ z) x b⟩
  rw [Family.key, e.1] at y; replace m := l m; revert y; revert x; cases k <;> simp only [switchKey] <;> (try split) <;> first | exact absurd rfl n | decide +kernel
theorem plain_super (T : F.Tidy w) (hi : i < layers) (e : F.name = "super" ∧ F.whole = "layer" ∧ F.parts = Super.Hybrid.family.parts) : Plain F w i := fun x m k n _ y => by
  have off q (a : q ∈ Super.Hybrid.family.parts) := part_off T hi (e.2.2 ▸ a); rw [e.2.1, e.2.2] at m; rw [Family.key, e.1] at y
  change x ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"] at m
  refine ⟨e.1.trans (by revert y; revert x; cases k <;> simp only [switchKey] <;> (try split) <;> first | exact absurd rfl n | decide +kernel), fun z => ?_⟩
  clear y; revert x; simp only [Super.Hybrid.family, e.2.1, List.forall_mem_cons, List.flatMap_cons, List.cons_append, List.nil_append] at off z ⊢; simp [off, z]
theorem settled {gs} (e : switches gs = switches fs) (k : ok gs) (h : (body gs).Format w) (all : (∀ F ∈ gs, F.Tidy w) → ∀ F ∈ gs, ∀ i < layers, Plain F w i) {S H} (m : H ∈ gs) (name : H.name = named S ∧ S.whole) (on : H.on 0 w "family" = 1) :
    ∀ i < layers, ∀ k ≠ .stream, (counted fs w).has i k → i < depth w ∧ schemeOf k = S := fun i hi x n y => by
  obtain ⟨G, C⟩ := chosen k h.1; obtain rfl := (C.others H m).resolve_right (on ▸ one_ne_zero)
  obtain ⟨a, b⟩ := of_decide_eq_true y; obtain ⟨a, c, -⟩ := (of_decide_eq_true a).resolve_left n; replace b := b.resolve_left n
  obtain a | a := List.mem_cons.1 (e ▸ a); · refine absurd a ?_; cases x <;> simp only [switchKey] <;> (try split) <;> decide +kernel
  obtain ⟨F, u, a⟩ := List.mem_flatMap.1 a; obtain ⟨z, v, a⟩ := List.mem_map.1 a; obtain ⟨p, q⟩ := all C.tidy F u i hi z v x n c a.symm
  obtain ⟨rfl, lt⟩ := not_not.1 fun r => zero_ne_one ((q (C.idle u hi r)).symm.trans (a ▸ b :))
  refine ⟨lt, ?_⟩; have := p.symm.trans name.1; revert this; have := name.2; revert this; unfold schemeOf; split_ifs <;> cases S <;> decide +kernel
/-- **What counts lies in the model's layers.** -/
theorem quiet (s : fulfilled D) (p : Depth.parted) (h : (body (families D)).Format w) {S : Dsl.Scheme} (whole : S.whole) (has : ∃ F ∈ families D, F.name = named S) (on : w 0 ("mask/" ++ named S ++ "/" ++ "family") [0] = 1) :
    ∀ i < layers, ∀ k ≠ .stream, (counted (families D) w).has i k → i < depth w ∧ schemeOf k = S := by
  obtain ⟨H, m, e⟩ := has
  cases f : Depth.far
  · have c := of_decide_eq_true (of_decide_eq_true (fulfilled.near s f)).1
    refine settled rfl c.2.1 h (fun T F u i hi => ?_) m ⟨e, whole⟩ (by rwa [Family.on, Family.key, e])
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨b, rfl⟩⟩ | ⟨n, -⟩ := mem_nearby.1 (families_near (D := D) f ▸ u); rotate_right; · exact absurd p n
    · exact plain_ints (T _ u) hi ⟨rfl, List.forall_mem_singleton.2 rfl⟩ (List.subset_append_left _ ["near", "far"])
    · exact plain_super (T _ u) hi ⟨rfl, rfl, rfl⟩
    have g := c.2.2.2.2.2.2.2.2 b; have z := Broad.in_block g.2.1 (tidy_seen g.1 (T _ u)) (h.2 _ u) hi (Nat.succ_ne_zero i); have o := part_off (T _ u) hi (.head _)
    have v x (a : x ∈ ["block", "q", "k", "o", "down"]) : Broad.family.on (i + 1) (broadParts.seen w) x = broad.on (i + 1) w x := on_seen g.1 (by revert x; simp [Broad.family]) _
    intro x a k n _ y; change x ∈ ["block", "plain", "experts", "q", "k", "o", "down"] at a
    refine ⟨?_, fun r => ?_⟩
    · change _ = "mask/" ++ "wide" ++ "/" ++ x at y; change "wide" = _; revert x; cases k <;> simp only [switchKey] <;> (try split) <;> first | exact absurd rfl n | decide +kernel
    have t x (a : x ∈ Broad.normedKinds) : broad.on (i + 1) w x = 0 := v x (.tail _ a) ▸ (z x a).resolve_right fun d => zero_ne_one (r.symm.trans (v _ (.head _) ▸ d.2.1))
    exact (List.mem_cons.1 a).elim (· ▸ r) fun a => (List.mem_append (s := ["plain", "experts"]) |>.1 a).elim (o r x) (t x)
  obtain ⟨x, rfl, k, d⟩ := reached.cells (fulfilled.far s f).1; let N := Reach.dealOf farthest
  replace h : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr (d ▸ h)
  refine settled (d ▸ (far_same x).2) (of_decide_eq_true k).1.2.2 h (fun T F u i hi => ?_) (H := Reach.mix H (if H.name = "ints" then Reach.ints x else if H.name = "super" then Reach.super else H)) (by rw [Reach.families_mix]; exact List.mem_map.2 ⟨H, d ▸ m, rfl⟩) ⟨e, whole⟩ (by rwa [← e] at on)
  obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ | rfl := (Reach.mem_families x).1 u
  · exact plain_ints (T _ u) hi ⟨rfl, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩⟩ (List.Subset.refl _)
  · exact plain_super (T _ u) hi ⟨rfl, rfl, rfl⟩
  intro z a k n c y; change z ∈ ["block", "plain", "experts", "q", "k", "o", "down"] at a; change _ = "mask/" ++ "wide" ++ "/" ++ z at y
  refine absurd ⟨f, ?_⟩ c; revert z; cases k <;> simp only [switchKey] <;> (try split) <;> first | exact absurd rfl n | decide +kernel
/-- **From the text to the masks.** -/
theorem Agrees.returns {model parts bounds} (A : Agrees fs w model parts) (off : ∀ i < layers, ∀ k ≠ .stream, (counted fs w).has i k → i < depth w ∧ schemeOf k = model.scheme) (k : Budget.Keeps layers bounds (model.counts Depth.grain parts)) :
    Budget.Keeps layers bounds (counted fs w) := k.mono fun i hi x h => by
  by_cases n : x = .stream; · subst n; exact ⟨rfl, List.forall_mem_singleton.2 (congrArg (· / 512) A.wide).ge⟩
  have s := off i hi x n h; have := (A.live i s.1).2 x n s.2
  exact ⟨this.1.2 h, fun z m => (A.wide ▸ this.2 h z m :).ge⟩
end KL.Menu
