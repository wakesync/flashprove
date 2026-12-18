-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The references of a batch in bf16, by the bits under the roots. -/
import Floats.Bridges
import Floats.Resting
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List Bfloat
variable [Setting] {named : List Atom.V} {θ θ' : Tabs Direct.F} {i : ℕ}
theorem up_congr (e : θ i = θ' i) : up named θ i = up named θ' i := by unfold up exactly bitsOnly; rw [e]
theorem lift_bit {x : Direct.F} (h : Direct.Bit x) : Bit (.lift x) := by
  rcases h with rfl | rfl; exacts [.inl (by simp [Dya.lift]), .inr (by rw [Dya.lift, show (1 : Direct.F).valMinAbs = 1 by decide +kernel]; simp)]
theorem tame_up : Tame (up named θ) := fun i l e => by
  simp only [up, exactly, e, bitsOnly, true_and, Nat.reduceEqDiff, false_and, if_false]
  exact lift_bit (by split; exacts [.inl rfl, .inr (not_not.1 ‹_›)])
theorem up_bits (off : ∀ w ∈ weightsOf named, w.1 ≠ i) (h : ∀ l, Direct.Bit (θ i l)) : up named θ i = (.lift <| θ i ·) :=
    funext fun l => by
  rw [up, exactly, if_neg fun k => off _ k.2 rfl, bitsOnly]; split; swap; · rfl
  rw [(h l).resolve_right (And.right ‹_›)]
theorem down_up (off : ∀ w ∈ weightsOf named, w.1 ≠ i) (h : ∀ l, Direct.Bit (θ i l)) : tabsP (up named θ) i = θ i :=
  funext fun l => by rw [tabsP, up_bits off h, Dya.into_lift]
theorem up_down {Θ} (off : ∀ w ∈ weightsOf named, w.1 ≠ i) (h : ∀ l, Bit (Θ i l)) : up named (tabsP Θ) i = Θ i := by
  have k l : Direct.Bit (tabsP Θ i l) := (h l).imp (fun e => by simp [tabsP, e]) fun e => by simp [tabsP, e]
  rw [up_bits off k]; funext l
  rcases h l with e | e <;> simp [tabsP, e, Dya.lift, show (1 : Direct.F).valMinAbs = 1 by decide +kernel]
variable [Bfloat]
/-- What is fixed for a batch: the function, its weights θ, and what their format gives. -/
structure Bill where
  (first lo : ℕ) (all : List Site.V) (ys : List Ruled.V) (weights integers : List ℕ) (named : List Atom.V) (θ : Tabs Direct.F)
      (One : Prop)
  /-- The stacks at the start. -/
  stack : Array (Readable.Oracle.V × ℕ × ℕ) := #[]
namespace Bill
variable (X : Bill) (Ω Ω' : Hashes)
def base : Tabs Direct.F := fun i => (X.ys.find? fun y => y.id = i ∧ y.hashed).elim (X.θ i) (·.toGrid.table.under Ω)
def exact : Tabs Dya := reference X.all (up X.named (X.base Ω)) X.ys
def ref : Tabs Direct.F := fun i => if i ∈ ids (X.ys.filter (!·.hashed)) then tabsP (X.exact Ω) i else X.base Ω i
structure Ready : Prop where
  (plated : Plated X.first X.all X.ys) (cards : Model.card.size = cardCount)
  low : X.first ≤ X.lo ∧ (∀ y ∈ X.ys, y.id < X.lo) ∧ ∀ x ∈ X.all, ∀ i ∈ x.reads, i < X.lo
  named : ∀ a ∈ X.named, (a : Tensor.V).Good ∧ blind.V X.all 8 (a : Tensor.V).terms ∧ ¬a.kind matches .link ..
  (weights : ∀ w ∈ weightsOf X.named, w.1 ∈ X.weights ∧ w.1 < X.first) (whole : ∀ i ∈ X.integers, tabsP
      (up X.named X.θ) i = X.θ i)
  one : X.One → Limbed X.named X.θ ∧ Grids X.first X.all (up X.named X.θ)
/-- Θ from lo on. -/
def beside (Θ : Tabs Dya) : Tabs Dya := reference X.all (fun i => if i < X.lo then up X.named (X.base Ω) i else Θ i) X.ys
abbrev Staged := Dy.Staged X.first X.all X.ys X.weights X.integers
variable {X Ω Ω'} (R : X.Ready) {y : Ruled.V} {rooted loose : List ℕ} {x : Plan.V} {Θ : Tabs Dya}
include R
theorem Ready.off (le : X.first ≤ i) : ∀ w ∈ weightsOf X.named, w.1 ≠ i := fun w m => ((R.weights w m).2.trans_le le).ne
theorem Ready.base_low (h : i < X.first) : X.base Ω i = X.θ i := by
  rw [base, find?_eq_none.2 fun y m => by have := (R.plated.tables y m).2.1; simp; omega]; rfl
theorem Ready.ref_low (h : i < X.first) : X.ref Ω i = X.θ i := (if_neg fun m => by
  obtain ⟨y, u, rfl⟩ := mem_map.1 m; exact h.not_ge (R.plated.tables y (mem_of_mem_filter u)).2.1).trans (R.base_low h)
theorem Ready.base_at (m : y ∈ X.ys) (h : y.hashed) : X.base Ω y.id = y.toGrid.table.under Ω := by
  unfold base; cases e : X.ys.find? _; · simpa [h] using find?_eq_none.1 e y m
  rw [inj_on_of_nodup_map R.plated.nodup m (mem_of_find?_eq_some e) (of_decide_eq_true (find?_some e :)).1.symm]; rfl
theorem Ready.ref_at (m : y ∈ X.ys) (h : y.hashed) : X.ref Ω y.id = y.toGrid.table.under Ω := (if_neg fun u => by
  obtain ⟨z, u, e⟩ := mem_map.1 u; rw [mem_filter] at u
  simp [inj_on_of_nodup_map R.plated.nodup u.1 m e, h] at u).trans (R.base_at m h)
theorem Ready.refers (m : y ∈ X.ys) (card : y.toGrid.card = Model.card) : y.toGrid.table.Refers Ω (X.ref Ω) := by
  cases h : y.hashed; swap; · exact (if_pos h).mpr (R.ref_at m h)
  have e : X.ref Ω y.toGrid.table.id = _ := if_pos (mem_map_of_mem (mem_filter.2 ⟨m, by simp [h]⟩))
  simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, e, exact] using R.plated.refers (card ▸ R.cards) m h Ω
theorem Ready.up_ref : up X.named (X.ref Ω) = X.exact Ω := funext fun i => by
  by_cases m : i ∈ ids (X.ys.filter (!·.hashed)); swap; · exact (up_congr (if_neg m)).trans (R.plated.off m).symm
  refine (up_congr (if_pos m)).trans ?_
  obtain ⟨y, u, rfl⟩ := mem_map.1 m; rw [mem_filter] at u
  exact up_down (R.off (R.plated.tables y u.1).2.1) (R.plated.bits u.1 (by simpa using u.2))
theorem Ready.beside_eq : X.beside Ω Θ i = if i < X.lo then X.exact Ω i else Θ i := by
  split; · exact R.plated.below R.low.2.2 (fun _ k => if_pos k) i ‹_›
  exact (reference_off fun y m e => absurd (e ▸ R.low.2.1 y m) ‹_›).trans (if_neg ‹_›)
theorem Ready.grids (one : X.One) (e : ∀ i < X.first, Θ i = up X.named X.θ i) : Grids X.first X.all Θ :=
  fun θ t u => (R.one one).2 θ t fun i h => (u i h).trans (e i h)
variable (S : X.Staged rooted loose x)
include S
theorem Ready.here : ∀ i ∈ x.here X.weights, i < X.lo := by
  have k {l} (s : l ⊆ ids X.ys) : ∀ i ∈ l, i < X.lo := fun i m => let ⟨y, u, e⟩ := mem_map.1 (s m); e ▸ R.low.2.1 y u
  have sub {l} (s : l ⊆ X.ys) (p) : ids (l.filter p) ⊆ ids X.ys := map_subset _ (Subset.trans (filter_subset_self _) s)
  simp only [Plan.V.here, Plan.V.left, forall_mem_append]
  exact ⟨⟨k (sub S.closes _), k (sub S.closes _)⟩, ⟨fun i m => (S.low i m).trans_le R.low.1, k (Subset.trans S.stays (sub
      (Subset.refl _) _))⟩,
    k (Subset.trans S.free (sub (Subset.refl _) _))⟩
theorem Ready.hashed (m : i ∈ x.roots rooted) : ∃ y ∈ X.ys, y.hashed ∧ y.id = i := by
  obtain ⟨y, m, e⟩ := mem_map.1 ((mem_append.1 (S.roots.subset m)).elim (map_subset _ (filter_subset _ S.closes) ·) (S.stays ·))
  exact ⟨y, (mem_filter.1 m).1, (mem_filter.1 m).2, e⟩
theorem Ready.hard (m : i ∈ X.integers ++ x.roots rooted) : i ∈ x.here X.weights ∧ i ∉ x.prescribed := by
  have once := nodup_append.1 S.nodup
  have left (k : i ∈ x.left X.weights) : i ∈ x.here X.weights ∧ i ∉ x.prescribed := ⟨mem_append_right _ k, fun u => once.2.2 _
      (mem_append_right _ u) _ k rfl⟩
  obtain m | m := mem_append.1 m; · exact left (by simp [Plan.V.left, S.whole m])
  exact (mem_append.1 (S.roots.subset m)).elim (fun m => ⟨by simp [Plan.V.here, m], ((nodup_append.1 once.1).2.2 _ m _ · rfl)⟩)
    fun m => left (by simp [Plan.V.left, m])
omit R in
theorem Staged.old (m : i ∈ rooted ++ loose) : i ∈ x.hashed ++ x.prescribed ∨ i ∈ x.stays ++ x.loose := (mem_append.1 m).elim
  (fun m => (mem_append.1 (S.roots.subset (mem_append_right _ m))).imp (mem_append_left _) (mem_append_left _))
  fun m => (mem_append.1 (S.loose m)).imp (mem_append_right _) (mem_append_right _)
/-- What a stage reads is fixed by the roots so far. -/
theorem Ready.fixed (e : ∀ y ∈ X.ys, y.id ∈ x.roots rooted → Ω'.bits (Table.asHashed.V y.toGrid.table) = Ω.bits
    (Table.asHashed.V y.toGrid.table)) :
    ∀ i ∈ x.here X.weights, X.ref Ω' i = X.ref Ω i := fun i m => by
  have b i (m : i ∈ X.weights ++ x.roots rooted) : X.base Ω' i = X.base Ω i := (mem_append.1 m).elim
    (fun m => by rw [R.base_low (S.low i m), R.base_low (S.low i m)]) fun m => by
      obtain ⟨y, u, h, rfl⟩ := R.hashed S m; rw [R.base_at u h, R.base_at u h, under_congr (e y u m)]
  unfold ref; split
  · funext l; rw [tabsP, exact, R.plated.fixed S (fun i m => up_congr (b i m)) i m]; rfl
  refine b i ?_
  have := @S.roots.mem_iff _ i; have := @S.free i; have := @map_subset _ _ _ _ (·.id) (filter_subset (!·.hashed) S.closes) i
  simp only [Plan.V.here, Plan.V.left, Plan.V.prescribed, ids, mem_append] at *; tauto
/-- Constraints over the prime read tables and integers as they are. -/
theorem Ready.down (m : i ∈ X.integers ++ x.roots rooted) : tabsP (X.exact Ω) i = X.ref Ω i := by
  rw [← R.up_ref]
  obtain m | m := mem_append.1 m
  · have e := R.ref_low (Ω := Ω) (S.low i (S.whole m)); rw [e, ← R.whole i m]; unfold tabsP; rw [up_congr e]
  · obtain ⟨y, u, h, rfl⟩ := R.hashed S m
    exact down_up (R.off (R.plated.tables y u).2.1) fun l => R.ref_at u h ▸ under_bit ..
/-- **A stage's tables are like the references.** -/
theorem Ready.sound (one : X.One) (e : ∀ i < X.lo, i ∉ x.prescribed → θ i = X.ref Ω i) (met : x.Met (up X.named θ) false) :
    Akin X.all (up X.named θ) (X.beside Ω (up X.named θ)) ∧ x.Met (X.exact Ω) false := by
  have t : Tame fun i => if i < X.lo then up X.named (X.base Ω) i else up X.named θ i := fun i l h =>
      by dsimp only; split <;> exact tame_up _ _ h
  refine (R.plated.sound S (R.grids one fun i h => (if_pos (h.trans_le R.low.1)).trans (up_congr (R.base_low h))) t tame_up
      (fun i n => ?_) met).imp_right
    (R.plated.met S t.reference (Tame.reference tame_up) fun i m => R.beside_eq.trans (if_pos (R.here S i m)))
  refine Eq.trans ?_ R.beside_eq.symm; split; swap; · rfl
  rw [← R.up_ref]; exact up_congr (e i ‹_› n)
end Bill
end Readable.Direct.Dy
