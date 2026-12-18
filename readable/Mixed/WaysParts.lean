-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on stored sums, with their weights in two parts. -/
import Mixed.Twins.Ways
import Mixed.WaysMath
import Modular.DescentAlike
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace Readable.Direct.Mod
open List TermOf Ways Menu.Hybrid Mixed
variable [Setting] {θ : Tabs F} {a : Tensor.V} {A these : Axes} {t x : TermV} {l l' : List TermV} {η : Place} {f : Place → F}
theorem Has.whole (h : Has a θ f) (n : A.Nodup) (e : ∀ v, v ∈ a.axes ↔ v ∈ A) :
    (∀ t ∈ whole.V a, t.Good) ∧ owed θ (whole.V a) = sumOn A f 0 := by
  have k := h.summed h.1.axes.1 h.1.axes.2.1
  have : (Tensor.summed.V a a.axes).axes = [] := eq_nil_iff_forall_not_mem.2 fun v m => ((mem_summed h.1.axes.2.1).1 m).elim absurd
  refine ⟨k.1.terms, ?_⟩
  rw [← sumOn_same h.1.axes.1 n e, ← k.2 0 .zero, Tensor.V.val, this]; rfl
theorem off_val (d : ∀ v ∈ a.axes, v ∉ A) : Off A (a.val θ) := fun _ _ e => val_congr fun v m => e v (d v m)
def piece (A : Axes) (x : TermV) : Tensor.V := ⟨A.filter (· ∈ vars.V x), [times.V ⟨1, []⟩ x (A.zip A) (unused.V ⟨1, []⟩)]⟩
theorem good_piece (h : x.Good) (p : Proper A) : (piece A x).Good ∧ (∀ θ η, (piece A x).val θ η = x.val θ A η) ∧
    ∃ t, (piece A x).terms = [t] ∧ t.coef = x.coef ∧ ∀ θ, t.val θ A = x.val θ A := by
  let σ (v : Axis) : Axis := if v ∈ A then v else { v with copy := v.copy + 1 }
  have e : times.V ⟨1, []⟩ x (A.zip A) (unused.V ⟨1, []⟩) = renamed.V x σ := by
    simp only [times.V, lookup_diagonal, one_mul, nil_append]; rfl
  have out v (m : v ∉ A) : σ v ∉ A := fun k => by simpa [σ, m] using (p.2.1 _ k).1
  obtain ⟨G, same⟩ := forall_and.1 fun θ => renamed_val (θ := θ) (free := A) (σ := σ) h
    (fun v m => by have := (h.pos v m).2; simp only [σ]; split <;> simp [this]) (fun v _ w _ u => by
      by_cases c : v ∈ A <;> by_cases d : w ∈ A
      · simpa [σ, c, d] using u
      · exact absurd (u ▸ by simp [σ, c]) (out w d)
      · exact absurd (u ▸ by simp [σ, d]) (out v c)
      · cases v; cases w; simpa [σ, c, d] using u) fun v _ => ⟨fun c => if_pos c, fun c => not_not.1 fun d => out v d c⟩
  have free v (m : v ∈ vars.V (renamed.V x σ)) (z : v.copy = 0) : v ∈ A.filter (· ∈ vars.V x) := by
    obtain ⟨w, k, rfl⟩ := mem_vars_renamed.1 m
    by_cases c : w ∈ A <;> simp_all [σ]
  have q : Proper (A.filter (· ∈ vars.V x)) := p.of_sub (p.1.filter _) filter_sublist.subset
  rw [piece, e]
  refine ⟨⟨q, by simpa using G 0, by simpa using fun a b m v k => free v (mem_vars.2 ⟨_, m, k⟩)⟩, fun θ η => ?_, _, rfl, rfl, same⟩
  rw [Tensor.V.val, sumVal_eq, map_singleton, sum_singleton, val_closed q.2.1 free, ← same,
    val_closed p.2.1 fun v m z => mem_of_mem_filter (free v m z)]
theorem alike_sum (h : ∀ t ∈ l, t.Good) (g : ∀ t ∈ l', t.Good) (e : l == l') : sumVal θ A l η = sumVal θ A l' η := by
  induction l generalizing l' with
  | nil => cases l'; exacts [rfl, nomatch e]
  | cons s l ih =>
    obtain _ | ⟨u, l'⟩ := l'; · cases e
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 e; rw [forall_mem_cons] at h g
    rw [sumVal, sumVal, alike_val h.1 g.1 x, ih h.2 g.2 y]
theorem opened_sum (h : ∀ t ∈ l, t.Good) : let o := (l.filter (·.coef ≠ 0)).flatMap (expanded.V · A)
    (∀ t ∈ o, t.Good) ∧ (InRange η → sumVal θ A o η = sumVal θ A l η) := by
  refine ⟨forall_mem_flatMap.2 fun t m => (expanded_parts (h t (mem_of_mem_filter m))).1, fun r => ?_⟩
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [forall_mem_cons] at h; rw [sumVal, ← ih h.2, filter_cons]; split <;> rename_i c
    · rw [flatMap_cons, sumVal_append, (expanded_parts h.1).2 θ η r]
    · obtain ⟨_, fs⟩ := s; obtain rfl : _ = (0 : ℚ) := by simpa using c
      rw [val_coef]; simp
/-- The weights y of a claim on a. -/
structure Weights (claim : TermV) (a : Tensor.V) (A these : Axes) (y : Tensor.V × Tensor.V) : Prop where
  (good : y.1.Good ∧ y.2.Good) (within : ∀ v ∈ y.1.axes ++ y.2.axes, v ∈ A ∧ v ∈ variablesOf.V claim.factors.tail)
  (second : ∀ v ∈ y.2.axes, v ∉ these) (head : claim.factors.head! ∈ claim.factors)
  worth : ∀ θ, claim.val θ [] 0 = sumOn A (y.1.val θ * y.2.val θ * a.val θ) 0
  both : ∀ θ η, InRange η → y.1.val θ η * y.2.val θ η = val θ A ⟨claim.coef, claim.factors.tail⟩ η
  rest : ∃ t, y.2.terms = [t] ∧ ∀ θ η, InRange η → y.2.val θ η = val θ A ⟨claim.coef, t.factors⟩ η
variable [M : Readable.Mixed]
theorem makes_weights (h : t.Good) (G : a.Good) (p : Proper A) (sub : a.axes ⊆ A) (b : Bare these) :
    Makes (Scan.weights.V t a A these) fun y => Weights t a A these y ∧ (these = Model.position ∨ ∀ v ∈ y.1.axes, v ∉ Model.position) := by
  refine .bind .require fun _ k => .bind .require fun _ k' => .pure ?_
  obtain ⟨ne, e, perm, same⟩ := of_decide_eq_true k; obtain ⟨split, free⟩ := of_decide_eq_true k'; clear k k'
  obtain ⟨c, _ | ⟨⟨z, vs⟩, fs⟩⟩ := t; · exact absurd rfl ne
  simp only [head!_cons, tail_cons] at *; subst e; replace perm := isPerm_iff.1 perm
  have q : Proper z.axes := p.of_sub (perm.nodup_iff.2 p.1) perm.subset
  have Z := h.atoms _ (.head _); have tail : Goods fs := h.sub (by simp) (subset_cons_self ..)
  rw [show parted.V _ these = (piece _ _, piece _ _) from rfl, b.unmasked.bare]
  simp only [head!_cons, tail_cons, partition_eq_filter_filter] at *
  generalize e₁ : flatten (filter (fun x => meets these _) _) = u at *; generalize e₂ : flatten (filter (not ∘ _) _) = w at *
  have sub' {p} : ((grouped.V fs z.axes).filter p).flatten ⊆ fs := fun _ m => let ⟨_, a, b⟩ := mem_flatten.1 m; mem_grouped (mem_of_mem_filter a) b
  have U := tail.sub (c := 1) (by simp) (e₁ ▸ sub'); have W := tail.sub h.coef (e₂ ▸ sub')
  obtain ⟨g₁, v₁, -⟩ := good_piece U q; obtain ⟨g₂, v₂, y, one, coef, v₃⟩ := good_piece W q
  have move {x : TermV} θ η (r : InRange η) : x.val θ z.axes η = x.val θ A η := val_free r fun _ _ _ => perm.mem_iff
  have both θ η (r : InRange η) : (piece z.axes ⟨1, u⟩).val θ η * (piece z.axes ⟨c, w⟩).val θ η = val θ z.axes ⟨c, fs⟩ η := by
    rw [v₁, v₂, val_coef (fs := fs), val_coef (fs := w), splits_val tail (by simpa using ⟨U, W.goods⟩) split (Subset.refl _) r]; simp; ring
  have var {v x c} (s : x ⊆ fs) (m : v ∈ (piece z.axes ⟨c, x⟩).axes) : v ∈ A ∧ v ∈ variablesOf.V fs ∧ v ∈ variablesOf.V x :=
    have m := mem_filter.1 m; let ⟨f, i, j⟩ := mem_variablesOf.1 (of_decide_eq_true m.2)
    ⟨perm.subset m.1, mem_variablesOf.2 ⟨f, s i, j⟩, of_decide_eq_true m.2⟩
  refine ⟨⟨⟨g₁, g₂⟩, forall_mem_append.2 ⟨fun v m => (var (e₁ ▸ sub') m).imp_right And.left, fun v m => (var (e₂ ▸ sub') m).imp_right And.left⟩,
    fun v m n => ?_, .head _, fun θ => ?_, fun θ η r => (both θ η r).trans (move θ η r), y, one, fun θ η r => ?_⟩,
    free.imp_right fun k v m n => ?_⟩
  · obtain ⟨f, i, j⟩ := mem_variablesOf.1 (var (e₂ ▸ sub') m).2.2; obtain ⟨g, i, k⟩ := mem_flatten.1 (e₂ ▸ i)
    exact (by simpa [meets] using (mem_filter.1 i).2 : ∀ x ∈ these, x ∉ variablesOf.V g) v n (mem_variablesOf.2 ⟨f, k, j⟩)
  · rw [val_open q.1 (fun v m => mem_vars.2 ⟨_, .head _, m⟩) .zero, sumOn_perm perm]
    refine sumOn_congr .zero fun η r _ => ?_
    have parts := (Atom.V.good_iff.1 Z).2
    rw [Pi.mul_apply, Pi.mul_apply, both θ η r, val_coef, val_coef (fs := fs), ← singleton_append, val_append r fun v _ m _ => by simpa [mem_variablesOf] using m,
      val_within (by simp [vars.V, subset_def, mem_variablesOf]), ← (Has.self G).sumVal q.2.1 (fun v m _ => perm.symm.subset (sub m)) r,
      ← (opened_sum G.terms).2 r, ← alike_sum (opened_sum (θ := θ) (η := η) parts).1 (opened_sum (θ := θ) (η := η) G.terms).1 same, (opened_sum parts).2 r,
      ← named_val Z (.inr (.inr ne)) r]
    simp [prodVal_eq]; ring
  · rw [v₂, ← v₃, ← move θ η r, ← coef]
  · simpa [meets] using (by simpa [meets] using k : ∀ x ∈ Model.position, x ∉ variablesOf.V u) v n (var (e₁ ▸ sub') m).2.2
omit M in
theorem makes_stored {name} (b : Bare A) : Makes (stored.V name a A) fun x => x.axes = A ∧ ∀ θ f, Has a θ f → Has x θ f :=
  fun _ => (gives_stored b).mono fun _ _ _ h => ⟨h.1.1, h.2.2⟩
omit M in
theorem makes_store {s : Scan.V} {name} (G : ∀ x ∈ Scan.all.V s, x.Good) (b : Bare A) :
    Makes (Scan.store.V s name a A) fun y => y.axes = A ∧ ∀ θ f, Has a θ f → Has y θ f := by
  refine .bind (makes_stored b) fun y h => .pure ⟨h.1, fun θ f k => h.2 θ f ?_⟩
  refine Has.intro k.1.axes (forall_mem_append.2 ⟨k.1.within, forall_mem_singleton.2 ⟨⟨⟨by simp, forall_mem_map.2 fun x m => ?_⟩,
    forall_mem_map.2 fun x m => ?_⟩, fun v m z => ?_⟩⟩) (Subset.refl _) fun η r => ?_
  · rw [(G x m).sized, axes_named (G x m).axes.2.1]
    exact ⟨by simp [sizes, Function.comp_def], forall_mem_map.2 fun v i => ((G x m).axes.2.1 v i).2⟩
  · rw [(G x m).sized]; exact (good_atom.1 ((Has.self (θ := θ) (G x m)).named (G x m).axes fun _ i _ => i).1).1
  · obtain ⟨_, i, j⟩ := mem_vars.1 m; obtain ⟨x, -, rfl⟩ := mem_map.1 i; obtain ⟨w, -, rfl⟩ := mem_map.1 j; cases z
  · rw [map_append, sum_append, k.sum r, map_singleton, sum_singleton, closed_coef (x := 0) (t := ⟨0, _⟩) (by simp), zero_mul, add_zero]
end Readable.Direct.Mod
