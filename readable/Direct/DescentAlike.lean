-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms on the same secrets become one. -/
import Direct.DescentTerms
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List TermOf
variable [Setting] {t : TermV} {θ : Tabs F} {A B : Axes} {η : Axis → ℕ}
theorem val_open (n : A.Nodup) (h : A ⊆ vars.V t) (r : InRange η) : t.val θ [] η = sumOn A (t.val θ A) η := by
  rw [val_eq (free := A), ← sumOn_append]
  refine val_eq_sumOn r (.filter _ (nodup_append.2 ⟨n, nodup_others, fun v k _ c e => (mem_remove.1 c).2 (e ▸ k)⟩)) fun v _ => ?_
  have := @h v; simp only [mem_append, mem_remove, not_mem_nil]; tauto
theorem val_free (r : InRange η) (h : ∀ v ∈ vars.V t, v.size ≠ 1 → (v ∈ A ↔ v ∈ B)) : t.val θ A η = t.val θ B η := by
  rw [val_eq (free := B)]
  exact val_eq_sumOn r (nodup_others.filter _) fun v k => mem_remove.trans (and_congr_right fun m => (h v m k).not.symm)
theorem val_closed (h : vars.V t ⊆ A) : t.val θ A η = t.coef * prodVal θ t.factors η := by
  rw [val_eq, eq_nil_iff_forall_not_mem.2 fun v m => (mem_remove.1 m).2 (h (mem_remove.1 m).1)]; rfl
theorem val_dead {v m} (h : t.Good) (k : Readable.Marks t.factors v m) (l : 1 < v.size) (free : v ∈ A) (off : ¬m.On (η v)) : t.val θ A η = 0 :=
  val_eq ▸ (sumOn_congr' fun ξ _ e => mul_eq_zero_of_right _ (k.dead h.goods l (e v (fun c => (mem_remove.1 c).2 free) ▸ off))).trans sumOn_zero
theorem weights_sub {g} (h : g ∈ weights.V t) : g ⊆ t.factors.filter (!Atom.secret.V ·.1) := mem_grouped h
theorem adds_addAlike [Walk] {I lucky ts} (Φ : Floor I lucky) (h : ∀ t ∈ ts, t.Good) {more} : Adds I (addAlike.V ts more) (owed · ts) := fun d w r s => by
  unfold addAlike.V; extract_lets first all common
  have g : first.Good := by cases ts; exacts [⟨⟨(by simp : (((1 : ℚ).den : ℕ) : F) ≠ 0), nofun⟩, nofun⟩, h _ (by simp [first])]
  obtain ⟨P, hP⟩ : ∃ P, secrets.V first ++ common.flatten = P := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, variablesOf.V (secrets.V first) = S := ⟨_, rfl⟩
  have gP : Goods P := g.sub (by simp) (hP ▸ append_subset.2 ⟨filter_subset_self _, fun f m => by
    obtain ⟨x, a, b⟩ := mem_flatten.1 m; obtain ⟨y, c, rfl⟩ := mem_map.1 a
    exact (mem_filter.1 (weights_sub (mem_filter.1 (fst_mem_of_mem_zipIdx (mem_filter.1 c).1)).1 b)).1⟩)
  have nS : S.Nodup := hS ▸ nodup_variablesOf
  have sS {v} (m : v ∈ S) : v ∈ variablesOf.V P := let ⟨f, a, b⟩ := mem_variablesOf.1 (hS ▸ m); mem_variablesOf.2 ⟨f, hP ▸ mem_append_left _ a, b⟩
  rw [hP, hS]
  refine (Goes.mapM_each (fun d' w' => d' = d ∧ StandsOn I d w' _) (fun t p => (p.Good ∧ isPublic.V p) ∧
    ∀ θ, t.val θ [] 0 = sumOn S (fun η => val θ S ⟨1, P⟩ η * p.val θ S η) 0) ⟨rfl, s⟩ ?_).then ?_
  · rintro t m _ _ ⟨rfl, s⟩; extract_lets own
    have sub : own ⊆ t.factors.filter (!Atom.secret.V ·.1) := fun f k => let ⟨x, a, b⟩ := mem_flatten.1 k; weights_sub (mem_filter.1 a).1 b
    have p := (h t m).sub (h t m).coef fun f k => (mem_filter.1 (sub k)).1
    refine .bind (.require fun e => Φ.make (makes_again p) s fun u _ a s => ⟨⟨⟨a.good p, isEmpty_iff.2 (a.secrets.trans
      (filter_eq_nil_iff.2 fun f k => by simpa using (mem_filter.1 (sub k)).2))⟩, fun θ => ?_⟩, rfl, s⟩)
    have both : Goods (P ++ (own ++ [])) := by simpa using goods_append.2 ⟨gP, p.goods⟩
    rw [val_open nS (fun v k => ((isPerm_val (θ := θ) (h t m).goods both (Bool.and_eq_true_iff.1 e).1).2 v).2
      (let ⟨f, a, b⟩ := mem_variablesOf.1 (sS k); mem_variablesOf.2 ⟨f, mem_append_left _ a, b⟩)) .zero]
    refine sumOn_congr .zero fun η i _ => (val_coef (c := t.coef) (fs := t.factors)).trans ?_
    rw [splits_val (h t m).goods (by simpa using ⟨gP, p.goods⟩) e (fun _ => id) i, a.val i, val_coef (c := t.coef)]; simp; ring
  rintro parts _ _ ⟨each, rfl, s⟩
  have gp p (m : p ∈ parts) := let ⟨_, _, q⟩ := forall₂_right_mem each m; q.1
  obtain ⟨A, hA⟩ : ∃ A, filter (· ∈ variablesOf.V (parts.flatMap (·.factors))) (live S) = A := ⟨_, rfl⟩
  have sA {v} (m : v ∈ A) : v ∈ S := (mem_filter.1 (mem_filter.1 (hA ▸ m)).1).1
  have uA : Unmasked A := fun v m => (Good.pos gP v (sS (sA m))).2
  have head : Goods parts.head!.factors := by cases parts; exacts [⟨⟨by simp, nofun⟩, nofun⟩, (gp _ (by simp)).1.goods]
  rw [hA]; unfold summedUp.V; goes
  refine Φ.make (makes_publicSum gp (by exact forall_mem_map.2 fun v _ m k => Marks.fits (v := v) (mem_filter.1 k).1 head)) s
    fun y w ⟨gy, ax, all, _, _, _, big⟩ s => ?_
  rw [← ax] at all; replace ax : y.axes = A := ax.trans (map_map.trans uA.bare); rw [ax] at all
  replace all θ η i := (all θ η i).trans (ind_mul fun dead => sumVal_eq.trans (sum_eq_zero (forall_mem_map.2 fun p m => by_contra fun z =>
    dead (forall_mem_map.2 fun v c x k => by_contra fun off => z (val_dead (gp p m).1 (of_decide_eq_true (all_eq_true.1 (mem_filter.1 k).2 p m) :)
      ((big _ (mem_map_of_mem c)).resolve_right (ne_nil_of_mem k)) c (unmask (uA v c) ▸ off))))))
  have last := canonical_parts (goods_append.2 ⟨gP, goods_iff.2 (forall_mem_singleton.2 ⟨gy, rfl, ax ▸ uA⟩ : ∀ f ∈ [(y, y.axes)], _)⟩)
  goes; refine ⟨⟨_, _, _, _, rfl⟩, (s.congr fun θ => congrArg _ ?_).wait (last.1 _ (by simp))⟩
  have vy v : v ∈ variablesOf.V [(y, y.axes)] → v ∈ S := by simpa [mem_variablesOf, ax] using sA
  refine .trans ?_ ((last.owed (θ := θ)).symm.trans (by simp))
  rw [val_open nS (fun v k => let ⟨f, a, b⟩ := mem_variablesOf.1 (sS k); mem_variablesOf.2 ⟨f, mem_append_left _ a, b⟩) .zero,
    sumOn_congr (g := fun η => (parts.map fun p => val θ S ⟨1, P⟩ η * p.val θ S η).sum) .zero fun η i _ => ?_, sumOn_listSum]
  · beta_reduce; rw [owed_eq]; congr 1
    rw [← forall₂_eq_eq_eq, forall₂_map_left_iff, forall₂_map_right_iff]; exact each.imp fun _ _ q => q.2 θ
  rw [val_append i fun v _ _ => vy v, val_closed (t := ⟨1, [_]⟩) vy, sum_map_mul_left]
  simp only [prodVal_eq, map_cons, map_nil, prod_cons, prod_nil, ax, all θ η i, sumVal_eq, Rat.cast_one, one_mul, mul_one]
  refine congrArg _ (congrArg _ (map_congr_left fun p m => val_free i fun v k ne => ⟨sA, fun c => hA ▸ mem_filter.2 ⟨mem_filter.2 ⟨c, ?_⟩, ?_⟩⟩))
  · have := ((gp p m).1.pos v k).1; simp; omega
  · obtain ⟨f, a, b⟩ := mem_varsV.1 k; exact decide_eq_true (mem_variablesOf.2 ⟨f, mem_flatMap.2 ⟨p, m, a⟩, b⟩)
end Readable.Direct
