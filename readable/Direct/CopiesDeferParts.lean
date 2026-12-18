-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The parts of a deferred term. -/
import Direct.Twins.Defer
import Direct.Again
import Direct.CopiesDeferSum
noncomputable section
namespace Readable.Direct.Defer
open List TermOf
variable [Setting] {A B kept : Axes} {ξ : Place} {fs : List FactorV} {θ : Tabs F}
theorem value_graph {c : ℚ} (h : Goods fs) (d : (c.den : F) ≠ 0) (k : AllShown fs) (r : InRange ξ) (le : A ⊆ kept)
    (ties : readBy.V (kept.removeAll A) fs = false) : value.V ⟨c, fs⟩ (graph A ξ) false = c * val θ kept ⟨1, fs⟩ ξ := by
  rw [value_eq (θ := θ) (η := ξ) (TermOf.Good.sub h d (Subset.refl _)) k (graph A ξ) _ (forall_mem_map.2 fun v _ m => r v (TermOf.Good.pos h v m).1),
    show assign ξ (graph A ξ) = ξ from funext fun v => by
    rw [assign, lookup_graph]; split <;> rfl, val_eq (free := kept), ← sumOn_smul,
    val_eq_sumOn r ((nodup_variablesOf.filter _).filter _) (A := (variablesOf.V fs).removeAll kept) fun v n => ?_]
  · simp [vars.V]
  simp only [readBy.V, meets, live, any_eq_false, mem_filter, removeAll] at ties
  have := (TermOf.Good.pos h v · |>.1)
  simp only [vars.V, graph, removeAll, mem_filter, map_map, Function.comp_def, map_id', elem_eq_mem] at this ⊢
  refine and_congr_right fun m => ⟨fun x y => by simp [le y] at x, fun x => ?_⟩
  have := this m; simpa [x, m, show 1 < v.size by omega] using ties v
theorem makes_productOn (h : Goods fs) (k : AllShown fs) (u : Unmasked kept) (le : A ⊆ kept) : Makes (productOn.V kept A fs) fun y => y.coef = 1 ∧
    ∀ c : ℚ, (c.den : F) ≠ 0 → ∀ θ ξ, InRange ξ → value.V ⟨c, y.factors⟩ (graph A ξ) false = c * val θ kept ⟨1, fs⟩ ξ := .bind .require fun _ e => by
  generalize hC : kept.filter _ = C
  have big v (m : v ∈ C) : 1 < v.size ∧ ({ sizedBy.V fs v with masks := [] } : Axis) = v :=
    have := mem_filter.1 (hC ▸ m); ⟨by simpa using this.2, unmask (u v this.1)⟩
  have g := goods_append.2 ⟨(under_good (t := ⟨1, []⟩) (goods_iff.2 nofun) (fitted_sizedBy (A := C) h)
    (forall_mem_map.2 fun v m => Nat.zero_lt_of_lt (big v m).1)).goods, h⟩
  have vars v : v ∈ variablesOf.V ((under.V ⟨1, []⟩ (C.map (sizedBy.V fs))).factors ++ fs) ↔ v ∈ variablesOf.V fs := by
    simp only [mem_variablesOf, mem_append, or_and_right, exists_or]; refine or_iff_right_of_imp fun m => ?_
    obtain ⟨_, a, rfl⟩ := mem_map.1 ((under_vars.1 (mem_variablesOf.2 m)).resolve_left nofun)
    obtain ⟨a, b⟩ := mem_filter.1 a; obtain ⟨w, i, rfl⟩ := mem_map.1 a; obtain ⟨_, b⟩ := exists_mem_of_ne_nil _ (of_decide_eq_true b)
    rw [(big w i).2]; exact mem_variablesOf.1 (Marks.mem b)
  refine (makes_again g).mono fun y a => ⟨a.coef, fun c d θ ξ r => ?_⟩
  rw [value_graph (θ := θ) (a.good g).goods d (a.shown (forall_mem_append.2 ⟨under_shown nofun, k⟩)) r le (by
    simpa only [readBy.V, meets, show ∀ v, v ∈ variablesOf.V y.factors ↔ _ from fun v => a.vars.trans (vars v), Bool.not_eq_true'] using e),
    show (⟨1, y.factors⟩ : TermV) = y from congrArg (TermOf.mk · _) a.coef.symm, a.val r, val_same vars (funext fun η => ?_)]
  rw [prodVal_append, under_prod, prodVal, mul_one]
  refine ind_mul fun dead => by_contra fun z => dead (forall_mem_map.2 fun v m _ b => ?_)
  rw [(big v m).2]; exact by_contra fun off => z (Marks.dead b h (big v m).1 off)
theorem makes_joined (h : Goods fs) (k : AllShown fs) (u : Unmasked kept) (p : ∀ v ∈ kept, 0 < v.size) (n : A.Nodup) (le : B ++ A ⊆ kept) :
    Makes (joined.V kept A B fs) fun y => y.2 = B.filter (readBy.V [·] fs) ∧ ∀ θ ξ, InRange ξ → y.1 (y.2.map ξ ++ [index A ξ]) = val θ kept ⟨1, fs⟩ ξ :=
  have sub := Subset.trans ((filter_sublist (p := (readBy.V [·] fs)) (l := B)).append_right A).subset le
  (makes_productOn h k u sub).bind fun ⟨_, _⟩ ⟨e, v⟩ => .pure ⟨rfl, fun θ ξ r => by
    have pA v (m : v ∈ A) := p v (sub (mem_append_right _ m))
    refine (clip_inside (rel_append (below r fun v m => p v (sub (mem_append_left _ m))) (.cons (index_lt r (volume_pos pA)) .nil))).trans ?_
    cases e
    simp only [overAll_on n _ ξ, flat_map', getLast!_eq_getLast?_getD, getLast?_append, getLast?_singleton, zip_map_append]
    refine (sumOn_pick n r pA fun i => value.V _ (_ ++ A.zip i) false).trans ?_
    simpa [← zip_map_append [], zip_append] using v 1 (by simp) θ ξ r⟩
theorem makes_further {n} {gs : List (List FactorV)} (h : ∀ g ∈ gs, g ⊆ fs) : Makes (further.V n gs) fun y => y.1 ⊆ fs ∧ ∀ g ∈ y.2, g ⊆ fs :=
  makes_choicesOf.bind fun _ _ => .pure (by
    have {p le} : ∀ x ∈ (gs.sortBy le).zipIdx.filter p, x.1 ⊆ fs := fun x m =>
      h _ (mem_sortBy.1 (mem_of_getElem? (mem_zipIdx_iff_getElem?.1 (mem_filter.1 m).1)))
    simp only [partition_eq_filter_filter]
    exact ⟨fun f m => let ⟨x, a, b⟩ := mem_flatMap.1 m; this x a b, forall_mem_map.2 this⟩)
end Readable.Direct.Defer
