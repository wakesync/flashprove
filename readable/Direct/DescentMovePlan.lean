-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A term as a summand. -/
import Direct.DescentTerms
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List TermOf
variable [Setting] {t : TermV} {θ : Tabs F} {A B : Axes} {fs : List FactorV} {ξ : Axis → ℕ}
structure _root_.Readable.Move.V.Good (m : Move.V) : Prop where
  (nodup : m.cut.Nodup) (bare : Unmasked m.cut) (dims : m.summand.dims.map (·.size) = sizes m.cut) (veils : m.summand.veilsAll = false)
  unknown : m.summand.unknown.map (·.1) = m.masked.map (·.2.map m.cut.idxOf)
  masked : ∀ x ∈ m.masked, x.1.Good ∧ x.2 <+ m.cut
theorem val_weighed (n : A.Nodup) (sub : ∀ v ∈ variablesOf.V fs, v ∈ A) (on : ∀ v ∈ A, v ∈ vars.V t ∨ v ∈ variablesOf.V fs) :
    val θ [] ⟨t.coef, t.factors ++ fs⟩ 0 = sumOn A (fun ξ => prodVal θ fs ξ * t.val θ A ξ) 0 := by
  rw [val_eq_sumOn (A := A ++ (vars.V t).removeAll A) .zero
    (.filter _ (nodup_append.2 ⟨n, nodup_others, fun v k _ c e => (mem_remove.1 c).2 (e ▸ k)⟩)) fun v _ => ?_, sumOn_append]
  · congr; funext ξ; rw [val_eq, ← sumOn_mul (reads_prodVal.mono fun v k c => (mem_remove.1 c).2 (sub v k))]
    congr; funext ζ; rw [prodVal_append]; ring
  · have : v ∈ vars.V (⟨t.coef, t.factors ++ fs⟩ : TermV) ↔ v ∈ vars.V t ∨ v ∈ variablesOf.V fs := by
      simp only [mem_varsV, mem_variablesOf, mem_append, or_and_right, exists_or]
    have := sub v; have := on v; simp only [*, mem_append, mem_remove, not_mem_nil]; tauto
theorem val_freed (h : ∀ v ∈ vars.V t, v ∈ A ↔ v ∈ B) : t.val θ A = t.val θ B := by
  rw [val_eq, val_eq, removeAll, removeAll, filter_congr fun v m => by simp only [elem_eq_mem, h v m]; rfl]; simp
theorem val_at : t.val θ A (assign 0 (A.zip (A.map ξ))) = t.val θ A ξ := reads_val _ _ fun _ m => assign_zip_map m.2
theorem val_none (r : InRange ξ) (h : ∀ ζ, InRange ζ → (∀ v ∈ A, ζ v = ξ v) → prodVal θ t.factors ζ = 0) : t.val θ A ξ = 0 := by
  rw [val_eq]; exact (sumOn_congr r fun ζ i e => by rw [h ζ i fun v m => e v fun c => (mem_remove.1 c).2 m, mul_zero]).trans sumOn_zero
theorem val_flatMap {α} {l : List α} {f : α → List FactorV} (r : InRange ξ)
    (h : l.Pairwise fun x y => ∀ v, v.size ≠ 1 → v ∈ variablesOf.V (f x) → v ∈ variablesOf.V (f y) → v ∈ A) :
    val θ A ⟨1, l.flatMap f⟩ ξ = (l.map fun x => val θ A ⟨1, f x⟩ ξ).prod := by
  induction h with
  | nil => simp [val_eq, vars.V, variablesOf.V, removeAll, sumOn, prodVal_eq]
  | cons p _ ih =>
    rw [flatMap_cons, val_append r fun v s a b => ?_, ih]; · rfl
    obtain ⟨g, m, k⟩ := mem_variablesOf.1 b; obtain ⟨y, c, m⟩ := mem_flatMap.1 m; exact p y c v s a (mem_variablesOf.2 ⟨g, m, k⟩)
omit [Setting] in
theorem perm_labels {α} (l : List (α × ℕ)) (n) : (range n).flatMap (fun k => l.filter (·.2 = k)) ~ l.filter (·.2 < n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, flatMap_append, flatMap_singleton]
    refine (ih.append_right _).trans (.trans (.of_eq ?_) (filter_append_perm (·.2 < n) _))
    simp only [filter_filter]; congr 2 <;> funext p <;> by_cases e : p.2 < n <;> simp [e] <;> omega
omit [Setting] in
theorem le_most {l : List ℕ} {x} (m : x ∈ l) : x ≤ largest l := by
  have : ∀ (l : List ℕ) n, n ≤ l.foldl max n ∧ ∀ x ∈ l, x ≤ l.foldl max n := fun l => by
    induction l with
    | nil => simp
    | cons y l ih => exact fun n => ⟨le_of_max_le_left (ih _).1, forall_mem_cons.2 ⟨le_of_max_le_right (ih _).1, (ih _).2⟩⟩
  exact (this l 0).2 x m
omit [Setting] in
theorem at_index {β} [Inhabited β] (h : B ⊆ A) (f : Axis → β) : (B.map A.idxOf).map ((A.map f)[·]!) = B.map f := by
  rw [map_map]; exact map_congr_left fun v m => by simp [idxOf_lt_length_of_mem (h m)]
theorem mem_of_dedup {α} [BEq α] {x : α} : ∀ {l : List α}, x ∈ l.eraseDups → x ∈ l
  | [], h => h
  | y :: l, h => by
    rw [eraseDups_cons] at h
    exact (mem_cons.1 h).elim (· ▸ mem_cons_self) fun m => mem_cons_of_mem _ (mem_filter.1 (mem_of_dedup m)).1
termination_by l => l.length
decreasing_by simpa using Nat.lt_succ_of_le (length_filter_le ..)
variable [Walk] {I : Order} {lucky : Prop} {d : Descent.V} {w : W} {r : Rider}
theorem goes_planMove (Φ : Floor I lucky) (h : t.Good) {plan K} (s : I K w r) : Goes (planMove.V t plan) d w fun m d' w' =>
    d' = d ∧ I K w' r ∧ m.Good ∧ ∀ θ, m.summand.total m.operands θ = t.val θ [] 0 := by
  unfold planMove.V
  rcases plan with _ | ⟨lanes, _ | ⟨n, plan⟩⟩; iterate 2 exact .fail
  dsimp -zeta only; generalize plan.splitAt (3 * n) = q; obtain ⟨rest, _ | ⟨number, labels⟩⟩ := q; · exact .fail
  dsimp -zeta only; extract_lets rounds cut dims byCard lane
  have fst : (cut.zip rounds).map (·.1) = cut := map_fst_zip (by simp [cut])
  refine .bind (.lift (Walk.mono (Φ.quiet (makes_switched h) s) fun u w ⟨anew, s⟩ => ?_))
  simp -zeta only [← anew.val .zero]; replace h := anew.good h; clear_value cut; clear anew; rename' t => t₀, u => t
  extract_lets operands
  refine .bind (.require fun c => .bind (.get ?_)); obtain ⟨len, -, -, among₀, apart, -⟩ := of_decide_eq_true c
  replace among₀ : cut ⊆ vars.V t := fun v m => of_decide_eq_true (all_eq_true.1 among₀ v m)
  have each x (m : x ∈ operands) : x.1.Good ∧ x.2 <+ cut ∧ ∀ θ, x.1.val θ cut = x.1.val θ x.2 := by
    obtain ⟨k, -, rfl⟩ := mem_map.1 m
    have sub {p} : ((cut.zip rounds).filter p).map (·.1) <+ cut := (filter_sublist.map _).trans (by rw [fst])
    refine ⟨h.sub (by split; exacts [h.coef, by simp]) fun f m => ?_, sub, fun θ => val_freed fun v m => ⟨fun c => ?_, fun c => sub.subset c⟩⟩
    · obtain ⟨y, u, rfl⟩ := mem_map.1 m; exact (of_mem_zip (mem_filter.1 u).1).1
    · obtain ⟨y, u, rfl⟩ := mem_map.1 (fst ▸ c :); exact mem_map_of_mem (mem_filter.2 ⟨u, decide_eq_true (.inl m)⟩)
  rw [nodup_append, nodup_flatMap] at apart
  have whole θ ξ (i : InRange ξ) : t.val θ cut ξ = (operands.map fun x => x.1.val θ x.2 ξ).prod := by
    have p : operands.flatMap (·.1.factors) ~ t.factors := by
      have := (perm_labels (t.factors.zip labels) (largest (number :: labels) + 1)).map (·.1)
      rw [filter_eq_self.2 fun y m => decide_eq_true (Nat.lt_succ_of_le (le_most (mem_cons_of_mem _ (of_mem_zip m).2))),
        map_fst_zip len.ge, map_flatMap] at this
      rw [flatMap_map]; exact this
    rw [map_congr_left (g := fun x => (x.1.coef : F) * val θ cut ⟨1, x.1.factors⟩ ξ) fun x m => by rw [← (each x m).2.2, ← val_coef],
      prod_map_mul, ← val_flatMap i (apart.2.1.2.imp_of_mem fun {x y} m _ k v s a b => by_contra fun c => ?_), val_perm p, val_coef]
    · congr 1; simp only [operands, map_map, Function.comp_def, apply_ite (Rat.cast : ℚ → F), Rat.cast_one]
      rw [← prod_toFinset _ nodup_range, toFinset_range, Finset.prod_ite_eq', if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (le_most mem_cons_self)))]
    · have : 1 < v.size := by have := ((each x m).1.pos v a).1; omega
      exact k (a := v) (by simp [live, c, this]; exact a) (by simp [live, c, this]; exact b)
  extract_lets least narrow
  have part p : (operands.partition p).1 ++ (operands.partition p).2 ~ operands := by
    rw [partition_eq_filter_filter]; exact filter_append_perm ..
  replace part := part fun x => !isPublic.V x.1 || heldBack.V least x.1.factors
  let R (x y : TermV × Axes) := (y.1.Good ∧ y.2 <+ cut) ∧ (∀ θ ξ, InRange ξ → ∃ g : Prop, y.1.val θ y.2 ξ = ind g * x.1.val θ x.2 ξ ∧
    (t.val θ cut ξ ≠ 0 → g)) ∧ (AllShown x.1.factors → AllShown y.1.factors)
  have nar x (m : x ∈ operands) : Makes (narrow x) (R x) := by
    obtain ⟨g, sub, -⟩ := each x m
    have low v (c : v ∈ cut) := copy_lt_unused (among₀ c)
    have pos v (c : v ∈ x.2) := h.pos v (among₀ (sub.subset c))
    have plain : Readable.bare (x.2.map (sizedBy.V t.factors)) = x.2 := map_map.trans (Unmasked.bare fun v c => (pos v c).2)
    simp only [narrow]; generalize e : @ite _ _ (_) (confined.V ..) x.1 = y
    have first : R x (y, x.2) := by
      subst e; split; swap; · exact ⟨⟨g, sub⟩, fun _ _ _ => ⟨True, by simp⟩, id⟩
      have fit := (fitted_sizedBy (A := x.2) h.goods).fitting (forall_mem_map.2 fun v c => (pos v c).1)
      refine ⟨⟨confined_good g fit, sub⟩, fun θ ξ i => ⟨_, confined_val g fit (by simp [plain]), fun z => ?_⟩, confined_shown⟩
      refine opened_map.2 (forall_mem_map.2 fun v c l m k => by_contra fun off => z (val_none i fun ζ _ e => ?_))
      exact Marks.dead k h.goods (l.resolve_right id) (by rwa [e v (sub.subset c), ← unmask (pos v c).2])
    clear e; replace g : y.Good := first.1.1
    generalize e : (fun v : Axis => ite (v ∈ cut) _ _) = σ
    have k θ := renamed_val (θ := θ) (free := x.2) g (σ := σ) (fun v c => by subst e; dsimp only; split <;> exact ⟨rfl, (g.pos v c).2⟩)
      (fun u a v b c => ?_) fun v c => ⟨fun a => e ▸ if_pos (sub.subset a), fun a => ?_⟩
    · have last z (a : Again (renamed.V y σ) z) : Makes (pure (z, x.2)) (R x) := .pure ⟨⟨a.good (k 0).1, sub⟩,
        fun θ ξ i => by rw [a.val i, (k θ).2]; exact first.2.1 θ ξ i, fun q => a.shown (forall_mem_map.2 (first.2.2 q))⟩
      split; exacts [(makes_again (k 0).1).bind last, last _ .refl]
    · subst e; have := congrArg (·.copy) c; dsimp only at c this
      by_cases p : u ∈ cut <;> by_cases q : v ∈ cut <;> simp only [p, q, if_true, if_false] at c this
      exacts [c, by have := low u p; omega, by have := low v q; omega, (idxOf_inj a).1 (by omega)]
    · subst e; by_cases p : v ∈ cut <;> simp only [p, if_true, if_false] at a; · exact a
      have := low _ (sub.subset a); dsimp only at this; omega
  clear_value narrow; generalize operands.partition _ = two at part
  have loop {l w} (sub : l ⊆ two.1 ++ two.2) (s : I K w r) := Goes.mapM_each (l := l) (f := fun x => StateT.lift (fromP (narrow x)))
    (fun d' w => d' = d ∧ I K w r) R ⟨rfl, s⟩ fun x m _ _ s => .lift (Walk.mono (Φ.quiet (nar x (part.subset (sub m))) s.2) fun _ _ q => ⟨q.1, s.1, q.2⟩)
  refine .bind (.lift (Walk.mono (Φ.quiet makes_evaluable s) fun _ w ⟨shown, s⟩ => (loop (subset_append_left ..) s).then ?_))
  rintro masked _ w ⟨hm, rfl, s⟩; refine (loop (subset_append_right ..) s).then ?_
  rintro known _ w ⟨hk, rfl, s⟩; goes; rename_i c; obtain ⟨-, -, gated, c⟩ := of_decide_eq_true c
  generalize flatMap _ masked = others at gated ⊢
  have gm y (m : y ∈ masked) := (forall₂_right_mem hm m).choose_spec.2.1
  have sz : dims.map (·.size) = sizes cut := by
    simp only [dims, map_zipWith, sizes]; rw [← map_uncurry_zip_eq_zipWith]; exact map_map.symm.trans (congrArg (map Axis.size) fst)
  refine ⟨rfl, s, ⟨apart.1, fun v m => (h.pos v (among₀ m)).2, sz, rfl, map_map, fun y m => gm y (mem_of_dedup m)⟩, fun θ => ?_⟩
  have := val_weighed (θ := θ) (t := t) (fs := []) apart.1 nofun fun v m => .inl (among₀ m)
  rw [append_nil] at this; rw [this, Summand.V.total, sz, overAll_sizes (η := 0) apart.1]
  refine sumOn_congr .zero fun ξ i _ => ?_
  have same {l l'} (f : Forall₂ R l l') : ∃ g : Prop, (l'.map fun x => x.1.val θ x.2 ξ).prod = ind g * (l.map fun x => x.1.val θ x.2 ξ).prod ∧
      (t.val θ cut ξ ≠ 0 → g) := by
    induction f with
    | nil => exact ⟨True, by simp⟩
    | cons q _ ih =>
      obtain ⟨a, b, c⟩ := q.2.1 θ ξ i; obtain ⟨a', b', c'⟩ := ih
      exact ⟨a ∧ a', by rw [map_cons, prod_cons, b, b', ind_and, mul_mul_mul_comm]; rfl, fun z => ⟨c z, c' z⟩⟩
  obtain ⟨a, ea, ha⟩ := same hm; obtain ⟨b, eb, hb⟩ := same hk
  have all := whole θ ξ i; rw [← (part.map _).prod_eq, map_append, prod_append] at all
  rw [show prodVal θ [] ξ = 1 from prodVal_eq, one_mul, mul_comm]
  dsimp only; rw [map_cons, prod_cons, map_map (l := known)]
  refine (congrArg₂ _ (Eq.trans ?_ ea) (congrArg _ (Eq.trans ?_ eb))).trans ?_; rotate_right
  · by_cases z : t.val θ cut ξ = 0
    · rw [z]; obtain e | e := mul_eq_zero.1 (all ▸ z) <;> simp only [e, mul_zero, zero_mul]
    rw [ind_pos (ha z), ind_pos (hb z), all, prod_eq_one (l := map _ (eraseDups _)) (forall_mem_map.2 fun m k => by_contra fun off => z (val_none i fun ζ r _ => ?_))]; · simp
    obtain ⟨q, u, rfl⟩ := mem_map.1 (mem_of_dedup k)
    exact (gates_dead h.goods (of_decide_eq_true (all_eq_true.1 gated q u))).2 θ ζ r off
  · rw [(perm_of_isPerm (returns_term.prod .lawful) (P := (·.1.Good)) (fun x y a b e => ?_) (fun y m => (gm y m).1) (fun y m => ?_) c).prod_eq,
      map_flatMap, flatMap_def, prod_flatten, map_map (l := masked.eraseDups)]
    · refine congrArg _ (ext_getElem (by simp) fun j _ lt => ?_); rw [length_map] at lt
      simp only [getElem_mapIdx, getElem_map, Move.V.operands, getElem!_pos masked.eraseDups j lt, Function.comp, map_replicate, prod_replicate,
        at_index (gm _ (mem_of_dedup (getElem_mem lt))).2.subset, val_at]
    · have := Bool.and_eq_true_iff.1 e; rw [alike_val a b this.1, eq_of_beq this.2]
    · obtain ⟨x, m, k⟩ := mem_flatMap.1 m; exact eq_of_mem_replicate k ▸ (gm x (mem_of_dedup m)).1
  · refine congrArg _ (map_congr_left fun y m => ?_)
    obtain ⟨x, a, q⟩ := forall₂_right_mem hk m
    dsimp only [Function.comp]; rw [at_index q.1.2.subset, value_eq (θ := θ) (η := 0) q.1.1 (q.2.2 fun f k => shown f (mem_flatMap.2 ⟨x, a, k⟩)),
      map_fst_zip (by simp), val_at]
    rw [← map_prod_left_eq_zip]; exact forall_mem_map.2 fun v _ m => i v (q.1.1.pos v m).1
end Readable.Direct
