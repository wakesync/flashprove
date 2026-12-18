-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The terms on large factors close. -/
import Direct.Descent
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List TermOf
variable [Setting] {x : TermV} {a : Atom.V} {ts : List TermV} {A B : Axes} {θ : Tabs F} {η : Axis → ℕ}
theorem val_live (g : a.Good) (r : InRange η) : x.val θ (live a.axes) η = x.val θ a.axes η := val_free r fun v _ ne =>
  ⟨fun m => (mem_filter.1 m).1, fun m => mem_filter.2 ⟨m, by have := (g.fine.axes v m).1; simp; omega⟩⟩
theorem val_alone : val θ a.axes ⟨1, [(a, a.axes)]⟩ η = a.val θ (a.axes.map η) := by
  rw [val_closed fun v => by simp [mem_varsV]]; simp [prodVal_eq]
/-- x is the inner product of a factor and the rest. -/
def Split (x : TermV) (q : Atom.V × TermV) : Prop := q.1.Good ∧ q.2.Good ∧
  ∀ θ, x.val θ [] 0 = sumOn (live q.1.axes) (fun η => q.1.val θ (q.1.axes.map η) * q.2.val θ (live q.1.axes) η) 0
theorem split_at (h : x.Good) {i} (lt : i < x.factors.length) (n : x.factors[i]!.2.Nodup) : Split x (x.factors[i]!.1, times.V ⟨1, []⟩
    ⟨x.coef, x.factors.eraseIdx i⟩ (x.factors[i]!.2.zip x.factors[i]!.1.axes) (1 + (x.factors[i]!.1.axes.map (·.copy)).sum)) := by
  have perm := getElem_cons_eraseIdx_perm lt
  rw [getElem!_pos x.factors i lt] at *
  generalize x.factors[i] = f, x.factors.eraseIdx i = rest at *
  obtain ⟨a, vs⟩ := f
  have m := perm.subset mem_cons_self; have g := h.atoms _ m; have fit := (h.vars _ m).1
  have len : vs.length = a.axes.length := by simpa [sizes] using congrArg length fit
  simp only [times.V, one_mul, nil_append]
  set σ : Axis → Axis := fun v => ((vs.zip a.axes).lookup v).getD { v with copy := v.copy + (1 + (a.axes.map (·.copy)).sum) }
  have all : vs.map σ = a.axes := map_lookup_zip n len _
  have cases v : (σ v = { v with copy := v.copy + (1 + (a.axes.map (·.copy)).sum) } ∧ σ v ∉ a.axes) ∨ (v, σ v) ∈ vs.zip a.axes := by
    refine (lookup_cases ..).imp_left fun y => ⟨y.1, fun c => ?_⟩
    have e : (σ v).copy = _ := congrArg (·.copy) y.1
    have := single_le_sum (by simp) _ (mem_map_of_mem (f := (·.copy)) c); dsimp only at e; omega
  have z := h.sub h.coef perm.subset
  have key θ := renamed_val (θ := θ) (free := []) (σ := σ) z (fun v k => (cases v).elim (fun y => y.1 ▸ ⟨rfl, (z.pos v k).2⟩)
    fun y => ⟨(size_of_zip fit y).symm, (g.fine.axes _ (of_mem_zip y).2).2⟩) (fun v _ u _ e => ?_) (by simp)
  · simp only [renamed.V, map_cons, all] at key ⊢
    refine ⟨g, (key 0).1.sub h.coef (subset_cons_self ..), fun θ => ?_⟩
    rw [show x.val θ [] = _ from (val_perm perm).symm, ← (key θ).2,
      val_open (g.fine.nodup.filter _) (fun v k => mem_varsV.2 ⟨_, mem_cons_self, (mem_filter.1 k).1⟩) .zero]
    refine sumOn_congr .zero fun η r _ => (val_live g r).trans ?_
    rw [val_live g r, val_coef, ← singleton_append, val_append r fun v _ k _ => by simpa [mem_variablesOf] using k, val_alone, val_coef (c := x.coef)]
    ring
  rcases cases v with p | p <;> rcases cases u with q | q
  · have := p.1.symm.trans (e.trans q.1); cases v; cases u; simpa using this
  · exact (p.2 (e ▸ (of_mem_zip q).2)).elim
  · exact (q.2 (e ▸ (of_mem_zip p).2)).elim
  · exact inj_on_of_nodup_map (all ▸ g.fine.nodup) (of_mem_zip p).1 (of_mem_zip q).1 e
theorem makes_largest (h : ∀ x ∈ ts, x.Good) (picks) : Makes ((ts.mapM largest.V).run picks) fun q => Forall₂ Split ts q.1 := by
  induction ts generalizing picks with
  | nil => exact .pure .nil
  | cons x ts ih =>
    rw [mapM_cons]
    refine Makes.bind (m := largest.V x picks) (Q := fun q => Split x q.1) ?_ fun u p =>
      Makes.bind (m := (ts.mapM largest.V).run u.2) (ih (fun y m => h y (by simp [m])) _) fun _ q => .pure (Forall₂.cons p q)
    unfold largest.V; dsimp only
    split <;> exact Makes.require.bind fun _ e => .pure ((of_decide_eq_true e).elim (split_at (h x (by simp))))
theorem makes_masked (g : ∀ x ∈ ts, x.Good) (u : Fitted A) {name} : Makes (Atom.numbered.V (Tensor.named.V ⟨B, ts⟩ name A true) >>= fun y =>
    pure (({ y with reads := y.id :: y.reads }, y.axes) : FactorV)) fun f => Goods [f] ∧ f.2 = Readable.bare A ∧
      ∀ θ η, f.1.val θ ((Readable.bare A).map η) = ind (Alive (many A) η) * sumVal θ (Readable.bare A) ts η := by
  simp only [Tensor.named.V, Atom.laid.V]
  let y id tag reads : Atom.V := ⟨id, name, Readable.bare A, .named true, reads, ts, 0, false, A.map (·.masks), 0, [], [], (0, 0, 0), tag, 0, false, false, false, 92⟩
  have core {i t r i' t' r'} : (y i t r).core = (y i' t' r').core := funext₂ fun _ _ => atom_val_eq.trans atom_val_eq.symm
  have good id (tag : TagV) reads (le : Tensor.reads.V ⟨B, ts⟩ ⊆ reads) (n : tag.number ≠ none) (d : (Readable.bare A).Nodup) (s : ∀ v ∈ Readable.bare A, 0 < v.size)
      (m : tag.meant = (y id tag reads).core) : (y id tag reads).Good := by
    refine Atom.V.good_iff.2 ⟨⟨d, fun v a => ⟨s v a, unmasked_bare v a⟩, by simpa only [y, Atom.sized.V, masked_bare] using u, rfl, le_rfl,
      fun _ θ η _ => sum_val unmasked_bare (.inl ⟨_, rfl⟩), fun θ θ' e => funext fun _ => ?_, trivial, fun _ => m, (absurd · n)⟩, g, nofun⟩
    simp only [y, atom_val_eq, Kind.V.val, sumVal_eq]
    exact congrArg _ (congrArg _ (map_congr_left fun x k => congrFun ((g x k).val_reads fun f p i q => e i
      (le (mem_eraseDups.2 (mem_flatMap.2 ⟨x, k, mem_flatMap.2 ⟨f, p, q⟩⟩)))) _))
  refine (makes_numbered fun id tag n m d s => good id tag _ (fun _ k => k) n d s (m.trans core)).bind ?_
  rintro _ ⟨z, id, tag, rfl⟩
  have n : tag.number ≠ none := z.fine.untagged
  exact .pure ⟨goods_iff.2 (forall_mem_singleton.2 ⟨good _ _ _ (subset_cons_self ..) n z.fine.nodup (fun v m => (z.fine.axes v m).1)
    ((z.fine.tagged n).trans core), rfl, unmasked_bare⟩), rfl, fun _ _ =>
      (sum_val (a := y ..) unmasked_bare (.inl ⟨_, rfl⟩)).trans (by simp only [y, Atom.sized.V, masked_bare])⟩
theorem bare_live (g : a.Good) : Readable.bare (live (Atom.sized.V a)) = live a.axes := by rw [← g.fine.bare, Readable.bare, Readable.bare, live, live, filter_map]; rfl
/-- The masks that the terms share change nothing beside a. -/
theorem shared_masks (g : a.Good) (h : ∀ x ∈ ts, x.Good) : let B := Tensor.sized.V ⟨live a.axes, ts⟩ false
    (Fitted B ∧ Readable.bare B = live a.axes) ∧ ((∀ q ∈ B.zip (live (Atom.sized.V a)), q.1.masks ⊆ q.2.masks ∨ ∀ x ∈ ts, within (Readable.bare [q.1]) (vars.V x)) →
      ∀ θ η, ¬Alive (many B) η → a.val θ (a.axes.map η) * sumVal θ (live a.axes) ts η = 0) := by
  have u : Unmasked (live a.axes) := fun v k => (g.fine.axes v (mem_filter.1 k).1).2
  refine ⟨⟨forall_mem_map.2 fun v _ m k => Marks.fits (v := v) (mem_filter.1 k).1
    (goods_iff.2 fun f k => let ⟨x, p, q⟩ := mem_flatMap.1 k; goods_iff.1 (h x p).goods f q), map_map.trans u.bare⟩, fun k θ η dead => by_contra fun z => dead ?_⟩
  simp only [Tensor.sized.V, ← bare_live g, Readable.bare, map_map, ← map_prod_right_eq_zip, forall_mem_map] at k ⊢
  intro _ c₀ m on; obtain ⟨c₁, big⟩ := mem_filter.1 c₀; obtain ⟨v, c, rfl⟩ := mem_map.1 c₁
  refine by_contra fun off => z (mul_eq_zero.2 ((k v c).imp (fun s => dead_val g fun l => off (l v (mem_filter.2 ⟨(mem_filter.1 c).1, big⟩) m (s on)))
    fun all => sumVal_eq.trans (sum_eq_zero (forall_mem_map.2 fun x p => val_dead (v := { v with masks := [] }) (h x p) ?_ (of_decide_eq_true big) (bare_live g ▸ mem_bare c) off))))
  exact (of_decide_eq_true (all_eq_true.1 (mem_filter.1 on).2 _ (mem_map_of_mem (mem_filter.2 ⟨p, by simpa [within] using all x p⟩))) :)
theorem mem_of_mem_eraseDups {α} [BEq α] : ∀ {l : List α} {a}, a ∈ l.eraseDups → a ∈ l
  | [], _, h => h
  | b :: l, _, h => have := List.length_filter_le (fun c => !c == b) l
    List.mem_cons.2 ((List.mem_cons.1 (List.eraseDups_cons (a := b) (as := l) ▸ h :)).imp_right fun k => (List.mem_filter.1 (mem_of_mem_eraseDups k)).1)
  termination_by l => l.length
theorem sum_groups {α β} {l : List α} {gs : List β} {p : α → β → Bool} (f : α → F) (h : ∀ x ∈ l, gs.countP (p x) = 1) :
    (gs.map fun b => ((l.filter (p · b)).map f).sum).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have one (gs : List β) : (gs.map fun b => if p x b then f x else 0).sum = gs.countP (p x) * f x := by
      induction gs with
      | nil => simp
      | cons b _ k => by_cases e : p x b <;> simp [e, k, add_mul, add_comm]
    rw [map_cons, sum_cons, ← ih fun y m => h y (by simp [m]), ← one_mul (f x), ← Nat.cast_one, ← h x (by simp), ← one, ← sum_map_add]
    exact congrArg _ (map_congr_left fun b _ => by by_cases e : p x b <;> simp [e])
theorem goes_closeLarge [Walk] {I d w r} (Φ : Floor I False) (s : StandsOn I d w r) :
    Goes closeLarge.V d w fun _ d' w' => d.Near d' ∧ StandsOn I d' w' r := by
  unfold closeLarge.V; dsimp only
  refine .bind (Φ.make makes_choice s fun picks w _ s => (Goes.forIn (Q := fun _ d' w' => d.Near d' ∧ StandsOn I d' w' r)
    (fun _ _ d' w' => d.Near d' ∧ StandsOn I d' w' r) ⟨.refl, s⟩ ?_ fun _ _ _ => id).then ?_)
  · rintro - - - picks d₁ w - ⟨near, s⟩; goes
    have near' := near.like (⟨_, _, _, _, rfl⟩ : d₁.Like { d₁ with large := [] })
    refine Φ.make (r := fun θ => r θ + owed θ d₁.large) (makes_largest s.1.large picks)
      ⟨{ s.1 with large := nofun }, { s.2.1 with }, same_rider s.2.2 fun θ => by simp [Descent.V.owed]; ring⟩ fun ⟨qs, rest⟩ w all s => ?_
    refine .ite (fun e => .pure ⟨near', s.congr fun θ => ?_⟩) fun _ => ?_
    · obtain rfl : qs = [] := isEmpty_iff.1 e; rw [forall₂_nil_right_iff.1 all]; simp
    have ok q (m : q ∈ qs) := let ⟨_, _, p⟩ := forall₂_right_mem all m; And.intro p.1 p.2.1
    let f θ (q : Atom.V × TermV) := sumOn (live q.1.axes) (fun η => q.1.val θ (q.1.axes.map η) * q.2.val θ (live q.1.axes) η) 0
    goes; rename_i once
    refine (Goes.mapM_each (fun d' w' => d' = _ ∧ StandsOn I d' w' _) (fun a t => t.Good ∧ ∀ θ, t.val θ [] 0 = ((qs.filter (·.1 == a)).map (f θ)).sum)
      ⟨rfl, s⟩ ?_).mono ?_
    · rintro a m _ w ⟨rfl, s⟩
      obtain ⟨q, mq, rfl⟩ := mem_map.1 (mem_of_mem_eraseDups m); have g := (ok q mq).1
      have gs : ∀ x ∈ (qs.filter (·.1 == q.1)).map (·.2), x.Good := forall_mem_map.2 fun p k => (ok p (mem_filter.1 k).1).2
      obtain ⟨own, e, go, val⟩ : ∃ own, (if q.1.lasting && !q.1.parts.isEmpty then q.1.parts else [⟨1, [(q.1, q.1.axes)]⟩]) = own ∧
          (∀ x ∈ own, x.Good) ∧ ∀ θ η, InRange η → ind (Alive (many (Atom.sized.V q.1)) η) * sumVal θ q.1.axes own η = q.1.val θ (q.1.axes.map η) := by
        refine ⟨_, rfl, ?_⟩; split
        · exact ⟨(Atom.V.good_iff.1 g).2.1, fun θ η i => (g.fine.parts (by simp_all) θ η i).symm⟩
        · exact ⟨forall_mem_singleton.2 (goods_iff.2 (forall_mem_singleton.2 ⟨g, rfl, fun v k => (g.fine.axes v k).2⟩)), 
            fun θ η _ => by simpa [sumVal_eq, val_alone] using ind_mul (dead_val g)⟩
      obtain ⟨⟨fit, bare'⟩, dead⟩ := shared_masks g gs
      rw [e]; refine .bind (.require fun k => ?_)
      refine .bind (Φ.make (makes_masked go (g.fine.masks.sub (filter_subset_self _))) s fun y w ⟨y₁, y₂, y₃⟩ s =>
        .bind (Φ.make (makes_masked gs fit) s fun z w ⟨z₁, z₂, z₃⟩ s => .pure ⟨⟨goods_append.2 ⟨y₁, z₁⟩, fun θ => ?_⟩, rfl, s⟩))
      erw [bare_live g] at y₂ y₃; rw [bare'] at z₂ z₃
      rw [show many _ = many (Atom.sized.V q.1) from filter_filter.trans (filter_congr (by simp +contextual))] at y₃
      rw [val_eq_sumOn (A := live q.1.axes) .zero ((g.fine.nodup.filter _).filter _) fun v _ => by simp [mem_varsV, y₂, z₂],
        map_congr_left (g := fun p => sumOn (live q.1.axes) (fun η => q.1.val θ (q.1.axes.map η) * p.2.val θ (live q.1.axes) η) 0) fun p k => by
          have := (ok p (mem_filter.1 k).1).1.alike (θ := θ) g (mem_filter.1 k).2; simp only [f, this.1, this.2], ← sumOn_listSum]
      refine sumOn_congr .zero fun η i _ => ?_
      have := ind_mul (dead (by simpa only [all_eq_true, decide_eq_true_eq] using k) θ η); rw [mul_left_comm] at this
      simpa [prodVal_eq, y₂, z₂, y₃, z₃, sum_map_mul_left, ← val θ η i, sumVal_eq, val_live g i, Function.comp_def, -mul_eq_mul_left_iff] using this
    rintro new _ w ⟨each, rfl, s⟩
    refine (adds_addTerms Φ (fun t m => let ⟨_, _, p⟩ := forall₂_right_mem each m; p.1) _ _ r (s.congr fun θ => congrArg _ ?_)).then
      fun _ _ _ p => (goes_descend_nil Φ p.2).then fun _ _ _ q => .pure ⟨(near'.like p.1).trans q.1, q.2.1⟩
    refine owed_eq.trans (.trans (congrArg _ ?_) ((sum_groups (f θ) (by simpa only [all_eq_true, decide_eq_true_eq] using once)).symm.trans
      ((congrArg _ ?_).trans owed_eq.symm))) <;> rw [← forall₂_eq_eq_eq, forall₂_map_left_iff, forall₂_map_right_iff]
    exacts [all.imp fun _ _ q => q.2.2 θ, each.imp fun _ _ q => (q.2 θ).symm]
  rintro _ d₁ w ⟨near, s⟩; goes; rename_i named
  have each x (m : x ∈ d₁.waiting) : Parts (substitute.V x 0 []) x := substitute_parts (s.1.waiting x m) (.inl (by
    have := all_eq_true.1 named x m; revert this; beta_reduce; cases x.factors[0]!.1.kind <;> simp))
  refine Φ.make (r := fun θ => r θ + owed θ d₁.waiting) makes_evaluable
    ⟨{ s.1 with waiting := nofun }, { s.2.1 with }, same_rider s.2.2 fun θ => by simp [Descent.V.owed]; ring⟩ fun _ w shown s => ?_
  refine (Adds.forIn (fun t θ => t.val θ [] 0) (fun x m d w r s => ?_) _ w r (s.congr fun θ => congrArg _ ?_)).then
    fun _ _ _ q => .pure ⟨near.like (.trans ⟨_, _, _, _, rfl⟩ q.1), q.2⟩
  · have g : x.Good := let ⟨y, a, b⟩ := mem_flatMap.1 m; (each y a).1 x b
    have p := unmasked_parts (free := []) g
    exact (Adds.lift (I := I) (fun _ _ _ => Φ.known) d w r (s.congr fun θ => congrArg _ ((value_eq (θ := θ) (η := 0) (p.1 _ (.head _))
      (fun f k => shown f (mem_flatMap.2 ⟨x, m, (Readable.unmasked_same g).1 k⟩)) [] false nofun).trans (by simpa using! p.owed)).symm)).then fun _ _ _ q => .pure ⟨rfl, q⟩
  · beta_reduce; rw [map_flatMap, flatMap_def, sum_flatten, map_map, owed_eq]
    exact congrArg _ (map_congr_left fun x m => ((each x m).owed.symm.trans owed_eq :))
end Readable.Direct
