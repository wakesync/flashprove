-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a sum-check leaves returns as terms. -/
import Modular.DescentMovePlan
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open List TermOf
variable [Setting]
theorem prefix_of_eq {α} {l m : List α} (e : l = m) : l <+: m := e ▸ prefix_rfl
theorem placed_sizes (s : Summand.V) (n) : s.dims.map (·.size) <+: (Summand.placed.V s n).dims.map (·.size) := by
  unfold Summand.placed.V; split_ifs
  · cases s.dims <;> exact prefix_rfl
  · exact prefix_rfl
  · exact (prefix_append ..).map _
  · exact prefix_of_eq (ext_getElem (by simp) fun i _ _ => by simp only [getElem_map, getElem_mapIdx]; split <;> rfl)
/-- f is a vector on v with the entries u. -/
def VectorOn (u : Axis → ℕ → F) (v : Axis) (f : FactorV) : Prop :=
  f.2 = [v] ∧ f.1.Good ∧ sizes f.1.axes = [v.size] ∧ ∀ θ, ∀ j < v.size, f.1.val θ [j] = u v j
theorem weighs_filter {u A fs} (B : Axes) (h : Forall₂ (VectorOn u) A fs) : Forall₂ (VectorOn u) (A.filter (· ∈ B)) (fs.filter (within ·.2 B)) :=
  rel_filter (fun _ _ q => by simp [q.1, within]) h
theorem weighs_prod {u A fs θ ξ} (h : Forall₂ (VectorOn u) A fs) (r : ∀ v ∈ A, ξ v < v.size) : prodVal θ fs ξ = (A.map fun v => u v (ξ v)).prod := by
  induction h with
  | nil => simp [prodVal_eq]
  | cons q _ ih => rw [forall_mem_cons] at r; rw [map_cons, prod_cons, ← ih r.2, ← q.2.2.2 θ _ r.1]; simp [prodVal_eq, q.1]
def MadeAt (D : Drawn) (n : ℕ) (q : (String × ℕ × ℕ × ℕ × ℕ) × Atom.V) : Prop := (q.2.Good ∧ ∃ e, q.2.kind = .known e ∧
  (q.2.point ≠ [] → ∀ j < volume q.2.axes, e [j] = eqAtV q.2.point j)) ∧ sizes q.2.axes = [q.1.2.1] ∧
  q.2.origin = q.1.2.2 ∧ q.2.origin.1 = n ∧ ∃ u ∈ D (q.1.2.2.2.1, q.1.2.1, q.1.2.2.2.2), ∀ θ, ∀ j < q.1.2.1, q.2.val θ [j] = u j
theorem val_known {v : Atom.V} {e θ} (h : v.kind = .known e) : v.val θ = e := funext fun _ => by rw [atom_val_eq, h]; rfl
theorem MadeAt.again {D n key x} {made : List _} (old : ∀ q ∈ made, MadeAt D n q) (h : MadeAt D n (key, x)) : MadeAt D n (key,
    (made.find? (·.1.2 = key.2)).elim x fun y => { x with kind := y.2.kind, tag := y.2.tag, parts := [] }) := by
  cases e : made.find? _ with | none => exact h | some y => ?_
  obtain ⟨⟨g, f, k, -⟩, -, -, -, u⟩ := old y (mem_of_find?_eq_some e); have := of_decide_eq_true (find?_some e :)
  have v θ := val_known (θ := θ) (v := { x with kind := y.2.kind, tag := y.2.tag, parts := [] }) k
  have t := g.fine.tagged; have t' := g.fine.untagged; simp only [Atom.V.core, k, val_known k, this] at t t' u
  have same (c : x.point ≠ []) j (lt : j < volume x.axes) : f [j] = eqAtV x.point j := by
    obtain ⟨⟨-, e, k', p⟩, s, -, -, _, a, b⟩ := h; obtain ⟨_, a', b'⟩ := u; cases Option.mem_unique a a'
    have lt' : j < key.2.1 := by simpa [volume, show x.axes.map _ = _ from s] using lt
    rw [b' 0 j lt', ← b 0 j lt', val_known k', p c j lt]
  exact ⟨⟨⟨{ h.1.1.fine with
    parts := nofun, reads _ _ _ := (v _).trans (v _).symm, kind := by simp [k], untagged c := (t' c).elim
    tagged c := (t c).trans (funext fun _ => by simp only [Option.elim, Atom.V.core, k, val_known k]; exact (val_known rfl).symm) }, nofun, nofun⟩, f, k, same⟩, h.2.1, h.2.2.1, h.2.2.2.1, by simpa only [Option.elim, v] using u⟩
theorem val_reads' {t : TermV} {θ θ' A} (h : ∀ f ∈ t.factors, f.1.val θ = f.1.val θ') : t.val θ A = t.val θ' A := by
  funext η; simp only [val_eq, prodVal_eq]; congr; funext ξ; rw [map_congr_left fun f m => by rw [h f m]]
variable [Walk] {J : List F → Order} {lucky : Prop} {d : Descent.V} {w : W} {r first : Rider} {G : List F} {c : F} {R : List ℕ}
theorem gained_at {k} (h : k ≤ G.length) : (gained G c)[k]? = some (c * G[k]?.getD 1) := by
  obtain h | rfl := h.lt_or_eq <;> simp [gained, getElem?_append, *]
/-- A term takes the new gain in the place of the old one. -/
theorem aged_term {old new : List Atom.V} {t : TermV} (g : t.Good) (h : Forall₂ (fun a g => a.Good ∧ a.axes = [] ∧ ∀ θ, a.val θ [] = g) old G)
    (h' : Forall₂ (fun a g => a.Good ∧ a.axes = [] ∧ ∀ θ, a.val θ [] = g) new (gained G c)) :
    let i := t.factors.findIdx fun f => old.any (· == f.1)
    let u : TermV := ⟨t.coef, t.factors.eraseIdx i ++ [(t.factors[i]?.elim new.getLast! fun f => new[old.findIdx (· == f.1)]!, [])]⟩
    u.Good ∧ ∀ θ, u.val θ [] 0 = c * t.val θ [] 0 := by
  intro i u
  have len := h.length_eq; have len' : new.length = G.length + 1 := by simpa [gained] using h'.length_eq
  have at' k (le : k ≤ G.length) : new[k]!.Good ∧ new[k]!.axes = [] ∧ ∀ θ, new[k]!.val θ [] = c * G[k]?.getD 1 := by
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (gained_at (c := c) le)
    rw [← e, getElem!_pos new k (by omega)]; exact h'.get (by omega) lt
  obtain ⟨k, le, e, same, prod⟩ : ∃ k ≤ G.length, u.factors = t.factors.eraseIdx i ++ [(new[k]!, [])] ∧
      (∀ v, v ∈ variablesOf.V (t.factors.eraseIdx i) ↔ v ∈ variablesOf.V t.factors) ∧
      ∀ θ η, prodVal θ t.factors η = G[k]?.getD 1 * prodVal θ (t.factors.eraseIdx i) η := by
    by_cases lt : i < t.factors.length; swap
    · refine ⟨G.length, le_rfl, ?_, by simp [eraseIdx_of_length_le (not_lt.1 lt)]⟩
      simp [u, lt, getLast?_eq_getElem?, len']
    have any : old.any (· == t.factors[i].1) := findIdx_getElem (w := lt)
    have lt' := findIdx_lt_length.2 (any_eq_true.1 any)
    obtain ⟨a, b, v⟩ := h.get lt' (len ▸ lt')
    have alike θ := a.alike (θ := θ) (g.atoms _ (getElem_mem lt)) (findIdx_getElem (w := lt'))
    have none : t.factors[i].2 = [] := by simpa [← (alike 0).1, b, sizes, -get_eq_getElem] using (g.vars _ (getElem_mem lt)).1
    have perm := (getElem_cons_eraseIdx_perm lt).symm
    refine ⟨_, (len ▸ lt').le, by simp only [u, getElem?_eq_getElem lt, Option.elim], fun x => ?_, fun θ η => ?_⟩
    · simp only [mem_variablesOf, perm.mem_iff, exists_mem_cons_iff, none, not_mem_nil, false_or]
    · rw [prodVal_eq, prodVal_eq, (perm.map _).prod_eq, map_cons, prod_cons, none, ← (alike θ).2, getElem?_eq_getElem (len ▸ lt')]
      exact congrArg (· * _) (v θ)
  obtain ⟨a, b, v⟩ := at' k le
  rw [show u = ⟨t.coef, _⟩ from congrArg _ e]
  refine ⟨(goods_append.2 ⟨g.sub (by simp) (eraseIdx_subset ..), goods_iff.2 (forall_mem_singleton.2 ⟨a, by rw [b], by simp [Unmasked]⟩)⟩).sub g.coef fun _ => id, fun θ => ?_⟩
  rw [val_eq (t := t), ← sumOn_smul, val_eq_sumOn .zero (A := (vars.V t).removeAll []) (nodup_others.filter _) fun x _ => ?_]
  · congr; funext η; rw [prodVal_append, prod]; simp only [prodVal, factorVal, map_nil, v]; ring
  · simp only [mem_remove, vars.V, ← same, mem_variablesOf]; simp [or_and_right, exists_or]
theorem goes_age (A : Aging R J lucky) (old : d.Aged R G) (fine : d.Fine) (s : J (gained G c) d.readings w fun θ => c * (d.aged G first θ + d.owed θ) + r θ) :
    Goes age.V d w fun _ d' w' => (d'.vectors = d.vectors ∧ d'.sources = d.sources) ∧ d'.Aged R (gained G c) ∧
      StandsOn (J (gained G c)) d' w' fun θ => d'.aged (gained G c) first θ + r θ := by
  unfold age.V; refine .bind (.lift (Walk.mono (A.ages s) ?_))
  rintro _ w ⟨⟨l, rfl, e⟩, s⟩; rw [Option.elim_some]; goesM; rename_i k
  simp only [decide_eq_true_eq, List.isEmpty_iff] at k
  refine (Goes.mapM_each (fun d' w => d' = d ∧ J _ _ w _) (fun x a => a.Good ∧ a.axes = [] ∧ ∀ θ, a.val θ [] = x []) ⟨rfl, s⟩ fun x _ _ _ ⟨e, i⟩ =>
    .lift (Walk.mono ((A.floor _).quiet (makes_known (A := []) nofun) i) fun _ _ ⟨⟨g, ax, kind, _⟩, i⟩ =>
      ⟨⟨g, ax, fun θ => congrFun (val_known kind) _⟩, e, i⟩)).mono ?_
  rintro new d w ⟨all, rfl, s⟩
  replace all := e ▸ (forall₂_map_right_iff (R := fun (a : Atom.V) g => a.Good ∧ a.axes = [] ∧ ∀ θ, a.val θ [] = g)).2 (forall₂_map_left_iff.1 all).flip
  have each t m := aged_term (fine.waiting t m) old.gains all
  refine .modifyGet ⟨⟨rfl, rfl⟩, ⟨all, fun x m => (old.matrices x m).imp_right fun _ => by simp [gained]; omega, old.reads⟩,
    { fine with waiting := forall_mem_map.2 fun t m => (each t m).1 }, trivial, same_rider s fun θ => ?_⟩
  simp only [Descent.V.aged, Descent.V.owed, k, append_nil, owed_eq, map_map, Function.comp_def, gained_at (Nat.zero_le _), Option.getD_some]
  rw [map_congr_left (g := fun t => c * t.val θ [] 0) fun t m => (each t m).2 θ,
    map_congr_left (l := d.matrices) (f := fun x => (gained G c)[x.2.2]?.getD 1 * _) fun x m => by rw [gained_at (old.matrices x m).2, Option.getD_some, mul_assoc],
    sum_map_mul_left, sum_map_mul_left, sum_nil]; ring
theorem goes_moveAll (A : Aging R J lucky) {N} {ms : List Move.V} (keys) (a : N → Values) (h : ∀ m ∈ ms, m.Good)
    (read : ms.flatMap (·.masked.flatMap (·.1.factors.flatMap (·.1.reads))) ⊆ R) (old : d.Aged R G)
    (s : StandsOn (J G) d w fun θ => d.aged G first θ + (ms.map fun m => m.summand.total m.operands θ).sum) :
    Goes (moveAll.V ms) d w fun _ d' w' => ∃ D : Drawn, Sourced D d d' ∧ (lucky → D.Shows keys a) ∧ Lately R J first d' w' := by
  have := A.move (r := fun θ => d.aged G first θ + d.owed θ) (ss := ms.map (·.summand)) (y := fun n => ms[n]?.elim 0 (·.operands)) keys a
    (forall_mem_map.2 fun m k => (h m k).veils) (fun n i θ θ' e => by
      cases k : ms[n]? with | none => rfl | some m => ?_
      have k := mem_of_getElem? k
      funext is; refine congrFun (val_reads' fun f u => ?_) _
      by_cases lt : i < m.masked.length; swap; · rw [getElem!_neg m.masked i lt] at u; cases u
      rw [getElem!_pos m.masked i lt] at u
      exact (((h m k).masked _ (getElem_mem lt)).1.atoms f u).fine.reads _ _ fun j v =>
        e j (read (mem_flatMap.2 ⟨m, k, mem_flatMap.2 ⟨_, getElem_mem lt, mem_flatMap.2 ⟨f, u, v⟩⟩⟩))) (same_rider s.2.2 fun θ => by
      rw [add_right_comm]; congr 2; exact ext_getElem (by simp) fun i lt _ => by simp [length_map _ ▸ lt])
  unfold moveAll.V newDraw.V; dsimp only
  refine .bind (.lift (Walk.mono this fun _ w q => .bind (.lift (Walk.mono q ?_))))
  rintro x w ⟨D, left, luck, c, s'⟩
  refine (goes_age A old s.1 s').then fun _ d₀ w ⟨e, aged, s⟩ => .bind (.modifyGet ?_)
  simp only [Sourced, ← e.1, ← e.2]; clear e this old s' q
  have Φ := A.floor (gained G c); generalize hr : d₀.aged _ first = r at s; rename' d₀ => d; let I := J (gained G c)
  rw [forall₂_map_left_iff] at left
  let tot (l : List (Move.V × Reduced.V)) θ := (l.map fun q => q.1.summand.rest q.2 q.1.operands θ).sum
  refine .bind (.forIn (fun done made d' w => Descent.V.Like { d with sources := d.sources + 1 } d' ∧ (∀ q ∈ made, MadeAt D d.sources q) ∧
    StandsOn I d' w fun θ => r θ + tot (ms.zip x.left) θ - tot done θ) ⟨.refl, nofun, { s.1 with }, s.2.1, same_rider s.2.2 fun θ => ?_⟩ ?_ ?_)
  · beta_reduce; rw [show tot [] θ = 0 from rfl, sub_zero]; refine congrArg (fun l : List F => r θ + l.sum + d.owed θ) ?_
    exact ext_getElem (by simp) fun i _ lt => by simp [show i < ms.length by simp at lt; omega]
  · rintro done ⟨m, y⟩ rest made d₁ w e ⟨like, old, s⟩
    have mem : (m, y) ∈ ms.zip x.left := by simp [e]
    have g := h m (of_mem_zip mem).1; have lv := forall₂_zip left mem; have pre := g.dims ▸ placed_sizes m.summand x.point.length
    let u v := Reduced.eq.V y (m.cut.idxOf v)
    refine .bind (.forIn (fun done b d' w => d' = d₁ ∧ StandsOn I d₁ w _ ∧ (∀ q ∈ b.1, MadeAt D d.sources q) ∧ Forall₂ (VectorOn u ·.1.1) done b.2)
      ⟨rfl, s, old, .nil⟩ ?_ ?_)
    · rintro done ⟨⟨v, i⟩, z, W, p⟩ rest ⟨made, point⟩ _ w e ⟨rfl, s, old, ws⟩
      obtain ⟨k, at'⟩ := mem_iff_getElem?.1 (e ▸ mem_append_right done mem_cons_self :)
      simp only [getElem?_zip_eq_some, getElem?_zipIdx, Option.map_eq_some_iff, Prod.mk.injEq, zero_add] at at'
      obtain ⟨⟨_, hv, rfl, rfl⟩, hz, hW, hp⟩ := at'
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hv
      have sz : z.size = m.cut[k].size := by
        have := pre.getElem (i := k) (by simpa [sizes]); obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hz; simpa [sizes] using this.symm
      obtain ⟨u', hu, eq⟩ := lv.drawn k z hz; rw [sz] at hu eq
      have fin {made key} (old : ∀ q ∈ made, MadeAt D d.sources q) (some : (lookup key made).isSome) (one : key.2.1 = m.cut[k].size)
          (two : u' ∈ D (key.2.2.2.1, key.2.1, key.2.2.2.2)) : VectorOn u m.cut[k] ((lookup key made).get!, [m.cut[k]]) := by
        obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 some
        obtain ⟨l, l', rfl, -⟩ := lookup_eq_some_iff.1 e
        obtain ⟨q, s, -, -, _, c, val⟩ := old (key, b) (by simp); cases Option.mem_unique c two
        rw [e]; exact ⟨rfl, q.1, one ▸ s, fun θ j c => (val θ j (one ▸ c)).trans (by simp only [u, g.nodup.idxOf_getElem, eq j c])⟩
      dsimp only; refine .ite (fun new => .bind (Φ.make (makes_known (by simpa [Unmasked] using g.bare _ (getElem_mem lt))) s
        fun b w ⟨good, ax, kind, _⟩ s => .pure ?_)) fun c => .pure ⟨rfl, s, old, rel_append ws (.cons (fin old (by simpa using c) rfl hu) .nil)⟩
      refine (fun old => ⟨rfl, s, old, rel_append ws (.cons (fin old (by simp [lookup_append]) rfl hu) .nil)⟩)
        (forall_mem_append.2 ⟨old, forall_mem_singleton.2 (.again old ⟨⟨good.marked, _, kind, fun _ j c => ?_⟩, by simp [ax, sizes], rfl, rfl, u', hu, fun θ j c => ?_⟩)⟩)
      · simpa only [Reduced.eq.V, getElem!_def, hW, hp] using (lv.eqs k z hz).2 j (by simpa [ax, volume, sz] using c)
      rw [val_known (e := W.entry) (by exact kind), ← eq j c, Reduced.eq.V, getElem!_def, hW]
    rintro ⟨made, point⟩ _ w ⟨rfl, s, old, ws⟩
    have n := congrArg length g.dims; have := pre.length_le; have := lv.weights; have := lv.points
    simp only [length_map, sizes] at *
    replace ws : Forall₂ (VectorOn u) m.cut point := by
      rw [← forall₂_map_left_iff (f := fun q : (Axis × ℕ) × _ => q.1.1), ← Function.comp_def Prod.fst, ← map_map, map_fst_zip (by simp; omega)] at ws
      simpa using ws
    refine (Adds.forIn (fun q θ => q.2 * sumOn q.1.2 (fun ξ => (q.1.2.map fun v => u v (ξ v)).prod * q.1.1.val θ q.1.2 ξ) 0)
      ?_ _ _ _ (s.congr fun θ => ?_)).then fun _ _ _ q => .pure ⟨like.trans q.1, old, q.2⟩
    · rintro ⟨⟨t, vs⟩, c⟩ k d w r s; obtain ⟨good, sub⟩ := g.masked _ (of_mem_zip k).1
      have ws := weighs_filter vs ws
      have p : m.cut.filter (· ∈ vs) ~ vs := (perm_ext_iff_of_nodup (g.nodup.filter _) (g.nodup.sublist sub)).2 fun v => by simpa using fun c => sub.subset c
      refine .bind (Φ.make (makes_known (by simp [Unmasked])) s fun b w ⟨gb, ax, kind, _⟩ s => (adds_addTerms Φ (forall_mem_singleton.2 ?_) _ _ _
        (s.congr fun θ => congrArg _ ?_)).then fun _ _ _ q => .pure ⟨rfl, q⟩)
      · refine (goods_append.2 ⟨good.goods, goods_iff.2 (forall_mem_cons.2 ⟨⟨gb, by rw [ax], by simp [Unmasked]⟩, fun f k => ?_⟩)⟩).sub good.coef fun _ => id
        obtain ⟨v, c, q⟩ := forall₂_right_mem ws k
        exact ⟨q.2.1, by rw [q.1, q.2.2.1]; rfl, by simpa [q.1, Unmasked] using g.bare v (mem_filter.1 c).1⟩
      · dsimp only; rw [owed_cons, owed_nil, add_zero, val_weighed (g.nodup.sublist sub) (fun v k => ?_) fun v k => .inr ?_, ← sumOn_smul]
        · refine sumOn_congr' fun ξ i _ => ?_
          rw [← (p.map _).prod_eq, ← weighs_prod (θ := θ) ws fun v k => i v (p.subset k)]; simp [prodVal_eq, val_known kind, mul_assoc]
        · obtain ⟨f, k, c⟩ := mem_variablesOf.1 k; obtain rfl | k := mem_cons.1 k; · cases c
          obtain ⟨v, k, q⟩ := forall₂_right_mem ws k; exact mem_singleton.1 (q.1 ▸ c) ▸ p.subset k
        · obtain ⟨f, c, q⟩ := forall₂_right_mem ws.flip (p.symm.subset k); exact mem_variablesOf.2 ⟨f, mem_cons_of_mem _ c, q.1 ▸ mem_singleton_self _⟩
    · simp only [tot, map_append, sum_append, map_singleton, sum_singleton]; rw [← sub_sub, ← sub_eq_iff_eq_add]; refine congrArg _ ?_
      have un := congrArg length g.unknown; have := lv.coefs; simp only [length_map] at un
      refine congrArg _ (ext_getElem (by simp; omega) fun j _ lt => ?_); rw [length_mapIdx] at lt
      have e : m.summand.unknown[j].1 = m.masked[j].2.map m.cut.idxOf := by
        have := congrArg (·[j]?) g.unknown; simpa [lt, un ▸ lt] using this
      have sub := (g.masked _ (getElem_mem (un ▸ lt))).2
      have sz : (m.masked[j].2.map m.cut.idxOf).map (m.summand.dims[·]!.size) = sizes m.masked[j].2 := by
        refine .trans ?_ (at_index sub.subset Axis.size); rw [show m.cut.map Axis.size = _ from g.dims.symm]
        exact map_congr_left (forall_mem_map.2 fun v k => by simp [n ▸ idxOf_lt_length_of_mem (sub.subset k)])
      simp only [getElem_map, getElem_zip, getElem_mapIdx, e, sz, overAll_sizes (η := 0) (g.nodup.sublist sub), Move.V.operands,
        getElem!_pos m.masked j (un ▸ lt), getElem!_pos y.coefs j (by omega), val_at, zipWith_map, zipWith_self, u]
  · rintro made _ w ⟨⟨_, _, _, _, rfl⟩, old, s⟩
    refine .modifyGet ⟨D, ⟨_, rfl, rfl, forall_mem_map.2 fun q k => ?_⟩, luck, _, ⟨aged.1, aged.2, aged.3⟩, { s.1 with vectors := fun v k => ?_ }, s.2.1,
      same_rider s.2.2 (by simp [Descent.V.owed, ← hr, Descent.V.aged])⟩
    · obtain ⟨-, a, b, c, e⟩ := old q k; exact ⟨c, fun n z => by cases a.symm.trans z; exact b ▸ e⟩
    · rw [← Array.mem_toList_iff, Array.toList_appendList, mem_append, Array.mem_toList_iff] at k
      exact k.elim (s.1.vectors v) fun k => let ⟨q, k, e⟩ := mem_map.1 k; e ▸ (old q k).1
end Readable.Direct.Mod
