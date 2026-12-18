-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a sum-check leaves returns as terms. -/
import Direct.DescentMovePlan
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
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
def MadeAt (D : Drawn) (n : ℕ) (q : (String × ℕ × ℕ × ℕ × ℕ) × Atom.V) : Prop := (q.2.Good ∧ ∃ e, q.2.kind = .known e) ∧ sizes q.2.axes = [q.1.2.1] ∧
  q.2.origin = q.1.2.2 ∧ (q.2.origin.1 = n ∧ Unmasked (Atom.sized.V q.2) ∧ q.2.tag.number ≠ none) ∧
  ∃ u ∈ D (q.1.2.2.2.1, q.1.2.1, q.1.2.2.2.2), ∀ θ, ∀ j < q.1.2.1, q.2.val θ [j] = u j
theorem val_known {v : Atom.V} {e θ} (b : Unmasked (Atom.sized.V v)) (h : v.kind = .known e) : v.val θ = e := funext fun _ => by rw [bare_val b, h]; rfl
theorem MadeAt.again {D n key x} {made : List _} (old : ∀ q ∈ made, MadeAt D n q) (h : MadeAt D n (key, x)) : MadeAt D n (key,
    (made.find? (·.1.2 = key.2)).elim x fun y => { x with kind := y.2.kind, tag := y.2.tag, parts := [] }) := by
  cases e : made.find? _ with | none => exact h | some y => ?_
  obtain ⟨⟨g, f, k⟩, -, -, ⟨-, b, t⟩, u, m, is⟩ := old y (mem_of_find?_eq_some e); have := of_decide_eq_true (find?_some e :)
  obtain ⟨⟨⟨G, -, -, B⟩, f', k'⟩, size, o, ⟨o', b', -⟩, u', m', is'⟩ := h
  have v θ := val_known (θ := θ) (v := { x with kind := y.2.kind, tag := y.2.tag, parts := [] }) b' k
  have q := G.kind; rw [k'] at q; simp only [val_known b k, val_known b' k', this] at is is' m; cases Option.mem_unique m m'
  exact ⟨⟨⟨{ G with
    parts := nofun, reads _ _ _ := (v _).trans (v _).symm, untagged c := (t c).elim
    kind := by
      simp only [Option.elim, k]; exact fun a c n z l j lt => by cases size.symm.trans z; rw [is 0 j lt, ← is' 0 j lt]; exact q a c _ z l j lt
    tagged c := (g.fine.tagged t).trans (funext fun _ => by
      simp only [Option.elim, Atom.V.core, k, val_known b k]; exact (val_known (by exact b') rfl).symm) }, nofun, nofun, B⟩, f, k⟩, size, o, ⟨o', b', t⟩,
    u, m, by simpa only [Option.elim, v] using is⟩
variable [Walk] {I : Order} {lucky : Prop} {d : Descent.V} {w : W} {r : Rider}
theorem goes_moveAll (Φ : Floor I lucky) {J} {ms : List Move.V} (keys) (a : J → Values) (h : ∀ m ∈ ms, m.Good)
    (s : StandsOn I d w fun θ => r θ + (ms.map fun m => m.summand.total m.operands θ).sum) :
    Goes (moveAll.V ms) d w fun _ d' w' => ∃ D : Drawn, Sourced D d d' ∧ (lucky → D.Shows keys a) ∧ StandsOn I d' w' r := by
  have := Φ.move (r := fun θ => r θ + d.owed θ) (ss := ms.map (·.summand)) (y := fun n => ms[n]?.elim 0 (·.operands)) keys a
    (forall_mem_map.2 fun m k => (h m k).veils) (same_rider s.2.2 fun θ => by
      rw [add_right_comm]; congr 2; exact ext_getElem (by simp) fun i lt _ => by simp [length_map _ ▸ lt])
  unfold moveAll.V age.V newDraw.V; dsimp only
  refine .bind (.lift (Walk.mono this fun _ w q => .bind (.lift (Walk.mono q ?_))))
  rintro x w ⟨D, left, luck, s'⟩
  refine .bind (.bind (.liftPure (.pure (.bind (.modifyGet ?_))))); dsimp only
  rw [forall₂_map_left_iff] at left
  let tot (l : List (Move.V × Reduced.V)) θ := (l.map fun q => q.1.summand.rest q.2 q.1.operands θ).sum
  refine .bind (.forIn (fun done made d' w => Descent.V.Like { d with sources := d.sources + 1 } d' ∧ (∀ q ∈ made, MadeAt D d.sources q) ∧
    StandsOn I d' w fun θ => r θ + tot (ms.zip x.left) θ - tot done θ) ⟨.refl, nofun, { s.1 with }, { s.2.1 with }, same_rider s' fun θ => ?_⟩ ?_ ?_)
  · beta_reduce; rw [add_right_comm, show tot [] θ = 0 from rfl, sub_zero]; refine congrArg (fun l : List F => r θ + l.sum + d.owed θ) ?_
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
      have plain : Unmasked [{ m.cut[k] with copy := 0 }] := by simpa [Unmasked] using g.bare _ (getElem_mem lt)
      dsimp only; refine .ite (fun new => .bind (Φ.make (makes_sized plain.fitted) s
        fun b w ⟨good, ax, kind, _, _, sized, _, _, tag⟩ s => .pure ?_)) fun c => .pure ⟨rfl, s, old, rel_append ws (.cons (fin old (by simpa using c) rfl hu) .nil)⟩
      rw [plain.bare] at ax; rw [← sized] at plain; have val θ := val_known (θ := θ) plain kind
      refine (fun old => ⟨rfl, s, old, rel_append ws (.cons (fin old (by simp [lookup_append]) rfl hu) .nil)⟩)
        (forall_mem_append.2 ⟨old, forall_mem_singleton.2 (.again old ⟨⟨good.marked kind fun _ l n z _ j c => ?_, _, kind⟩, by simp [ax, sizes], rfl, ⟨rfl, plain, tag⟩, u', hu, fun θ j c => ?_⟩)⟩)
      · cases ax ▸ z; simpa only [Reduced.eq.V, getElem!_def, hW, hp] using lv.eq k _ hz (by simpa using l) j (sz ▸ c)
      rw [← eq j c, Reduced.eq.V, getElem!_def, hW]; simpa only [atom_val_eq] using congrFun (val θ) [j]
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
      refine .bind (Φ.make (makes_known (by simp [Unmasked])) s fun b w ⟨gb, ax, _, _, _, _, val⟩ s => (adds_addTerms Φ (forall_mem_singleton.2 ?_) _ _ _
        (s.congr fun θ => congrArg _ ?_)).then fun _ _ _ q => .pure ⟨rfl, q⟩)
      · refine (goods_append.2 ⟨good.goods, goods_iff.2 (forall_mem_cons.2 ⟨⟨gb, by rw [ax], by simp [Unmasked]⟩, fun f k => ?_⟩)⟩).sub good.coef fun _ => id
        obtain ⟨v, c, q⟩ := forall₂_right_mem ws k
        exact ⟨q.2.1, by rw [q.1, q.2.2.1]; rfl, by simpa [q.1, Unmasked] using g.bare v (mem_filter.1 c).1⟩
      · dsimp only; rw [owed_cons, owed_nil, add_zero, val_weighed (g.nodup.sublist sub) (fun v k => ?_) fun v k => .inr ?_, ← sumOn_smul]
        · refine sumOn_congr' fun ξ i _ => ?_
          rw [← (p.map _).prod_eq, ← weighs_prod (θ := θ) ws fun v k => i v (p.subset k)]; simp [prodVal_eq, val, mul_assoc]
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
    refine .modifyGet ⟨D, ⟨_, ⟨_, _, _, _, rfl⟩, rfl, rfl, forall_mem_map.2 fun q k => ?_⟩, luck, ⟨{ s.1 with vectors := fun v k => ?_ }, { s.2.1 with }, same_rider s.2.2 (by simp [Descent.V.owed])⟩⟩
    · obtain ⟨-, a, b, c, e⟩ := old q k; exact ⟨c.1, fun n z => by cases a.symm.trans z; exact b ▸ e⟩
    · rw [← Array.mem_toList_iff, Array.toList_appendList, mem_append, Array.mem_toList_iff] at k
      exact k.elim (s.1.vectors v) fun k => let ⟨q, k, e⟩ := mem_map.1 k; e ▸ (old q k).1
end Readable.Direct
