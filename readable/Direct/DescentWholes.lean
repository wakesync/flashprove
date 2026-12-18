-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Whole tensors under the ring's weights. -/
import Direct.DescentTerms
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List TermOf
variable [Setting] {θ : Tabs F} {A : Axes} {η ξ : Axis → ℕ} {f : (Axis → ℕ) → F} {G : List Axes}
local notation "c" => Setting.parameters.cards
theorem flat_lt' (h : ∀ v ∈ A, η v < v.size) : flat.V A (A.map η) < volume A := by simpa using flat_lt h []
theorem flat_inj (h : ∀ v ∈ A, η v < v.size) (g : ∀ v ∈ A, ξ v < v.size) (e : flat.V A (A.map η) = flat.V A (A.map ξ)) : ∀ v ∈ A, η v = ξ v := by
  induction A with
  | nil => nofun
  | cons v A ih =>
    rw [forall_mem_cons] at h g ⊢; rw [map_cons, map_cons, flat_cons (by simp), flat_cons (by simp)] at e
    have a := flat_lt' h.2; have b := flat_lt' g.2
    have k := congrArg (· % volume A) e; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at k
    exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < volume A) (by omega), ih h.2 g.2 k⟩
theorem spelled_at (n : G.flatten.Nodup) (h : ReadsOnly f (· ∈ G.flatten)) (r : ∀ v ∈ G.flatten, η v < v.size) :
    spelled f G (G.map fun A => flat.V A (A.map η)) = f η := by
  rw [spelled, sumOn_congr' (g := fun ξ => if ∀ v ∈ G.flatten, ξ v = η v then f ξ else 0) fun ξ a _ => if_congr ?_ rfl rfl, sumOn_single n η r]
  · exact h _ _ fun v m => if_pos m
  rw [map_inj_left]
  exact ⟨fun e v m => let ⟨A, x, y⟩ := mem_flatten.1 m; flat_inj (fun v k => a v (mem_flatten.2 ⟨A, x, k⟩)) (fun v k => r v (mem_flatten.2 ⟨A, x, k⟩)) (e A x) v y,
    fun e A x => congrArg _ (map_congr_left fun v k => e v (mem_flatten.2 ⟨A, x, k⟩))⟩
theorem spelled_cases (n : G.flatten.Nodup) (h : ReadsOnly f (· ∈ G.flatten)) (pos : ∀ v ∈ G.flatten, 0 < v.size) (l) :
    spelled f G l = 0 ∨ ∃ η, InRange η ∧ spelled f G l = f η := by
  by_cases e : ∃ η, InRange η ∧ G.map (fun A => flat.V A (A.map η)) = l
  · obtain ⟨η, r, rfl⟩ := e; exact .inr ⟨η, r, spelled_at n h fun v m => r v (pos v m)⟩
  · exact .inl ((sumOn_congr .zero fun ξ r _ => if_neg fun k => e ⟨ξ, r, k⟩).trans sumOn_zero)
abbrev WholeCut := Axes × (Axes × Axes) × Bool
def cutWhole (a : Atom.V × ℕ) (x : WholeCut) : Readable.Whole :=
  ⟨ceilDiv (volume x.1) (if x.2.2 then 1024 else 1), if x.2.2 then 1024 else volume x.2.1.1, volume x.2.1.2, a.2, a.1.reach⟩
structure Cuts (a : Atom.V) (x : WholeCut) : Prop where
  (good : a.Good) (card : volume (a.axes.take 1) = c) (short : x.2.2 → x.2.1.1 = [])
  perm : [a.axes.take 1, Readable.bare x.1, Readable.bare x.2.1.1, Readable.bare x.2.1.2].flatten ~ a.axes
  (sub : ∀ A ∈ [x.1, x.2.1.1, x.2.1.2], A ⊆ Atom.sized.V a) (plural : ∀ v ∈ Atom.sized.V a, 1 < v.size ∨ v.masks = [])
variable {a : Atom.V} {x : WholeCut} {n : ℕ}
theorem Cuts.bounds (h : Cuts a x) (r : InRange η) : ∀ A ∈ [a.axes.take 1, Readable.bare x.1, Readable.bare x.2.1.1, Readable.bare x.2.1.2], flat.V A (A.map η) < volume A :=
  fun A m => flat_lt' fun v k => r v (h.good.fine.axes v (h.perm.subset (mem_flatten.2 ⟨A, m, k⟩))).1
theorem Cuts.first (h : Cuts a x) : Unmasked (a.axes.take 1) := fun v m => (h.good.fine.axes v (mem_of_mem_take m)).2
theorem Cuts.lists (h : Cuts a x) (p : F → Prop) (z : p 0) : (∀ η, InRange η → p (a.val θ (a.axes.map η))) ↔
    ∀ l, InBox l [c, (cutWhole (a, n) x).runs, (cutWhole (a, n) x).rows, (cutWhole (a, n) x).columns] → p (wholeEntries ((a, n), x) θ l) := by
  have nd := h.perm.nodup_iff.2 h.good.fine.nodup
  have reads : ReadsOnly (fun η => a.val θ (a.axes.map η)) (· ∈ _) := fun _ _ e => congrArg _ (map_congr_left fun v m => e v (h.perm.symm.subset m))
  have pos v m := (h.good.fine.axes v (h.perm.subset m)).1
  refine ⟨fun k l _ => (spelled_cases nd reads pos _).elim (fun e => (congrArg p e).mpr z) fun ⟨η, r, e⟩ => (congrArg p e).mpr (k η r), fun k η r => ?_⟩
  have b := h.bounds r; simp only [forall_mem_cons, h.card, volume_bare] at b
  rw [← spelled_at nd reads fun v m => r v (pos v m)]
  obtain ⟨H, ⟨L, K⟩, _ | _⟩ := x
  · exact k _ (by simpa [InBox, cutWhole, ceilDiv] using b)
  · obtain rfl : L = [] := h.short rfl
    simpa [wholeEntries, show Readable.bare [] = [] from rfl, flat_nil, Nat.div_add_mod] using k [_, flat.V (Readable.bare H) ((Readable.bare H).map η) / 1024, flat.V (Readable.bare H) ((Readable.bare H).map η) % 1024, _]
      (.cons b.1 (.cons (by have := b.2.1; simp only [cutWhole, ceilDiv, if_true] at *; omega) (.cons (Nat.mod_lt _ (by simp [cutWhole])) (.cons b.2.2.2.1 .nil))))
open Finset in
theorem Cuts.term (h : Cuts a x) (u₀ u₁ u₂ u₃ : ℕ → F) {ws : List Atom.V} (k : Forall₂ (fun q (y : Atom.V) =>
      y.Good ∧ y.axes = Readable.bare q.1 ∧ ∀ θ η, Alive q.1 η → y.val θ ((Readable.bare q.1).map η) = q.2 (flat.V (Readable.bare q.1) ((Readable.bare q.1).map η)))
    [(a.axes.take 1, u₀), (x.1, if x.2.2 then fun row => ∑ run ∈ range (ceilDiv (volume x.1) 1024), ∑ i ∈ range 1024,
      (if row = 1024 * run + i then 1 else 0) * u₁ run * u₂ i else u₁), (x.2.1.1, fun i => if x.2.2 then 1 else u₂ i), (x.2.1.2, u₃)] ws) :
    val θ [] ⟨1, (a :: ws).map fun y => (y, y.axes)⟩ 0 = ∑ card ∈ range c, ∑ run ∈ range (cutWhole (a, n) x).runs, ∑ row ∈ range (cutWhole (a, n) x).rows,
      ∑ column ∈ range (cutWhole (a, n) x).columns, u₀ card * u₁ run * u₂ row * u₃ column * wholeEntries ((a, n), x) θ [card, run, row, column] := by
  obtain _ | ⟨⟨-, a₀, k₀⟩, _ | ⟨⟨-, a₁, k₁⟩, _ | ⟨⟨-, a₂, k₂⟩, _ | ⟨⟨-, a₃, k₃⟩, ⟨⟩⟩⟩⟩⟩ := k
  rw [h.first.bare] at a₀ k₀
  simp only [wholeEntries, spelled, ← sumOn_smul, ← sumOn_sum]
  rw [val_eq_sumOn .zero ((h.perm.nodup_iff.2 h.good.fine.nodup).filter _) fun v _ => ?_]
  · refine sumOn_congr .zero fun η r _ => ?_
    have b := h.bounds r; simp only [List.forall_mem_cons, h.card, volume_bare] at b
    by_cases live : Alive (Atom.sized.V a) η; swap
    · simp [prodVal_eq, dead_val h.good (mt (alive_many h.plural).1 live)]
    have sub := h.sub; simp only [List.forall_mem_cons] at sub
    simp only [prodVal_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, a₀, a₁, a₂, a₃, 
      k₀ θ η h.first.alive, k₁ θ η (live.sub sub.1), k₂ θ η (live.sub sub.2.1), k₃ θ η (live.sub sub.2.2.1)]
    generalize a.val θ _ = y
    obtain ⟨H, ⟨L, K⟩, _ | _⟩ := x
    · simp [cutWhole, ceilDiv, ite_and, b, -map_take]; ring
    · obtain rfl : L = [] := h.short rfl
      simp [cutWhole, ite_and, b, show Readable.bare [] = [] from rfl, flat_nil, mul_sum, sum_mul, -map_take]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr .rfl (by ring) rfl
  · have := h.perm.mem_iff (a := v)
    simp only [mem_varsV, List.map_cons, List.map_nil, exists_mem_cons_iff, a₀, a₁, a₂, a₃, ← this]; simp
theorem goes_batchInWholes [Walk] {I I' lucky lucky' d w r} (Φ : Floor I lucky) (Φ' : Floor I' lucky') {wholes cuts} (h : ∀ a ∈ wholes, a.1.Good)
    (ring : ∀ ys y, Tested wholes ys y → Rings I I' ys y) (takes : Taking I' d) (s : StandsOn I d w r) :
    Goes (batchInWholes.V wholes cuts) d w fun _ d' w' => d.Like d' ∧ StandsOn I' d' w' r := by
  unfold batchInWholes.V; refine .bind (.liftPure (.bind (.require fun e => ?_))); extract_lets parts
  obtain ⟨len, ne, card⟩ := of_decide_eq_true e
  have cut : Forall₂ (Cuts ·.1) wholes parts := forall₂_iff_get.2 ⟨by simp [parts], fun i p q => by
    have g := h _ (getElem_mem p)
    obtain ⟨one, plural⟩ := of_decide_eq_true (all_eq_true.1 card _ (getElem_mem p))
    simp only [parts, get_eq_getElem, getElem_mapIdx, splitAt_eq]
    refine ⟨g, (congrArg prod one).trans (mul_one _), fun z => by simp [beq_iff_eq.1 z], ?_, ?_, fun v m => of_decide_eq_true (all_eq_true.1 plural v m)⟩
    · simp only [flatten_cons, flatten_nil, append_nil, bare_append, append_assoc]
      refine (((perm_append_comm_assoc ..).append_left _).append_left _).trans (.of_eq ?_)
      simp only [← bare_append, take_append_drop]; rw [Readable.bare, map_tail, ← Readable.bare, g.fine.bare, ← drop_one, take_append_drop]
    · simp only [forall_mem_cons, append_subset]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, nofun⟩ <;> exact fun _ m => by grind [mem_of_mem_take, mem_of_mem_drop, mem_of_mem_tail]⟩
  clear_value parts
  have each := forall₂_iff_get.1 cut; simp only [get_eq_getElem] at each
  refine .bind (.lift (Walk.mono (ring (wholes.zipWith cutWhole parts) _ ⟨?_, ?_, ?_, fun i a y p q θ => ?_⟩ w _ s.2.2) fun _ w k =>
    .bind (.lift (Walk.mono k fun x w ⟨l, s'⟩ => ?_))))
  iterate 2 exact ext_getElem (by simp [each.1]) fun _ _ _ => by simp [cutWhole]
  · rintro rfl; exact ne (length_eq_zero_iff.1 len)
  · obtain ⟨p', rfl⟩ := List.getElem?_eq_some_iff.1 p; obtain ⟨q', rfl⟩ := List.getElem?_eq_some_iff.1 q
    rw [getElem?_eq_getElem (by simpa using q'), getElem_zip, getElem_zipWith]; exact (each.2 i p' (each.1 ▸ p')).lists
  refine (Adds.forIn (fun q θ => ∑ card ∈ Finset.range c, ∑ run ∈ .range (cutWhole q.1 q.2.1).runs, ∑ row ∈ .range (cutWhole q.1 q.2.1).rows,
      ∑ column ∈ .range (cutWhole q.1 q.2.1).columns, x.1 card * q.2.2 run * x.2.2.1 [row] * x.2.2.2 [column] * wholeEntries (q.1, q.2.1) θ [card, run, row, column])
    (fun q m d w r s => ?_) d w r ⟨s.1, takes, same_rider s' fun θ => (add_right_comm ..).trans ?_⟩).then fun _ _ _ q => .pure q
  · have k : Cuts q.1.1 q.2.1 := by obtain ⟨i, p, rfl⟩ := getElem_of_mem m; simp only [getElem_zip]; exact each.2 i (lt_length_left_of_zip p) (each.1 ▸ lt_length_left_of_zip p)
    refine (Goes.mapM_each (fun d' w => d' = d ∧ StandsOn I' d' w _) _ ⟨rfl, s⟩ fun y m _ _ ⟨e, s⟩ => Φ'.make (makes_sized
      ((mem_cons.1 (mem_map_of_mem (f := Prod.fst) m)).elim (· ▸ k.first.fitted) fun m => k.good.fine.masks.sub (k.sub _ m))) s
      fun z _ ⟨g, ax, kind, _, _, sized, _⟩ s => ⟨(⟨g, ax, fun θ η on => by rw [← ax, live_val g (sized ▸ on), kind, ax, flat.V, sizes_bare]; rfl⟩ :
        z.Good ∧ z.axes = Readable.bare y.1 ∧ ∀ θ η, Alive y.1 η → z.val θ ((Readable.bare y.1).map η) = y.2 (flat.V (Readable.bare y.1) ((Readable.bare y.1).map η))), e, s⟩).then ?_
    rintro ws _ w ⟨all, rfl, u⟩
    refine (adds_addTerms Φ' (forall_mem_singleton.2 (goods_iff.2 (forall_mem_map.2 fun y m => ?_))) _ _ _ (u.congr fun θ => congrArg _ ?_)).then
      fun _ _ _ q => .pure ⟨rfl, q⟩
    · have g : y.Good := (mem_cons.1 m).elim (· ▸ k.good) fun m => let ⟨_, _, q⟩ := forall₂_right_mem all m; q.1
      exact ⟨g, rfl, fun v u => (g.fine.axes v u).2⟩
    · exact (k.term _ _ (x.2.2.1 [·]) (x.2.2.2 [·]) all).symm.trans (by simp)
  · rw [length_zipWith] at l; unfold ringTerm; beta_reduce; congr 3
    refine ext_getElem (by simp; omega) fun i p q => ?_
    simp only [length_mapIdx, length_zipWith] at p
    simp only [getElem_mapIdx, getElem_map, getElem_zip, getElem_zipWith, getElem?_eq_getElem (length_zip ▸ p), Option.elim_some, getElem!_pos x.2.1 i (l ▸ p)]
end Readable.Direct
