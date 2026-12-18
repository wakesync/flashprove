-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A sum through a link, by side, chunk and group. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Direct.TensorTerms
import Direct.CopiesDeferMath
import Direct.Luck
noncomputable section
namespace Readable.Direct.Defer
open List TermOf
variable [Setting] {A B : Axes} {ξ : Place}
macro "amongst" : tactic => `(tactic| (intro v; simp +contextual only [mem_append, mem_cons, or_imp, true_or, or_true, implies_true, and_self]))
macro "once_by " h:term : tactic => `(tactic| exact nodup_iff_count_le_one.2 fun v => by
  (have := nodup_iff_count_le_one.1 $h v; simp only [count_append, count_cons] at this ⊢; omega))
theorem flat_sizes (h : sizes A = sizes B) : flat.V A = flat.V B := by funext l; simp only [flat.V, h]
theorem flat_map (more) : flat.V A (A.map ξ ++ more) = index A ξ := by
  have (k : ℕ) : ((A.map ξ ++ more).zip (sizes A)).foldl (fun high d => d.2 * high + d.1) k = volume A * k + index A ξ := by
    induction A generalizing k with
    | nil => simp [sizes]
    | cons a A ih => exact (ih _).trans (by simp only [index, volume_cons]; ring)
  simpa [flat.V, digits.V] using this 0
theorem flat_map' : flat.V A (A.map ξ) = index A ξ := by simpa using flat_map (A := A) []
def graph {β} (A : Axes) (ξ : Axis → β) : List (Axis × β) := A.map fun v => (v, ξ v)
omit [Setting] in
theorem zip_map_append {β} {ξ : Axis → β} (more) : A.zip (A.map ξ ++ more) = graph A ξ := by induction A <;> simp_all [graph]
omit [Setting] in
theorem lookup_graph {β} {ξ : Axis → β} (v) : (graph A ξ).lookup v = if v ∈ A then some (ξ v) else none := by
  induction A with
  | nil => rfl
  | cons a A ih => by_cases e : v = a <;> simp_all [graph, lookup_cons, beq_false_of_ne]
omit [Setting] in
theorem exists_names (n : A.Nodup) (h : sizes B = sizes A) : ∃ σ : Axis → Axis, B = A.map σ ∧ ∀ v, (σ v).size = v.size := by
  have l : A.length = B.length := by simpa [sizes] using congrArg length h.symm
  obtain ⟨σ, rfl⟩ : ∃ σ, B = A.map σ := ⟨fun v => B[A.idxOf v]!, ext_getElem (by simp [l]) fun i a b => by
    simp [n.idxOf_getElem, a]⟩
  refine ⟨fun v => if v ∈ A then σ v else v, map_congr_left fun v m => (if_pos m).symm, fun v => ?_⟩
  dsimp only; split; exacts [map_inj_left.1 (map_map.symm.trans h) v ‹_›, rfl]
omit [Setting] in
theorem named_eq {σ : Axis → Axis} (s : B ⊆ A) : B.filterMap (fun v => (A.zip (A.map σ)).lookup v) = B.map σ := by
  rw [← append_nil (A.map σ), zip_map_append, ← filterMap_eq_map]
  exact filterMap_congr fun v m => by simp [lookup_graph, s m]
omit [Setting] in
private theorem digits_lt {n m a b : ℕ} (ha : a < m) (hb : b < n) : n * a + b < m * n := by nlinarith
theorem flat_in {l} (h : InBox l (sizes A)) : flat.V A l < volume A := by
  induction A generalizing l with
  | nil => simp [flat_nil]
  | cons a A ih => cases h with | cons x h => exact flat_cons (by simpa [sizes] using h.length_eq.ge) ▸ digits_lt x (ih h)
theorem overAll_pick {l} (h : InBox l (sizes A)) (f : Values) : overAll (sizes A) (fun r => (if flat.V A l = flat.V A r then 1 else 0) * f r) = f l := by
  induction A generalizing l f with
  | nil => cases h; simp [sizes]
  | cons a A ih =>
    cases h with | @cons x _ l _ lt h =>
    have len {l} (h : InBox l (sizes A)) : A.length ≤ l.length := by simpa [sizes] using h.length_eq.ge
    refine (Finset.sum_congr rfl (g := fun j => if x = j then f (j :: l) else 0) fun j _ => ?_).trans (by simp [lt])
    rw [← ih h fun r => if x = j then f (j :: r) else 0]
    exact overAll_congr fun r k => by simp [flat_cons (len h), flat_cons (len k), KL.digit_eq (flat_in h) (flat_in k), ← ite_and]
theorem overAll_row {l n j} (h : InBox l (sizes A)) (lt : j < n) {w : F} {f : List ℕ → ℕ → F} : overAll (sizes A) (fun r => ∑ k ∈ .range n,
    (if n * flat.V A l + j = n * flat.V A r + k then 1 else 0) * w * f r k) = w * f l j := by
  rw [← overAll_pick h fun r => w * f r j]
  refine overAll_congr fun r _ => (Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 lt) fun k m ne => ?_).trans ?_
  · simp [KL.digit_eq lt (Finset.mem_range.1 m), ne.symm]
  simp only [KL.digit_eq lt lt, and_true, mul_assoc]
/-- The sum over the kept variables, as one over side, chunk and group. With b the table has the sum over a side's cards. -/
theorem through {card : Axis} {runs chunk inChunk up upper lower rows beside : Axes} {n g groups : ℕ} {T R : Values} {N M S : Place → F}
    {rest : List (Axis × ℕ) → F} (off : ℕ → ℕ → ℕ → ℕ) (β num : ℕ → ℕ) {b : Bool} {k w : F} (L : ℕ → Prop)
    (once : (card :: runs ++ chunk ++ inChunk ++ (up ++ lower)).Nodup)
    (p : ∀ a ∈ card :: runs ++ chunk ++ inChunk ++ (up ++ lower), 0 < a.size) (cards : card.size = 2 * n)
    (same : ∀ c < volume chunk, num c < volume runs ∧ (L c → w = 1))
    (live : upper ⊆ up ∧ volume upper = volume up ∧ ∀ ξ, InRange ξ → index upper ξ = index up ξ)
    (cut : sizes inChunk = sizes upper ++ [groups]) (low : volume lower = g * groups) (head : sizes (rows.take b.toNat) = [2].take b.toNat)
    (hT : rows.drop b.toNat ⊆ chunk ++ upper ∧ ∀ ξ, InRange ξ → T (([card].take b.toNat ++ rows.drop b.toNat).map ξ ++ [index lower ξ]) = N ξ)
    (hR : beside ⊆ inChunk ∧ ∀ ξ, InRange ξ → R (beside.map ξ ++ [index runs ξ]) = M ξ)
    (hS : (b → ReadsOnly S (· ≠ card)) ∧ ∀ ξ, InRange ξ → rest (graph (card :: chunk ++ upper ++ inChunk) ξ) = (if b then 1 else k) * S ξ) :
    let idx (i : List ℕ) := (chunk ++ upper).zip i.tail ++ inChunk.zip (i.drop (chunk.length + 1))
    let at' (A : Axes) (i : List ℕ) := A.filterMap fun v => (idx i).lookup v
    let row (i : List ℕ) := groups * flat.V rows (i.take b.toNat ++ at' (rows.drop b.toNat) i) + i.getLast!
    let table (r : List ℕ) := if b then ∑ c ∈ .range n, k * w * T ((n * r[0]! + c) :: r.tail) else T r
    (∀ i, InBox i (2 :: sizes (chunk ++ inChunk)) → i[0]! < 2 ∧ flat.V chunk i.tail < volume chunk ∧
      flat.V inChunk (at' inChunk i) < volume inChunk ∧ row i < volume rows * groups) ∧
    overAll (2 :: sizes (chunk ++ inChunk)) (fun i => ind (L (flat.V chunk i.tail)) * ((if b then 1 else w) *
      R (at' beside i ++ [num (flat.V chunk i.tail)]) * (∑ c ∈ .range (if b then 1 else n), rest ((card, n * i[0]! + c) :: idx i)) *
      overAll (sizes rows) fun r => ∑ group ∈ .range groups, (if row i = groups * flat.V rows r + group then (1 : F) else 0) * w *
        table (r ++ [g * group + β (off i[0]! (flat.V chunk i.tail) (flat.V inChunk (at' inChunk i))) % g]))) =
    sumOn (card :: runs ++ chunk ++ inChunk ++ (up ++ lower)) (fun ξ => (if index runs ξ = num (index chunk ξ) ∧ index (up ++ lower) ξ =
      g * index inChunk ξ + β (off (ξ card / n) (index chunk ξ) (index inChunk ξ)) % g then 1 else 0) *
      (ind (L (index chunk ξ)) * k * (N ξ * M ξ * S ξ))) 0 := by
  intro idx at' row table
  obtain ⟨W, l, rfl, hW, l'⟩ := map_eq_append_iff.1 cut
  obtain ⟨grp, rfl, rfl⟩ := map_eq_singleton_iff.1 l'
  have pos {A : Axes} (s : A ⊆ card :: runs ++ chunk ++ (W ++ [grp]) ++ (up ++ lower)) := fun v (m : v ∈ A) => p v (s m)
  have g0 : 0 < g := Nat.pos_of_mul_pos_right (low ▸ volume_pos (pos (by amongst)))
  have sub : chunk ++ upper ++ (W ++ [grp]) ⊆ runs ++ chunk ++ (W ++ [grp]) ++ (up ++ lower) := fun v => by
    have := @live.1 v; simp only [mem_append]; tauto
  have room (y) (hy : y < volume (W ++ [grp])) d (hd : d < g) : g * y + d < volume (up ++ lower) := by
    have : volume (up ++ lower) = g * volume (W ++ [grp]) := by
      simp only [volume_append, volume_cons, volume_nil, low, ← live.2.1, volume_of_sizes hW]; ring
    nlinarith
  have key ξ (r : InRange ξ) d (hd : d < g) (e : index (up ++ lower) ξ = g * index (W ++ [grp]) ξ + d) s :
      let i := s :: (chunk ++ (W ++ [grp])).map ξ; index lower ξ = g * ξ grp + d ∧ idx i = graph (chunk ++ upper ++ (W ++ [grp])) ξ ∧
      at' beside i = beside.map ξ ∧ flat.V chunk i.tail = index chunk ξ ∧ flat.V (W ++ [grp]) (at' (W ++ [grp]) i) = index (W ++ [grp]) ξ ∧
      at' (rows.drop b.toNat) i = (rows.drop b.toNat).map ξ ∧ i.getLast! = ξ grp := by
    intro i
    have := r grp (p _ (by simp))
    rw [index_append, index_append, index_one, volume_cons, volume_nil, mul_one, mul_add, ← mul_assoc, ← low, add_assoc,
      KL.digit_eq (index_lt r (volume_pos (pos (by amongst)))) (by rw [low]; nlinarith), ← live.2.2 ξ r] at e
    have u := map_eq_of_index r (pos (by amongst)) hW e.1.symm
    have x : idx i = graph (chunk ++ upper ++ (W ++ [grp])) ξ := by
      have := zip_map_append (A := chunk ++ upper) (ξ := ξ) [ξ grp]; have := zip_map_append (A := W ++ [grp]) (ξ := ξ) []
      clear hT hS head; simp_all [idx, i, graph]
    have a {A : Axes} (s : A ⊆ chunk ++ upper ++ (W ++ [grp])) : at' A i = A.map ξ := by
      simp only [at', x, lookup_graph, ← filterMap_eq_map]; exact filterMap_congr fun v m => if_pos (s m)
    exact ⟨e.2, x, a (Subset.trans hR.1 (by amongst)), by rw [← flat_map ((W ++ [grp]).map ξ), ← map_append]; rfl,
      by rw [a (subset_append_right ..), flat_map'], a (Subset.trans hT.1 (subset_append_left ..)), by simp [i, getLast?_cons]⟩
  have box i (hi : InBox i (2 :: sizes (chunk ++ (W ++ [grp])))) : i[0]! < 2 ∧ flat.V chunk i.tail < volume chunk ∧
      flat.V (W ++ [grp]) (at' (W ++ [grp]) i) < volume (W ++ [grp]) ∧ InBox (i.take b.toNat ++ at' (rows.drop b.toNat) i) (sizes rows) ∧
      i.getLast! < grp.size := by
    cases hi with | cons hs hi =>
    obtain ⟨η, r, rfl⟩ := exists_place (by once_by once) hi
    obtain ⟨ξ, x, u, e⟩ := exists_index (by once_by once) r (room _ (index_lt r (volume_pos (pos (by amongst)))) 0 g0)
    have z v (m : v ∈ chunk ++ (W ++ [grp])) : η v = ξ v := (u v fun k => (nodup_append.1 (by once_by once)).2.2 v m v k rfl).symm
    rw [index_congr fun v m => z v (mem_append_right _ m)] at e
    obtain ⟨-, -, -, a, c, d, f⟩ := key ξ x 0 g0 e _
    rw [map_congr_left z, a, c, d, f, show sizes rows = _ from (congrArg _ (take_append_drop b.toNat rows)).symm.trans map_append]
    refine ⟨hs, index_lt x (volume_pos (pos (by amongst))), index_lt x (volume_pos (pos (by amongst))), rel_append ?_
      (below x fun v m => p v (.tail _ (sub (mem_append_left _ (hT.1 m))))), x grp (p _ (by simp))⟩
    rw [show map _ _ = _ from head]; cases b; exacts [.nil, .cons hs .nil]
  refine ⟨fun i hi => have := box i hi; ⟨this.1, this.2.1, this.2.2.1, digits_lt (flat_in this.2.2.2.1) this.2.2.2.2⟩, ?_⟩
  rw [sum_linked once p cards (fun c h => (same c h).1) (fun s c y => g * y + β (off s c y) % g) (fun _ _ y hy => room y hy _ (Nat.mod_lt _ g0)) _
    (fun s c l => let i := s :: l; ind (L (flat.V chunk i.tail)) * (R (at' beside i ++ [num (flat.V chunk i.tail)]) *
      rest ((card, n * s + if b then 0 else c) :: idx i) * ((if b then k else 1) * T ([n * s + c].take b.toNat ++ at' (rows.drop b.toNat) i ++
      [g * i.getLast! + β (off s (flat.V chunk i.tail) (flat.V (W ++ [grp]) (at' (W ++ [grp]) i))) % g]))))
    fun s hs c hc ξ r e₀ e₁ e₂ => ?_]
  · refine overAll_congr fun i hi => ?_
    obtain ⟨-, lt, -, x, y⟩ := box i hi
    rw [overAll_row x y]
    cases hi; dsimp only [head!_cons, tail_cons] at lt ⊢
    by_cases z : L (flat.V chunk ‹List ℕ›); swap; · simp only [ind_neg z, zero_mul, Finset.sum_const_zero]
    obtain rfl := (same _ lt).2 z
    cases b <;> simp [table, Finset.mul_sum, Finset.sum_mul]
  obtain ⟨a, x, c', d, e, f, y⟩ := key ξ r _ (Nat.mod_lt _ g0) e₂ s
  simp only [x, c', d, e, f, y, ← hT.2 ξ r, ← hR.2 ξ r, ← e₁, a]
  cases b
  · have := hS.2 ξ r; simp only [cons_append, graph, map_cons, e₀] at this; simp [graph] at this ⊢; rw [this]; ring
  have := hS.2 _ (r.update (v := card) (i := n * s) (by rw [cards]; nlinarith))
  rw [(hS.1 rfl).update (by simp), cons_append, cons_append, graph, map_cons, Function.update_self, map_congr_left (g := fun v => (v, ξ v)) fun v m => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem (sub m) (nodup_cons.1 once).1)]] at this
  simp [graph, e₀] at this ⊢; rw [this]; ring
end Readable.Direct.Defer
