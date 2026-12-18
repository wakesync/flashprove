-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The parts of a deferred term. -/
import Modular.Twins.Defer
import Modular.TensorTerms
import Modular.CopiesDeferMath
import Modular.Luck
import Direct.CopiesDeferParts
noncomputable section
namespace Readable.Direct.Mod.Defer
open List TermOf
variable [Setting] {A B kept : Axes} {ξ : Place} {fs : List FactorV} {θ : Tabs F}
theorem flat_sizes (h : sizes A = sizes B) : flat.V A = flat.V B := by funext l; simp only [flat.V, h]
theorem flat_map (more) : flat.V A (A.map ξ ++ more) = index A ξ := by
  have (k : ℕ) : ((A.map ξ ++ more).zip (sizes A)).foldl (fun high d => d.2 * high + d.1) k = volume A * k + index A ξ := by
    induction A generalizing k with
    | nil => simp [sizes]
    | cons a A ih => exact (ih _).trans (by simp only [index, volume_cons]; ring)
  simpa [flat.V, digits.V] using this 0
theorem flat_map' : flat.V A (A.map ξ) = index A ξ := by simpa using flat_map (A := A) []
def graph {β} (A : Axes) (ξ : Axis → β) : List (Axis × β) := A.map fun v => (v, ξ v)
theorem zip_map_append {β} {ξ : Axis → β} (more) : A.zip (A.map ξ ++ more) = graph A ξ := by induction A <;> simp_all [graph]
theorem lookup_graph {β} {ξ : Axis → β} (v) : (graph A ξ).lookup v = if v ∈ A then some (ξ v) else none := by
  induction A with
  | nil => rfl
  | cons a A ih => by_cases e : v = a <;> simp_all [graph, lookup_cons, beq_false_of_ne]
theorem exists_names (n : A.Nodup) (h : sizes B = sizes A) : ∃ σ, B = A.map σ ∧ (∀ v ∈ A, (σ v).size = v.size) ∧
    ∀ C ⊆ A, C.filterMap (fun v => (A.zip B).lookup v) = C.map σ := by
  have l : A.length = B.length := by simpa [sizes] using congrArg length h.symm
  obtain ⟨σ, rfl⟩ : ∃ σ, B = A.map σ := ⟨fun v => B[A.idxOf v]!, ext_getElem (by simp [l]) fun i a b => by
    simp [n.idxOf_getElem, a]⟩
  refine ⟨σ, rfl, by simpa [sizes] using h, fun C s => ?_⟩
  rw [← append_nil (map ..), zip_map_append, ← filterMap_eq_map]
  exact filterMap_congr fun v m => by simp [lookup_graph, s m]
theorem value_graph {c : ℚ} (h : Goods fs) (d : Dyad c) (k : AllShown fs) (r : InRange ξ) (le : A ⊆ kept)
    (ties : readBy.V (kept.removeAll A) fs = false) : value.V ⟨c, fs⟩ (graph A ξ) false = c * val θ kept ⟨1, fs⟩ ξ := by
  rw [value_eq (θ := θ) (η := ξ) (TermOf.Good.sub h d (Subset.refl _)) k, show assign ξ (graph A ξ) = ξ from funext fun v => by
    rw [assign, lookup_graph]; split <;> rfl, val_eq (free := kept), ← sumOn_smul,
    val_eq_sumOn r ((nodup_variablesOf.filter _).filter _) (A := (variablesOf.V fs).removeAll kept) fun v n => ?_]
  · simp [vars.V]
  simp only [readBy.V, meets, live, any_eq_false, mem_filter, removeAll] at ties
  have := (TermOf.Good.pos h v · |>.1)
  simp only [vars.V, graph, removeAll, mem_filter, map_map, Function.comp_def, map_id', elem_eq_mem] at this ⊢
  refine and_congr_right fun m => ⟨fun x y => by simp [le y] at x, fun x => ?_⟩
  have := this m; simpa [x, m, show 1 < v.size by omega] using ties v
theorem makes_productOn (h : Goods fs) (u : Unmasked kept) :
    Makes (productOn.V kept A fs) fun y => y = ⟨1, fs⟩ ∧ readBy.V (kept.removeAll A) fs = false := .bind .require fun _ e => by
  rw [under_eq fun v m => by obtain ⟨w, k, rfl⟩ := mem_map.1 m; have := u w (mem_filter.1 k).1; rwa [sizedBy_eq h this]]
  rw [again.V, if_pos (by exact masksOf_eq h)]; exact .pure ⟨rfl, by simpa using e⟩
theorem makes_joined (h : Goods fs) (k : AllShown fs) (u : Unmasked kept) (p : ∀ v ∈ kept, 0 < v.size) (n : (B ++ A).Nodup) (le : B ++ A ⊆ kept) :
    Makes (joined.V kept A B fs) fun y => (y.2 <+ B ∧ y.2 = B.filter (readBy.V [·] fs)) ∧ ∀ θ ξ, InRange ξ → y.1 (y.2.map ξ ++ [index A ξ]) = val θ kept ⟨1, fs⟩ ξ :=
  (makes_productOn h u).bind fun _ ⟨e, ties⟩ => .pure ⟨⟨filter_sublist, rfl⟩, fun θ ξ r => by
    have sub := Subset.trans ((filter_sublist (p := (readBy.V [·] fs)) (l := B)).append_right A).subset le
    have pA v (m : v ∈ A) := p v (sub (mem_append_right _ m))
    refine (clip_inside (rel_append (below r fun v m => p v (sub (mem_append_left _ m))) (.cons (index_lt r (volume_pos pA)) .nil))).trans ?_
    simp only [e, overAll_on (nodup_append.1 n).2.1 _ ξ, flat_map', getLast!_eq_getLast?_getD, getLast?_append, getLast?_singleton, zip_map_append]
    refine (sumOn_pick (nodup_append.1 n).2.1 r pA fun i => value.V _ (_ ++ A.zip i) false).trans ?_
    have := value_graph (θ := θ) (c := 1) h (by simp) k r sub ties
    simpa [← zip_map_append [], zip_append] using this⟩
theorem makes_further {n} {gs : List (List FactorV)} (h : ∀ g ∈ gs, g ⊆ fs) : Makes (further.V n gs) fun y => y.1 ⊆ fs ∧ ∀ g ∈ y.2, g ⊆ fs :=
  makes_choicesOf.bind fun _ _ => .pure (by
    have {p le} : ∀ x ∈ (gs.sortBy le).zipIdx.filter p, x.1 ⊆ fs := fun x m =>
      h _ (mem_sortBy.1 (mem_of_getElem? (mem_zipIdx_iff_getElem?.1 (mem_filter.1 m).1)))
    simp only [partition_eq_filter_filter]
    exact ⟨fun f m => let ⟨x, a, b⟩ := mem_flatMap.1 m; this x a b, forall_mem_map.2 this⟩)

theorem fold_digits {l ns} (h : InBox l ns) : let f l k := (zip l ns).foldl (fun high d => d.2 * high + d.1) k
    ∀ k, f l k < ns.prod * (k + 1) ∧ ∀ l' k', InBox l' ns → f l k = f l' k' → k = k' ∧ l = l' := by
  induction h with
  | nil => exact fun k => ⟨by simp, by rintro _ _ ⟨⟩ e; exact ⟨e, rfl⟩⟩
  | @cons a n _ _ lt _ ih =>
    refine fun k => ⟨(ih (n * k + a)).1.trans_le (by rw [prod_cons, mul_comm n (prod _), mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)), ?_⟩
    rintro _ k' (_ | ⟨lt', h'⟩) e
    obtain ⟨z, rfl⟩ := (ih _).2 _ _ h' e; obtain ⟨rfl, rfl⟩ := (KL.digit_eq lt lt').1 z; exact ⟨rfl, rfl⟩
/-- ρ numbers the places of a box. -/
def Counts (ρ : List ℕ → ℕ) (ns : List ℕ) : Prop := ∀ l, InBox l ns → ρ l < ns.prod ∧ ∀ l', InBox l' ns → ρ l = ρ l' → l = l'
theorem counts_flat {turned} [Decidable turned] {j} (some : turned → A ≠ []) :
    Counts (fun r => if turned then flat.V (j :: A) (r.getLast! :: r.dropLast) else flat.V A r) (sizes A) := by
  split; swap; · exact fun l h => ⟨by simpa using! (fold_digits h 0).1, fun l' h' e => ((fold_digits h 0).2 l' 0 h' e).2⟩
  obtain ⟨B, b, rfl⟩ := (eq_nil_or_concat' A).resolve_left (some ‹_›)
  have cut l (h : InBox l (sizes (B ++ [b]))) : ∃ m x, l = m ++ [x] ∧ InBox m (sizes B) ∧ x < b.size ∧ flat.V (j :: (B ++ [b])) (l.getLast! :: l.dropLast) =
      (zip m (sizes B)).foldl (fun high d => d.2 * high + d.1) x := by
    obtain ⟨m, x, rfl⟩ := (eq_nil_or_concat' l).resolve_left fun e => by simpa [e, sizes] using h.length_eq
    have := forall₂_reverse_iff.2 h; simp only [sizes, map_append, reverse_append, map_singleton, reverse_singleton, singleton_append, forall₂_cons, forall₂_reverse_iff] at this
    have z := zip_append (r₁ := []) (r₂ := [b.size]) this.2.length_eq
    exact ⟨m, x, rfl, this.2, this.1, by simp_all [flat.V, digits.V, sizes]⟩
  intro l h; obtain ⟨m, x, rfl, u, v, e⟩ := cut l h
  refine ⟨e.trans_lt ((fold_digits u x).1.trans_le (by simpa [sizes] using Nat.mul_le_mul_left _ v)), fun l' h' s => ?_⟩
  obtain ⟨m', x', rfl, u', -, e'⟩ := cut l' h'; obtain ⟨rfl, rfl⟩ := (fold_digits u x).2 _ _ u' (e.symm.trans (s.trans e')); rfl
theorem overAll_sum (S : Finset ℕ) (ns) (f : ℕ → Values) : overAll ns (fun l => ∑ i ∈ S, f i l) = ∑ i ∈ S, overAll ns (f i) := by
  induction ns generalizing f with
  | nil => rfl
  | cons n ns ih => simp only [overAll_cons, ih]; exact Finset.sum_comm
/-- The sum over the kept variables, as one over side, chunk and group. -/
theorem through {card : Axis} {runs chunk inChunk up upper lower rows beside : Axes} {n g groups k : ℕ} {T : ℕ → Values} {R : Values} {N M S : Place → F}
    {rest : ℕ → ℕ → List (Axis × ℕ) → F} {ρ} (counts : Counts ρ ([2].take k ++ sizes rows)) (one : k ≤ 1) (off : ℕ → ℕ → ℕ → ℕ) (β : ℕ → ℕ) (once : (card :: runs ++ chunk ++ inChunk ++ (up ++ lower)).Nodup)
    (p : ∀ a ∈ card :: runs ++ chunk ++ inChunk ++ (up ++ lower), 0 < a.size) (cards : card.size = 2 * n) (same : volume runs = volume chunk)
    (live : upper <+ up ∧ volume upper = volume up ∧ ∀ ξ, InRange ξ → index upper ξ = index up ξ)
    (cut : sizes inChunk = sizes upper ++ [groups]) (low : volume lower = g * groups)
    (hT : rows <+ chunk ++ upper ∧ ∀ s < 2, ∀ c < n, ∀ ξ, InRange ξ → ξ card = n * s + c → T c ([s].take k ++ rows.map ξ ++ [index lower ξ]) = N ξ)
    (hR : beside <+ inChunk ∧ ∀ ξ, InRange ξ → R (beside.map ξ ++ [index runs ξ]) = M ξ)
    (hS : ∀ s < 2, ∀ c < n, ∀ ξ, InRange ξ → ξ card = n * s + c → rest s c (graph (chunk ++ upper ++ inChunk) ξ) = S ξ) :
    let idx (i : List ℕ) := (chunk ++ upper).zip i.tail ++ inChunk.zip (i.drop (chunk.length + 1))
    let at' (A : Axes) (i : List ℕ) := A.filterMap fun v => (idx i).lookup v
    let offset (i : List ℕ) := off i[0]! (flat.V chunk i.tail) (flat.V inChunk (at' inChunk i))
    let row (i : List ℕ) := groups * ρ (i.take k ++ at' rows i) + i.getLast!
    (∀ i, InBox i (2 :: sizes (chunk ++ inChunk)) →
      (∃ s < 2, ∃ c < volume chunk, ∃ y < volume inChunk, offset i = off s c y) ∧ row i < ([2].take k ++ sizes rows).prod * groups) ∧
    overAll (2 :: sizes (chunk ++ inChunk)) (fun i => ∑ c ∈ .range n, R (at' beside i ++ [flat.V chunk i.tail]) *
      rest i[0]! c (idx i) * overAll ([2].take k ++ sizes rows) fun r => ∑ group ∈ .range groups,
        (if row i = groups * ρ r + group then 1 else 0) * T c (r ++ [g * group + β (offset i) % g])) =
    sumOn (card :: runs ++ chunk ++ inChunk ++ (up ++ lower)) (fun ξ => (if index chunk ξ = index runs ξ ∧ index (up ++ lower) ξ =
      g * index inChunk ξ + β (off (ξ card / n) (index runs ξ) (index inChunk ξ)) % g then 1 else 0) * (N ξ * M ξ * S ξ)) 0 := by
  intro idx at' offset row
  obtain ⟨W, l, rfl, hW, l'⟩ := map_eq_append_iff.1 cut
  obtain ⟨grp, rfl, rfl⟩ := map_eq_singleton_iff.1 l'
  have pos {A : Axes} (s : A ⊆ card :: runs ++ chunk ++ (W ++ [grp]) ++ (up ++ lower)) := fun v (m : v ∈ A) => p v (s m)
  have g0 : 0 < g := Nat.pos_of_mul_pos_right (low ▸ volume_pos (pos (by amongst)))
  have sub := hT.1.trans (live.1.append_left chunk)
  have pr := pos (A := rows) (Subset.trans sub.subset (by amongst))
  have box s (hs : s < 2) ξ (r : InRange ξ) : InBox ([s].take k ++ rows.map ξ) ([2].take k ++ sizes rows) :=
    rel_append (forall₂_take k (.cons hs .nil)) (below r pr)
  have room (y) (hy : y < volume (W ++ [grp])) d (hd : d < g) : g * y + d < volume (up ++ lower) := by
    have : volume (up ++ lower) = g * volume (W ++ [grp]) := by
      simp only [volume_append, volume_cons, volume_nil, low, ← live.2.1, volume_of_sizes hW]; ring
    nlinarith
  have key ξ (r : InRange ξ) d (hd : d < g) (e : index (up ++ lower) ξ = g * index (W ++ [grp]) ξ + d) s :
      let i := s :: (chunk ++ (W ++ [grp])).map ξ; index lower ξ = g * ξ grp + d ∧ idx i = graph (chunk ++ upper ++ (W ++ [grp])) ξ ∧
      at' beside i = beside.map ξ ∧ flat.V chunk i.tail = index chunk ξ ∧
      offset i = off s (index chunk ξ) (index (W ++ [grp]) ξ) ∧ row i = grp.size * ρ ([s].take k ++ rows.map ξ) + ξ grp := by
    intro i
    have := r grp (p _ (by simp))
    rw [index_append, index_append, index_one, volume_cons, volume_nil, mul_one, mul_add, ← mul_assoc, ← low, add_assoc,
      KL.digit_eq (index_lt r (volume_pos (pos (by amongst)))) (by rw [low]; nlinarith), ← live.2.2 ξ r] at e
    have u := map_eq_of_index r (pos (by amongst)) hW e.1.symm
    have x : idx i = graph (chunk ++ upper ++ (W ++ [grp])) ξ := by
      have := zip_map_append (A := chunk ++ upper) (ξ := ξ) [ξ grp]; have := zip_map_append (A := W ++ [grp]) (ξ := ξ) []
      simp_all [idx, i, graph]
    have a {A : Axes} (s : A ⊆ chunk ++ upper ++ (W ++ [grp])) : at' A i = A.map ξ := by
      simp only [at', x, lookup_graph, ← filterMap_eq_map]; exact filterMap_congr fun v m => if_pos (s m)
    have c : flat.V chunk i.tail = index chunk ξ := by rw [← flat_map ((W ++ [grp]).map ξ), ← map_append]; rfl
    refine ⟨e.2, x, a (Subset.trans hR.1.subset (by amongst)), c, ?_, ?_⟩
    · simp only [offset, c, a (subset_append_right ..), flat_map']; rfl
    · simp only [row, a (Subset.trans hT.1.subset (subset_append_left ..))]; interval_cases k <;> simp [i, getLast?_cons]
  refine ⟨fun i hi => ?_, ?_⟩
  · cases hi with | cons hs hi =>
    obtain ⟨η, r, rfl⟩ := exists_place (by once_by once) hi
    obtain ⟨ξ, x, u, e⟩ := exists_index (by once_by once) r (room _ (index_lt r (volume_pos (pos (by amongst)))) 0 g0)
    have z v (m : v ∈ chunk ++ (W ++ [grp])) : η v = ξ v := (u v fun k => (nodup_append.1 (by once_by once)).2.2 v m v k rfl).symm
    rw [index_congr fun v m => z v (mem_append_right _ m)] at e
    obtain ⟨-, -, -, -, a, b⟩ := key ξ x 0 g0 e _
    have := x grp (p _ (by simp)); have := (counts _ (box _ hs ξ x)).1
    rw [map_congr_left z, a, b]
    exact ⟨⟨_, hs, _, index_lt x (volume_pos (pos (by amongst))), _, index_lt x (volume_pos (pos (by amongst))), rfl⟩, by nlinarith⟩
  rw [sum_linked once p cards same (fun s c y => g * y + β (off s c y) % g) (fun _ _ y hy => room y hy _ (Nat.mod_lt _ g0)) _
    (fun s c l => let i := s :: l; R (at' beside i ++ [flat.V chunk i.tail]) * rest s c (idx i) * overAll ([2].take k ++ sizes rows) fun r =>
      ∑ group ∈ .range grp.size, (if row i = grp.size * ρ r + group then 1 else 0) * T c (r ++ [g * group + β (offset i) % g]))
    fun s hs c hc ξ r e₀ e₁ e₂ => ?_]
  · refine overAll_congr fun i hi => ?_
    cases hi; rfl
  obtain ⟨a, b, c', d, e, f⟩ := key ξ r _ (Nat.mod_lt _ g0) e₂ s
  have lt := r grp (p _ (by simp))
  simp only [b, c', d, e, f, ← hT.2 s hs c hc ξ r e₀, ← hR.2 ξ r, ← hS s hs c hc ξ r e₀, ← e₁, a]
  rw [mul_rotate (T c _)]
  refine congrArg _ (.trans (overAll_congr fun l m => ?_) ((overAll_tied (fun l => T c (l ++ _)) _ _).trans (if_pos (box s hs ξ r))))
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 lt) fun k m ne => by simp [KL.digit_eq lt (Finset.mem_range.1 m), ne.symm]]
  simp only [KL.digit_eq lt lt, and_true, ite_mul, one_mul, zero_mul]
  exact if_congr ⟨fun e => ((counts _ (box s hs ξ r)).2 l m e).symm, (· ▸ rfl)⟩ rfl rfl
end Readable.Direct.Mod.Defer
