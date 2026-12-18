-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The arrays and summands of the closing. -/
import Direct.Twins.QueriesClose
import Direct.QueriesCloseMath
import Direct.Cube
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Deferred
open Finset
variable [Setting] {α β σ : Type}
theorem mapM_pure {f : α → V β} {g : α → β} (h : ∀ a, f a = pure (g a)) (l : List α) : l.mapM f = pure (l.map g) := by
  rw [funext h]; exact List.mapM_pure
theorem clip_one {n i} (h : i < n) (f : ℕ → F) : KL.clip (tops [n]) (onFirst fun i => onNone (f i)) [i] = f i :=
  if_pos (.cons (Nat.le_sub_one_of_lt h) .nil)
theorem clip_two {m n i j} (h : i < m) (h' : j < n) (f : ℕ → ℕ → F) :
    KL.clip (tops [m, n]) (onFirst fun i => onFirst fun j => onNone (f i j)) [i, j] = f i j :=
  if_pos (.cons (Nat.le_sub_one_of_lt h) (.cons (Nat.le_sub_one_of_lt h') .nil))
abbrev firsts (l : List QueryTerm.V) : List ℕ := (l.map QueryTerm.room.V).scanl (· + ·) 0
theorem row_lt {l x first r} (m : (x, first) ∈ l.zip (firsts l)) (h : r < x.table.shape.head!) : first + r < (firsts l).getLast! := by
  have := first_le _ m; have : _ ≤ QueryTerm.room.V x := le_log2 _; rw [last_scanl]; omega
theorem stack_eq (qs : Array Queries.V) (l : List QueryTerm.V) (hg : ∀ x ∈ l, qs[x.stage]!.g ∣ 64) : ∃ T : LeafV,
    stackTables.V qs l = pure (T, firsts l) ∧ T.shape = [(firsts l).getLast!, 64] ∧ ∀ x first, (x, first) ∈ l.zip (firsts l) →
      ∀ r < x.table.shape.head!, ∀ d < 64, T [first + r, d] = x.table [r, d % qs[x.stage]!.g] := by
  refine ⟨_, by unfold stackTables.V; simp only [V.define, List.mapM_pure, pure_bind]; rfl, rfl, fun x first m r hr d hd => (clip_two (row_lt m hr) hd _).trans ?_⟩
  rw [List.map_id', List.zipWith_map_left]
  refine (stack_at QueryTerm.room.V (·.table.shape.head!) (fun x r => KL.clip (tops [x.table.shape.head!, 64]) (onFirst fun r => onFirst fun d =>
    onNone (∑ high ∈ range (64 / qs[x.stage]!.g), ∑ low ∈ range qs[x.stage]!.g, (if d = qs[x.stage]!.g * high + low then 1 else 0) *
      x.table [r, low])) [r, d]) (fun _ _ => le_log2 _) m hr).trans ?_
  rw [clip_two hr hd, wrapped (hg x (List.of_mem_zip m).1) hd fun low => x.table [r, low]]
theorem onTables_sum {qs : Array Queries.V} {l : List QueryTerm.V} (h : ∀ x ∈ l, let y := x.unpaged qs[x.stage]!
      ∀ i, List.Forall₂ (· < ·) i y.shape → y.row i < x.table.shape.head! ∧ qs[x.stage]!.digit (y.offset i) < 64) (φ : ℕ → ℕ → F) :
    ∑ row ∈ range (firsts l).getLast!, ∑ d ∈ range 64, onTables qs (l.zip (firsts l)) [row, d] * φ row d =
      ((l.zip (firsts l)).map fun z => read (z.1.unpaged qs[z.1.stage]!) fun r b => φ (z.2 + r) (qs[z.1.stage]!.digit b)).sum := by
  simp only [onTables, sum_list]
  refine (sum_congr rfl fun _ _ => (mul_one _).symm).trans ((sum_list ..).trans (congrArg _ (List.map_congr_left fun z m => ?_)))
  simp only [read, over_mul, over_sum]
  refine over_congr fun i hi => ?_
  have := h _ (List.of_mem_zip m).1 i hi
  simp [ite_and, this.2, row_lt m this.1, -List.getLast!_eq_getLast?_getD]

/-- The offsets of a page. -/
theorem page_lt {q : Queries.V} {y : Copy.V} {s d p page k} (ok : q.Ok) (own : y.Own q s d) (e : y.page = some p) (h : page < p.1.pages)
    (lt : k < q.sides * (s.A / q.g)) : Queries.offset.V q d.table 0 page 0 + k < q.toFolded.numbers / q.g * q.sides := by
  have g0 := Nat.pos_of_dvd_of_pos ok.g (by decide); have x := own.pages; rw [e] at x
  have := Layout.group_lt ok.lies.ok ok.g (t := d.table.slab) (List.mem_map_of_mem own.table) (h.trans_eq x.2.2.2.1.symm) (one_pos.trans_eq x.2.2.2.2.1.symm)
    ((lt_ceilDiv g0).2 (((Nat.mul_lt_mul_left g0).2 (Nat.div_lt_of_lt_mul lt)).trans_le (own.count.2 ▸ Nat.mul_div_le ..)))
  have := KL.Lot.pair_lt this (Nat.mod_lt k (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt)))
  rw [show d.table.slab.J2 = 1 from x.2.2.2.2.1, one_mul, add_zero, Slab.group, add_mul, add_assoc, Nat.div_add_mod'] at this
  exact (mul_comm q.sides _ ▸ this :)
theorem unpaged_inside {q : Queries.V} {x : QueryTerm.V} (ok : q.Ok) (h : x.Fits q) : let y := x.unpaged q
    ∀ i, List.Forall₂ (· < ·) i y.shape → y.offset i < q.n ∧ y.row i < x.table.shape.head! := by
  unfold QueryTerm.V.unpaged; cases e : x.paged with | none => exact h.inside | some y => ?_
  obtain ⟨-, some, s, d, own, k⟩ := h.paged y e; obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 some
  simp only [Option.elim, e, own.queried]
  rintro _ (_ | ⟨a, b⟩); exact ⟨(page_lt ok own e a (k _ b).1).trans_le ok.room, (h.inside _ b).2⟩
theorem read_weighed (q) (x : QueryTerm.V) (w : Values) (φ : ℕ → F) (h : ∀ i, w i = x.weight i * φ (x.row i)) (f) :
    read (QueryTerm.V.unpaged { x with weight := w } q) f = read (x.unpaged q) fun r b => φ r * f r b := by
  unfold QueryTerm.V.unpaged read; cases x.paged <;> simp only [Option.elim, h] <;> congr <;> funext <;> ring
theorem onPages_sum {q : Queries.V} {l} (ok : q.Ok) (h : ∀ x ∈ l, x.Fits q) (y : ℕ → F) :
    ∑ b ∈ range q.n, onPages q l b * y b = (l.map fun x => read (x.unpaged q) fun _ => y).sum := by
  simp only [onPages, sum_list, read, over_mul, over_sum]
  exact congrArg _ (List.map_congr_left fun x m => over_congr fun i k => by simp [(unpaged_inside ok (h x m) i k).1])
local notation "c" => Setting.parameters.cards
/-- D times the weights of terms on pages. -/
def double (n : ℕ) : Summand.V := ⟨stacked [c, n / c], [], List.replicate 2 ([0, 1], 1), false, none, true⟩
/-- A summand on (card, i) with one unknown operand. -/
def Plain (n : ℕ) (s : Summand.V) : Prop := s.dims = [⟨c, log2 (n / c)⟩, ⟨n / c, 0⟩] ∧ s.unknown = [([0, 1], 1)] ∧ s.lanes = none ∧ s.byCard
theorem summands_eq (q : Queries.V) (l : List QueryTerm.V) : ∃ ss, (∀ b, Queries.summands.V q l b = pure (ss ++ if b then [double q.n] else [])) ∧ (∀ s ∈ ss, Plain q.n s) ∧
    (c ∣ q.n → (∀ x ∈ l, ∀ i, List.Forall₂ (· < ·) i x.shape → x.offset i < q.n) →
      ∀ y (Y : ℕ → Values), Y 0 = byCard y 0 → (ss.map (·.value Y)).sum = (l.map (read · fun _ => y)).sum) := by
  refine ⟨_, fun b => by unfold Queries.summands.V; simp only [pure_bind, V.define]; rw [mapM_pure fun _ => rfl]; rfl, ?_, fun d h y Y e₀ => ?_⟩
  · simp only [Bool.false_eq_true, if_false, List.append_nil, List.forall_mem_cons, List.forall_mem_map]
    simp [Plain, stacked]
  conv_rhs => rw [← ((List.filter_append_perm (·.apart.isSome) l).map _).sum_eq, List.map_append, List.sum_append, add_comm]
  simp only [Bool.false_eq_true, if_false, List.append_nil, List.map_cons, List.sum_cons, List.map_map, List.partition_eq_filter_filter]
  have one (a : ℕ → F) (l' : List QueryTerm.V) (s : l' ⊆ l) (e : ∀ x ∈ l', ∀ b, x.apart.elim 1 (· [b]) = a b) :
      ∑ k ∈ range c, ∑ i ∈ range (q.n / c), a (c * i + k) * KL.clip (tops [q.n]) (onFirst fun b => onNone (l'.map fun x =>
        overAll x.shape fun i => (if b = x.offset i then 1 else 0) * x.weight i).sum) [c * i + k] * y (c * i + k) =
      (l'.map (read · fun _ => y)).sum := by
    rw [by_cards d fun b => a b * KL.clip _ _ [b] * y b, sum_congr rfl fun b m => by rw [clip_one (mem_range.1 m), mul_comm (a b), mul_assoc],
      gathered _ _ _ _ _ fun x m => h x (s m)]
    exact congrArg _ (List.map_congr_left fun x m => by simp only [read, e x m, mul_assoc])
  congr 1
  · rw [← one 1 _ List.filter_sublist.subset fun x m b => by rw [show x.apart = none by simpa using (List.mem_filter.1 m).2]; rfl]
    simp [Summand.V.value, stacked, overAll, byCard, -ite_mul, Function.comp_def, e₀]
  · refine congrArg _ (List.map_congr_left fun x m => ?_)
    obtain ⟨m, a⟩ := List.mem_filter.1 m; obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 a
    have := one (a [·]) [x] (by simpa) (by simp [e])
    simpa [Summand.V.value, stacked, overAll, byCard, -ite_mul, e, e₀] using this
theorem drawsAt_eq (l : List (Queries.V × List Reduced.V)) (p) : ∃ v : LeafV, drawsAt.V l p = pure v ∧ ∀ i (h : i < l.length), v [i] =
    ∑ b ∈ range l[i].1.n, ∑ d ∈ range 64, eqAtV l[i].2.head!.points.flatten b * eqAtV p d * l[i].1.D [b, d] := by
  refine ⟨_, by unfold drawsAt.V; simp only [V.define, List.mapM_pure, pure_bind]; rfl, fun i h => (clip_one (h.trans_eq (List.length_map _).symm) _).trans ?_⟩
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn, sum_eq_single ⟨i, by simpa⟩ (fun j _ n => by rw [if_neg fun e => n (Fin.ext e.symm), zero_mul]) (absurd (mem_univ _))]
  simp only [if_true, one_mul, List.get_eq_getElem, List.getElem_map]; exact if_pos .nil
theorem grouped (ss : σ → List α) {R : α → β → Prop} (f : σ → α → β → F) : ∀ (l : List σ) {left}, List.Forall₂ R (l.map ss).flatten left →
    let second := ((l.map ss).map List.length).splitLengths left
    List.Forall₂ (fun q => List.Forall₂ R (ss q)) l second ∧ ((l.flatMap fun q => (ss q).map (·, q)).zipWith (fun z => f z.2 z.1) left).sum =
      (l.zipWith (fun q x => ((ss q).zipWith (f q) x).sum) second).sum
  | [], _, _ => ⟨.nil, rfl⟩
  | q :: l, left, h => by
    have a := List.forall₂_take_append _ _ _ h.flip; have b := List.forall₂_drop_append _ _ _ h.flip
    have := grouped ss f l b.flip
    simp only [List.map_cons, List.splitLengths, List.splitAt_eq, List.flatMap_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    refine ⟨.cons a.flip this.1, ?_⟩
    conv_lhs => rw [← left.take_append_drop (ss q).length, List.zipWith_append (by rw [List.length_map, a.length_eq]), List.sum_append, this.2, List.zipWith_map_left]
theorem sum_at [Inhabited α] [Inhabited β] {l : List α} {m : List β} (h : l.length = m.length) (f : α → β → F) :
    ∑ n ∈ range l.length, f l[n]! m[n]! = (l.zipWith f m).sum := by
  rw [sum_range, ← List.sum_ofFn]
  exact congrArg _ (List.ext_getElem (by simp [h]) fun i a b => by simp at a; simp [← h])
end Readable.Direct.Deferred
