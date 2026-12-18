-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The arrays and summands of the closing. -/
import Modular.Twins.QueriesClose
import Modular.QueriesCloseMath
import Modular.Cube
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod.Deferred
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
  refine ⟨_, by unfold stackTables.V; simp only [V.define, ArrV.residue, List.mapM_pure, pure_bind]; rfl, rfl, fun x first m r hr d hd => (clip_two (row_lt m hr) hd _).trans ?_⟩
  rw [List.map_id', List.zipWith_map_left]
  refine (stack_at QueryTerm.room.V (·.table.shape.head!) (fun x r => KL.clip (tops [x.table.shape.head!, 64]) (onFirst fun r => onFirst fun d =>
    onNone (∑ high ∈ range (64 / qs[x.stage]!.g), ∑ low ∈ range qs[x.stage]!.g, (if d = qs[x.stage]!.g * high + low then 1 else 0) *
      x.table [r, low])) [r, d]) (fun _ _ => le_log2 _) m hr).trans ?_
  rw [clip_two hr hd, wrapped (hg x (List.of_mem_zip m).1) hd fun low => x.table [r, low]]
theorem onTables_sum {qs : Array Queries.V} {l : List QueryTerm.V} (h : ∀ x ∈ l, ∀ i, List.Forall₂ (· < ·) i x.shape →
      x.row i < x.table.shape.head! ∧ qs[x.stage]!.digit (x.offset i) < 64) (φ : ℕ → ℕ → F) :
    ∑ row ∈ range (firsts l).getLast!, ∑ d ∈ range 64, onTables qs (l.zip (firsts l)) [row, d] * φ row d =
      ((l.zip (firsts l)).map fun z => read z.1 fun r b => φ (z.2 + r) (qs[z.1.stage]!.digit b)).sum := by
  simp only [onTables, sum_list]
  refine (sum_congr rfl fun _ _ => (mul_one _).symm).trans ((sum_list ..).trans (congrArg _ (List.map_congr_left fun z m => ?_)))
  simp only [read, over_mul, over_sum]
  refine over_congr fun i hi => ?_
  have := h _ (List.of_mem_zip m).1 i hi
  simp [ite_and, this.2, row_lt m this.1, -List.getLast!_eq_getLast?_getD]

local notation "c" => Setting.parameters.cards
/-- A summand on (card, i) with one unknown operand. -/
def Plain (n : ℕ) (s : Summand.V) : Prop := s.dims = [⟨c, log2 (n / c)⟩, ⟨n / c, 0⟩] ∧ s.unknown = [([0, 1], 1)] ∧ s.lanes = none ∧ s.byCard ∧ s.veilsAll = false
theorem summands_eq (q : Queries.V) (l : List QueryTerm.V) : ∃ ss, Queries.summands.V q l false = pure ss ∧ (∀ s ∈ ss, Plain q.n s) ∧
    (c ∣ q.n → (∀ x ∈ l, ∀ i, List.Forall₂ (· < ·) i x.shape → x.offset i < q.n) →
      ∀ y, (ss.map (·.value (byCard y))).sum = (l.map (read · fun _ => y)).sum) := by
  refine ⟨_, by unfold Queries.summands.V; simp only [pure_bind, V.define, ArrV.residue]; rw [mapM_pure fun _ => rfl]; rfl, ?_, fun d h y => ?_⟩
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
    simp [Summand.V.value, stacked, overAll, byCard, -ite_mul, Function.comp_def]
  · refine congrArg _ (List.map_congr_left fun x m => ?_)
    obtain ⟨m, a⟩ := List.mem_filter.1 m; obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 a
    have := one (a [·]) [x] (by simpa) (by simp [e])
    simpa [Summand.V.value, stacked, overAll, byCard, -ite_mul, e] using this
theorem drawsAt_eq (l : List (Queries.V × List Reduced.V)) (p) : ∃ v : LeafV, drawsAt.V l p = pure v ∧ ∀ i (h : i < l.length), v [i] =
    ∑ b ∈ range l[i].1.n, ∑ d ∈ range 64, eqAtV l[i].2.head!.points.flatten b * eqAtV p d * LeafV.of l[i].1.D [b, d] := by
  refine ⟨_, by unfold drawsAt.V; simp only [V.define, ArrV.residue, List.mapM_pure, pure_bind]; rfl, fun i h => (clip_one (h.trans_eq (List.length_map _).symm) _).trans ?_⟩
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
end Readable.Direct.Mod.Deferred
