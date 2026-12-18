-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The books' sums are those of the move and of claims on rows. -/
import Direct.Books
import Direct.Move
import Direct.StackShare
import Direct.IndexLayer
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct Sumcheck
variable [Setting] {s : Summand.V} {n : ℕ} {ops : List Values} {l : List Summand.V} {all : List (List Values)} {o : Outcome.V}
local notation "c" => cardCount
theorem Used.form (h : Used s n) : s.unknown = .replicate n (.range s.dims.length, 1) ∧ s.lanes = none ∧ Summand.masked.V s := by
  cases h <;> simp [onSyndromes, unknowns.V, Summand.masked.V, stacked]; omega
theorem Used.sizes {m} (h : Used s n) : (Summand.placed.V s m).dims.map (·.size) = s.dims.map (·.size) := by
  have : log2 2 = 1 := log2_pow 1
  cases h
  · simp [Summand.placed.V, onSyndromes, Summand.masked.V, Summand.bound.V, Dim.rounds, this]
  · simp only [Summand.placed.V, unknowns.V, if_true]; cases stacked _ <;> rfl
theorem range_get {α} [Inhabited α] (is : List α) : (List.range is.length).map (is[·]!) = is := List.ext_getElem (by simp) fun i a b => by simp [b]
theorem worth_eq (h : Used s ops.length) : worth s ops = s.value (ops[·]!) := Direct.overAll_congr fun is m => congrArg (HMul.hMul _) <| by
  have : s.dims.length = is.length := by simpa using m.length_eq.symm
  rw [h.form.1, List.length_replicate, prod_congr rfl fun i u => by rw [getElem!_pos _ _ (by simpa using u), List.getElem_replicate, pow_one, this, range_get]]
  conv_lhs => rw [← range_get ops, List.map_map]
  rfl
theorem left_of {point r} (h : Used s n) (a : IsLeft (Summand.placed.V s point.length) point r) (b : (Summand.placed.V s point.length).Within point.length) :
    Left point (Summand.placed.V s point.length) r := by
  have lanes := placed_same.2.1.trans h.form.2.1 (a := (Summand.placed.V s point.length).lanes)
  refine ⟨a.points, List.ext_getElem (by simp [a.length]) fun i u v => ?_, fun i d e j lt => ?_, a.masked (placed_same.2.2.2.trans h.form.2.2)⟩
  · simp at u v; simpa [u, v] using (a.weights i v).1
  · obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 e
    rw [eqAtV_point fun x m => b.1 x (List.mem_flatMap.2 ⟨_, List.getElem_mem u, m⟩)]
    simpa [Summand.V.weight, lanes, Summand.V.eq, u, Reduced.eq.V] using (a.weights i u).2 j (by simpa [u] using lt)
theorem rest_eq {point m r} (h : Used s ops.length) (a : Left point (Summand.placed.V s m) r) : rest r ops = r.owed s (ops[·]!) := by
  have len : r.coefs.length = ops.length := by rw [a.coefs, placed_same.1, h.form.1, List.length_replicate]
  rw [Reduced.V.owed, h.form.1, List.length_replicate, rest]
  conv_lhs => rw [← range_get ops, ← range_get r.coefs, len, List.zipWith_map, List.zipWith_self]
  refine sum_congr (s₁ := range _) rfl fun i u => congrArg (HMul.hMul _) ?_
  have : s.sizes (.range s.dims.length) = s.dims.map (·.size) := by
    conv_rhs => rw [← range_get s.dims, List.map_map]
    rfl
  rw [getElem!_pos (List.replicate ..) _ (by simpa using u), List.getElem_replicate, Summand.V.under, this, atPoint, a.sizes, h.sizes]
  refine Direct.overAll_congr fun is m => (mul_comm ..).trans (congrArg (_ * List.prod ·) (List.ext_getElem (by simp [m.length_eq]) (by simp)))
theorem zip_sum {α β} [Inhabited α] [Inhabited β] {a : List α} {b : List β} (e : a.length = b.length) (f : α → β → F) :
    (a.zipWith f b).sum = ∑ n ∈ range a.length, f a[n]! b[n]! := by
  conv_lhs => rw [← range_get a, ← range_get b, ← e, List.zipWith_map, List.zipWith_self]
  rfl
theorem at_both {α β} [Inhabited α] [Inhabited β] {a : List α} {b : List β} {p} (h : List.Forall₂ p a b) (lt : n < a.length) : p a[n]! b[n]! := by
  have := h.length_eq ▸ lt; simpa [lt, this] using h.get lt this
variable (used : List.Forall₂ (Used · ·.length) l all)
include used
theorem value_eq : (l.zipWith worth all).sum = valueAll l fun n i => (all[n]!)[i]! :=
  (zip_sum used.length_eq _).trans (sum_congr rfl fun _ m => worth_eq (at_both used (mem_range.1 m)))
theorem moved_of (len : o.point.length = roundsOf l 1) (h : Sumcheck.Moved l o.point o.left) :
    Moved l o ∧ (o.left.zipWith rest all).sum = owedAll l (fun n i => (all[n]!)[i]!) o.left := by
  have left : List.Forall₂ (fun s => Left o.point (Summand.placed.V s o.point.length)) l o.left :=
    List.forall₂_of_length_eq_of_get h.left.length_eq fun i a b => left_of (used.get a (used.length_eq ▸ a)) (h.left.get a b).1 (h.left.get a b).2.1
  rw [zip_sum (left.length_eq.symm.trans used.length_eq), ← left.length_eq]
  exact ⟨⟨len, left⟩, sum_congr rfl fun _ m => rest_eq (at_both used (mem_range.1 m)) (at_both left (mem_range.1 m))⟩
omit used
/-- The stack's rows have these tensors. -/
def Reads [Decoding] (z : Stack.V) (k : Kept.V) (T : ℕ → Values) : Prop := ∀ n : ℕ, ∀ t ∈ k.tensors[n]?, ∀ card < c, ∀ r < t.rows, ∀ j < t.pitch,
  z.read (Kept.place.V k) t.part card 0 (t.first + (t.pitch * r + j)) = T n [card, r, j]
theorem lines_eq [Decoding] {z k T} (reads : Reads z k T) (limbs : 0 < z.limbs) {t periods len} (m : t ∈ k.tensors[n]?) (pos : 0 < t.rows * periods)
    (fit : let line := t.rows * t.pitch / (t.rows * periods)
      t.rows * periods ∣ t.rows * t.pitch ∧ len ≤ line ∧ (len = line ∨ t.rows * periods = t.rows)) (a b : Values) :
    ∑ card ∈ range c, ∑ line ∈ range (t.rows * periods), ∑ i ∈ range len, ∑ l ∈ range z.limbs, a [card, line] * b [i] * (if l = 0 then 1 else 0) *
      z.read (Kept.place.V k) t.part card l (t.first + t.rows * t.pitch / (t.rows * periods) * line + i) =
    ∑ card ∈ range c, ∑ row ∈ range t.rows, ∑ h ∈ range periods, ∑ i ∈ range len,
      a [card, periods * row + h] * b [i] * T n [card, row, len * h + i] := by
  have rows := Nat.pos_of_mul_pos_right pos
  obtain ⟨line, e⟩ := Nat.dvd_of_mul_dvd_mul_left rows fit.1
  have : t.rows * t.pitch / (t.rows * periods) = line := by rw [e, ← mul_assoc, Nat.mul_div_cancel_left _ pos]
  rw [this] at fit ⊢
  simp only [sum_range_mul, mul_assoc, ← mul_sum, sum_same limbs]
  refine sum_congr rfl fun card m0 => sum_congr rfl fun row m1 => sum_congr rfl fun h m2 => congrArg _ (sum_congr rfl fun i m3 => congrArg _ ?_)
  simp only [mem_range] at m0 m1 m2 m3
  have same : line * h = len * h := fit.2.2.elim (· ▸ rfl) fun u => by
    obtain rfl : periods = 1 := Nat.eq_of_mul_eq_mul_left rows (u.trans (mul_one _).symm)
    rw [Nat.lt_one_iff.1 m2]; rfl
  rw [← reads n t m card m0 row m1 _ (same ▸ e ▸ Run.below m2 (m3.trans_le fit.2.1)), ← same, e]
  congr 1; ring
/-- A kept oracle of the index. -/
structure Indexed (o : Oracles.V) (k : Kept.V) (z : Stack.V) : Prop where
  (plain : k.tiling.isNone) (at' : z ∈ o.stack[k.stack]?) (shut : !z.tested) (limbs : z.limbs = 1) (bare : z.oracle.code.randomness = 0)
  (length : z.oracle.code.length = 2 ^ 27)
theorem Indexed.reads [Decoding] {o k z} (h : Indexed o k z) : Reads z k (k.tensor (2 ^ 27 / c) z.oracle.value) := fun n t m _ _ _ _ _ _ => by
  simp [Stack.V.read, Stack.V.entry, Kept.V.tensor, Kept.V.read, Kept.place.V, h.bare, h.length, List.map_take, Option.mem_def.1 m]
/-- A claim on rows, for every judge. -/
theorem exact_rows [Judge] {o s k z} (h : Indexed o k z) {rows lines periods len} (a b : Values) (e : ∀ t ∈ k.tensors[n]?, t.rows = rows)
    (e' : lines = rows * periods) (pos : 0 < lines) : Exact (Kept.claim.V k n ⟨[c, lines], a⟩ ⟨[len], b⟩ none) o s
      (fun _ => ∑ card ∈ range c, ∑ row ∈ range rows, ∑ h ∈ range periods, ∑ i ∈ range len,
        a [card, periods * row + h] * b [i] * k.tensor (2 ^ 27 / c) z.oracle.value n [card, row, len * h + i]) 0
      fun _ o' s' => s' = s ∧ o' = { o with rowClaims := o'.rowClaims } := fun μ₀ f₀ =>
  wp_mono (exact_claimKept rfl rfl μ₀ f₀) fun _ _ q _ μ f => by
    obtain ⟨l, f', ⟨lt, v, u, fit⟩, g⟩ := q μ f
    have m : k.tensors[n]! ∈ k.tensors[n]? := by simp [lt]
    have : o.stack[k.stack]! = z := by rw [getElem!_def, Option.mem_def.1 h.at']
    subst this; obtain rfl := e _ m; subst e'
    exact ⟨l, f', ⟨u, v⟩, fun r => (g r).trans (iff_of_eq (congrArg (o.Holds μ s <| r + ·)
      (lines_eq (len := len) h.reads (h.limbs ▸ one_pos) m pos (by simpa [Arr.size.V, InLines] using fit) a b)))⟩
end Readable.IndexEnd
