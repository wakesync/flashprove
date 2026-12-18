-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryRowFill.lean: the honest words of a row and of its segments, and their sizes. -/
import KL.EveryPairFill
import KL.EveryJoinMath
import KL.EveryShort
namespace KL.Every.Device
open Finset Function Spec Ten
open Ints hiding gap weighed mix averaged headFields weighed_range attend_le weight Norm Heads largest
open Nemotron hiding cell
/-! Rows and keys count from the start of the run. -/
section
variable (D : Device) (n t : ℕ) (σ : ℤ) (S U : ℕ → ℤ) (j : ℕ)
/-- One segment joins itself. -/
def joiner : Join := D.join.getD ⟨0, 0, [1]⟩
def tiesAt : ℤ := ∑ r ∈ range (upTo n t j + 1), if Every.level D.soft n t S j - S (n * j + r) = 0 then 1 else 0
def closeAt : ℤ := ∑ r ∈ range (upTo n t j + 1), if Every.level D.soft n t S j - S (n * j + r) ≤ D.soft.octave then 1 else 0
def factorAt : ℤ := if t < n then 2 ^ D.joiner.finer else 1
def wholeAt : ℤ := D.factorAt n t * joined D.soft D.joiner n t S fun _ => 1
def averagedAt : ℤ := D.factorAt n t * ((2 * (σ * 2 ^ D.more) + D.soft.near * D.wholeAt n t S) / (2 * D.wholeAt n t S)) * joined D.soft D.joiner n t S U
def headFields : List (ℕ × ℤ) := (D.soft.top, Ints.largest S t + D.soft.bound) :: (D.ties, ∑ j ∈ range (t / n + 1), D.tiesAt n t S j - 1) ::
  divided D.soft.m D.soft.rest (2 * (σ * 2 ^ D.more) + D.soft.near * D.wholeAt n t S) (2 * D.wholeAt n t S)
def topFields (J : Join) : List (ℕ × ℤ) := let d := drop D.soft n t S j; let l := J.weights.length
  singles (l + 1) (fun k => if k = min d l then 1 else 0) [(D.past, (d - l : ℕ)), (n.size, D.tiesAt n t S j), (n.size - 1, D.closeAt n t S j - 1)]
end
variable {D : Device} {Z : Site} {n t j r : ℕ} {σ peak b : ℤ} {S U : ℕ → ℤ}
theorem count_le {p : ℕ → Prop} [DecidablePred p] {l} : (0 ≤ ∑ r ∈ range l, (if p r then 1 else 0 : ℤ) ∧ ∑ r ∈ range l, (if p r then 1 else 0 : ℤ) ≤ l) ∧ ∀ r < l, p r → 1 ≤ ∑ r ∈ range l, (if p r then 1 else 0 : ℤ) :=
  ⟨Bits.sum fun _ _ => by omega, fun r m q => (if_pos q).ge.trans (single_le_sum (f := fun r => if p r then 1 else 0) (fun _ _ => by omega) (mem_range.2 m))⟩
theorem ties_le (hn : 0 < n) : 1 ≤ ∑ j ∈ range (t / n + 1), D.tiesAt n t S j ∧ ∑ j ∈ range (t / n + 1), D.tiesAt n t S j ≤ t + 1 := by
  unfold tiesAt
  rw [sum_congr rfl fun j m => sum_congr rfl fun r m' => if_congr (level_top D.soft hn (Nat.lt_succ_iff.1 (mem_range.1 m)) (Nat.lt_succ_iff.1 (mem_range.1 m'))) rfl rfl,
    sum_chunks hn fun r => if Ints.largest S t - S r = 0 then 1 else 0]
  exact ⟨count_le.2 _ (Nat.lt_succ_of_le (first_is S t).1) (sub_self _), count_le.1.2.trans (by omega)⟩
/-- The words of a segment. -/
theorem words_le (hn : 0 < n) (hj : j ≤ t / n) (hS : ∀ r ≤ t, |S r| ≤ b) : (0 ≤ D.tiesAt n t S j ∧ D.tiesAt n t S j ≤ n) ∧ (1 ≤ D.closeAt n t S j ∧ D.closeAt n t S j ≤ n) ∧
    (D.tiesAt n t S j = 0 ∨ drop D.soft n t S j = 0) ∧ drop D.soft n t S j ≤ 2 * b / D.soft.octave := by
  obtain ⟨-, -, ⟨r, m, c, d⟩, f⟩ := level_is D.soft S hn hj; have := ((upTo_is hn hj).1 le_rfl).1
  have := abs_le.1 (hS _ ((upTo_is hn hj).1 m).2); have : -b ≤ Ints.largest S t ∧ Ints.largest S t ≤ b := abs_le.1 (hS _ (first_is S t).1)
  exact ⟨⟨count_le.1.1, count_le.1.2.trans (by omega)⟩, ⟨count_le.2 r (by omega) c, count_le.1.2.trans (by omega)⟩,
    (Nat.eq_zero_or_pos _).symm.imp_left fun v => sum_eq_zero fun r m => if_neg (by have := f v r (Nat.lt_succ_iff.1 (mem_range.1 m)); omega), Int.le_ediv_of_mul_le (octave_pos _) (by omega)⟩
theorem opening_le (hn : 0 < n) (h : 0 < D.run) : D.opening n t ≤ t / n ∧ n * D.opening n t ≤ t ∧ t - n * D.opening n t < n * D.run ∧ (t - n * D.opening n t) / n = t / n % D.run := by
  have a := Nat.div_add_mod (t / n) D.run; have o : D.opening n t ≤ t / n := Nat.mul_div_le ..
  have c : (t - n * D.opening n t) / n = t / n % D.run := by rw [Nat.sub_mul_div, opening]; omega
  exact ⟨o, (Nat.mul_le_mul_left n o).trans (Nat.mul_div_le ..), mul_comm n D.run ▸ (Nat.div_lt_iff_lt_mul hn).1 (c ▸ Nat.mod_lt _ h), c⟩
/-- The site whose segments row t reads. -/
def _root_.KL.Every.Site.at (Z : Site) (t : ℕ) : Site := if t < 32 * Z.spans * Z.skip then Z.lead else Z
/-- The row from the start of its run. -/
abbrev late (D : Device) (Z : Site) (t : ℕ) : ℕ := t - 32 * Z.spans * D.opening (32 * Z.spans) t
theorem at_first (h : t < 32 * Z.spans * Z.skip) : Z.at t = Z.lead ∧ t < 32 * Z.lead.spans ∧ D.opening (32 * Z.lead.spans) t = 0 :=
  have l : t < 32 * Z.lead.spans := mul_assoc 32 _ _ ▸ h; ⟨if_pos h, l, by simp [opening, Nat.div_eq_of_lt l]⟩
theorem at_is {pieces} (C : D.Covers Z pieces) (run : 0 < D.run) (t) : let n := 32 * (Z.at t).spans; let τ := D.late (Z.at t) t; (0 < n ∧ n ≤ 32 * Z.spans * max 1 Z.skip) ∧ n * D.opening n t ≤ t ∧
    τ < 32 * Z.spans * max D.run Z.skip ∧ (n ≤ τ → (τ / n + 1) * n ≤ 32 * Z.spans * D.run) := by
  by_cases h : t < 32 * Z.spans * Z.skip
  · obtain ⟨a, b, c⟩ := at_first (D := D) h; simp only [late, a, c, mul_zero, Nat.sub_zero]
    exact ⟨⟨by omega, (mul_assoc 32 _ _).ge.trans (Nat.mul_le_mul_left _ (le_max_right ..))⟩, t.zero_le, h.trans_le (Nat.mul_le_mul_left _ (le_max_right ..)), by omega⟩
  have hn : 0 < 32 * Z.spans := by have := C.cover.ok.2.2.2.1; omega
  have o := opening_le (t := t) hn run
  rw [Site.at, if_neg h]
  exact ⟨⟨hn, Nat.le_mul_of_pos_right _ (lt_max_of_lt_left one_pos)⟩, o.2.1, o.2.2.1.trans_le (Nat.mul_le_mul_left _ (le_max_left ..)),
    fun _ => (Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul hn).2 (mul_comm _ D.run ▸ o.2.2.1))).trans_eq (mul_comm ..)⟩
variable (ok : D.ok)
include ok
theorem joiner_is (k' : D.join.isSome ∨ Z.skip = 0) : let J := D.joiner; (J.weight 0 = 2 ^ J.live ∧ ∀ x ∈ J.weights, 0 ≤ x ∧ x ≤ 2 ^ J.live) ∧ D.more = J.live + J.finer ∧ D.join.elim 0 (·.live) = J.live ∧
    D.largest Z = D.soft.heaviest * (2 ^ J.live * max (2 ^ J.finer * (32 * Z.spans * max 1 Z.skip : ℕ)) (32 * Z.spans * D.run : ℕ)) := by
  obtain ⟨o, k⟩ := of_decide_eq_true ok
  rcases u : D.join with _ | J <;> simp only [joiner, more, largest, u, Option.getD, Option.elim]
  exacts [by simp [Join.weight, o.2.2.2.2.resolve_left (by simp [u]), k'.resolve_left (by simp [u])], ⟨⟨(k J u).1.2.2.2.1, (k J u).1.2.2.2.2.2⟩, trivial, trivial, by push_cast; rfl⟩]
theorem attend_eq (z : Z.ok) : let n := 32 * (Z.at t).spans; D.attend Z.skip (32 * Z.spans) t σ S U = across D.soft D.joiner n (t - n * D.opening n t) σ (S <| n * D.opening n t + ·) (U <| n * D.opening n t + ·) := by
  have hn : 0 < 32 * Z.spans := by have := z.2.2.2.1; omega
  rw [attend]; split <;> rename_i h
  · obtain ⟨a, b, c⟩ := at_first (D := D) h; simp only [a, c, mul_zero, zero_add, Nat.sub_zero]
    exact (inside_first h).trans (across_first b (joiner_is (Z := Z.lead) ok (.inr rfl)).1.1 (of_decide_eq_true (tame_ok ok)).2.2.2.2.2.2.2.1).symm
  rw [Site.at, if_neg h]; generalize 32 * Z.spans = n at *
  rcases u : D.join with _ | J <;> simp only [joiner, u, Option.getD, Option.elim]; swap; · rfl
  have a := alone ok (by simp [u]) (t := t) hn; have l := level_first D.soft (S := (S <| n * D.opening n t + ·)) a.2
  simp only [across, joined, part, Every.more, Nat.div_eq_of_lt a.2, a.2, l, zero_add, sum_range_one, if_true, Join.weight, List.getD_cons_zero, one_mul, mul_one, mul_zero, pow_zero, add_zero]
  rw [inside, a.1, Nat.mod_def]; rfl
variable (full : D.full Z)
include full
theorem part_le' (hn : 0 < n) (hj : j ≤ t / n) : (0 ≤ part D.soft n t S (fun _ => 1) j ∧ part D.soft n t S (fun _ => 1) j ≤ n * D.soft.heaviest) ∧
    ((∀ r ≤ t, |U r| ≤ peak) → |part D.soft n t S U j| ≤ part D.soft n t S (fun _ => 1) j * peak) := @part_le D.tame n t j S U _ peak .far (tame_ok ok) (tame_full full) hn hj
theorem row_is (k' : D.join.isSome ∨ Z.skip = 0) (hn : 0 < n ∧ n ≤ 32 * Z.spans * max 1 Z.skip) (ht : n ≤ t → (t / n + 1) * n ≤ 32 * Z.spans * D.run) (hU : ∀ r, |U r| ≤ peak) : (D.soft.least * 2 ^ D.join.elim 0 (·.live) ≤ D.wholeAt n t S ∧ D.wholeAt n t S ≤ D.largest Z) ∧
    (0 < D.factorAt n t ∧ D.factorAt n t * |joined D.soft D.joiner n t S U| ≤ D.wholeAt n t S * peak) ∧ across D.soft D.joiner n t σ S U = round (D.averagedAt n t σ S U) (D.soft.shift + D.more) := by
  obtain ⟨hn, hn'⟩ := hn
  have k := (of_decide_eq_true full).1.2.2.2; have sh : 0 < D.soft.shift := (of_decide_eq_true (tame_ok ok)).2.2.2.2.2.2.2.1
  have pk := (abs_nonneg _).trans (hU 0); obtain ⟨j0, j1, j2, j3⟩ := joiner_is ok k'
  simp only [averagedAt, wholeAt, factorAt, j1, j2, j3, across, Every.more]
  generalize D.joiner = J at *
  obtain ⟨⟨a, b⟩, c⟩ : (2 ^ J.live * D.soft.least ≤ joined D.soft J n t S (fun _ => 1) ∧ joined D.soft J n t S (fun _ => 1) ≤ _) ∧ (_ → |joined D.soft J n t S U| ≤ joined D.soft J n t S (fun _ => 1) * _) :=
    @joined_le D.tame J _ t S U _ peak .far (tame_ok ok) (tame_full full) hn j0.1 j0.2
  replace c := c fun r _ => hU r
  generalize joined D.soft J n t S (fun _ => 1) = T at *; generalize joined D.soft J n t S U = X at *
  have p := two_pow_pos J.live; have q := two_pow_pos J.finer; have l := mul_pos p k.1; have w : 0 ≤ D.soft.heaviest * 2 ^ J.live := mul_nonneg (by omega) p.le
  rw [mul_comm D.soft.least, ← mul_assoc D.soft.heaviest, Nat.cast_max, Nat.cast_mul (2 ^ _), Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with v
  · rw [Nat.div_eq_of_lt v, zero_add, Nat.cast_one, one_mul] at b
    refine ⟨⟨a.trans (le_mul_of_one_le_left (by omega) q), le_trans ?_ (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Int.ofNat_le.2 hn') q.le).trans (le_max_left ..)) w)⟩, ⟨q, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left c q.le⟩, ?_⟩
    · exact (mul_le_mul_of_nonneg_left b q.le).trans_eq (by ring)
    · rw [add_zero, ← finer_out (E := J.finer) (by omega), pow_add, mul_assoc σ, add_assoc, mul_left_comm, mul_assoc (2 ^ J.finer)]
  · have := ht (not_lt.1 v)
    simp only [one_mul]
    exact ⟨⟨a, b.trans (le_trans (le_of_eq (by push_cast; ring)) (mul_le_mul_of_nonneg_left ((Int.ofNat_le.2 this).trans (le_max_right ..)) w))⟩, ⟨one_pos, c⟩, trivial⟩
/-- **o stays within its reach.** -/
theorem attend_le {pieces} (C : D.Covers Z pieces) (_ : t < 32 * Z.B.spans) (h0 : 0 ≤ σ) (hU : ∀ r, |U r| ≤ peak) : |D.attend Z.skip (32 * Z.spans) t σ S U| ≤ D.reach Z σ peak := by
  have y := at_is C (of_decide_eq_true full).2.1.1 t
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ := row_is ok full C.skip.2 y.1 y.2.2.2 (S := (S <| 32 * (Z.at t).spans * D.opening (32 * (Z.at t).spans) t + ·)) (σ := σ) (hU <| 32 * (Z.at t).spans * D.opening (32 * (Z.at t).spans) t + ·)
  have := mul_pos (of_decide_eq_true full).1.2.2.2.1 (two_pow_pos (D.join.elim 0 (·.live))); have := mul_nonneg h0 (two_pow_pos D.more).le; have pk := (abs_nonneg _).trans (hU 0)
  rw [attend_eq ok C.cover.ok, e, reach, averagedAt]; generalize D.wholeAt .. = T at *
  have v := Int.ediv_mul_le (2 * (σ * 2 ^ D.more) + D.soft.near * T) (show 2 * T ≠ 0 by omega)
  have m := Int.ediv_nonneg (a := 2 * (σ * 2 ^ D.more) + D.soft.near * T) (b := 2 * T) (by rcases D.soft.near_is with n | n <;> rw [n] <;> omega) (by omega)
  generalize _ / (2 * T) = M at *
  refine Ten.round_le ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg c.le m), mul_right_comm, mul_comm _ M]
  refine (mul_le_mul_of_nonneg_left d m).trans ?_
  rw [← mul_assoc]; rw [mul_left_comm] at v
  exact mul_le_mul_of_nonneg_right (by rcases D.soft.near_is with n | n <;> rw [n] at v ⊢ <;> omega) pk
end KL.Every.Device
