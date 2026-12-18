-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalBoundsKeygen
import KL.SeatBits
import KL.TenStraight
import KL.TransformerGlue

/-! Coded rows under the nonlinearity bound, at any width. -/

open KL KL.Eval KL.Eval.Int Finset
namespace Proofs.Facts

theorem strays_le {P τ : ℕ} {M root bar : ℤ} {m f : ℕ → ℤ} (hm : ∀ c < P, |m c| ≤ M) (hf : ∑ c ∈ range P, f c ^ 2 ≤ P * bar * τ ^ 2) (b : bar ≤ root ^ 2) (M0 : 0 ≤ M) (r0 : 0 ≤ root) :
    |∑ c ∈ range P, m c * f c| ≤ P * τ * (M * root) := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
  have a : ∑ c ∈ range P, m c ^ 2 ≤ P * M ^ 2 := by
    simpa using sum_le_card_nsmul (range P) _ (M ^ 2) fun c h => sq_le_sq' (abs_le.1 (hm c (mem_range.1 h))).1 (abs_le.1 (hm c (mem_range.1 h))).2
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ((mul_le_mul a (hf.trans (by gcongr : _ ≤ P * root ^ 2 * (τ : ℤ) ^ 2)) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))

theorem feature_eq (table : Ints.Code) (x : ℤ) (j : ℕ) : (table.getD j default).1 + onBits (table.getD j default).2 x = table.feature x j := by
  simpa [bytesOf, vec] using bytes_at table 1 (fun _ => x) j

@[reducible] def small : Ten.Dims := ⟨256, 1, 1, 1, 2, 256, 1, by decide⟩

theorem column (K : Ten.Coding) (some : K.bars ≠ []) {x y : ℤ} (hx : 0 ≤ x ∧ x < 2 ^ K.bits) (hy : 0 ≤ y ∧ y < 2 ^ K.bits) : ∃ m : ℕ → ℤ, (∀ r < K.bars.length, |m r| ≤ (K.strays.getD r 0).1) ∧ ∀ j < K.features,
    64 * 2 ^ (K.bits - 1) * ∑ p ∈ range K.parts.length, Ints.Code.feature (K.parts.getD p []) (if p = 0 then x else y) j =
      64 * ∑ p ∈ range K.parts.length, ((if p = 0 then x else y) - 2 ^ (K.bits - 1)) * (K.gauge.getD p []).getD j 0 + ∑ r ∈ range K.bars.length, m r * Ten.across K (fun a => (K.gauge.getD a []).getD j 0) r := by
  letI := small
  have pos : 0 < K.columns := K.sizes.2.2.1
  obtain ⟨m, a, b⟩ := Ten.column_strays some (n := fun k => if k = 0 then x else y) (fun c _ => by split <;> assumption) pos
  exact ⟨m, a, fun j h => by simpa [Ten.Coding.feature, pos.ne'] using b j h⟩

theorem near_linear (code : ByteCode) (d τ : ℕ) (divides : code.tables.length ∣ d) (u : ℕ → ℤ) (straight : code.Straight d τ u) :
    ∃ a : ℕ → ℤ, ∀ n : ℕ → ℤ, (∀ c < d, n c ∈ Ico 0 (2 ^ code.bits)) → let F := code.bytes d n
      |2 ^ (code.bits - 1) * dot F.size F u - ∑ c ∈ range d, a c * (n c - 2 ^ (code.bits - 1))| ≤ code.places d * τ * code.coding.stray := by
  obtain ⟨P, rfl⟩ := divides
  have k : 0 < code.tables.length ∧ code.tables.length ≤ 2 := by cases code <;> decide
  have pl : code.places (code.tables.length * P) = P := Nat.mul_div_cancel_left _ k.1
  refine ⟨fun c => ∑ j ∈ range code.outputs, (code.coding.gauge.getD (c / P) []).getD j 0 * u (P * j + c % P), fun n hn => ?_⟩
  intro F
  have r (c) (h : c < P) : (0 ≤ n c ∧ n c < 2 ^ code.coding.bits) ∧ let y := n (P * (code.tables.length - 1) + c); 0 ≤ y ∧ y < 2 ^ code.coding.bits := by
    have : code.tables.length * P = P * (code.tables.length - 1) + P := by rw [mul_comm, ← Nat.mul_succ]; congr; omega
    exact code.bits_eq ▸ ⟨mem_Ico.1 (hn _ (by omega)), mem_Ico.1 (hn _ (by omega))⟩
  choose! m bound is using fun c h => column code.coding (by cases code <;> decide) (r c h).1 (r c h).2
  have d1 : dot F.size F u = ∑ j ∈ range code.outputs, ∑ c ∈ range P, (code.tables.mapIdx fun i table => Ints.Code.feature table (n (P * i + c)) j).sum * u (P * j + c) := by
    rw [← split]; unfold ByteCode.places at pl
    simp only [F, ByteCode.bytes, dot, vec, pl, feature_eq, Nat.div_add_mod]
  have d2 : ∑ c ∈ range (code.tables.length * P), (∑ j ∈ range code.outputs, (code.coding.gauge.getD (c / P) []).getD j 0 * u (P * j + c % P)) * (n c - 2 ^ (code.bits - 1)) =
      ∑ p ∈ range code.tables.length, ∑ c ∈ range P, (∑ j ∈ range code.outputs, (code.coding.gauge.getD p []).getD j 0 * u (P * j + c)) * (n (P * p + c) - 2 ^ (code.bits - 1)) := by
    rw [← split]; simp only [Nat.div_add_mod]
  rw [d1, d2, pl, sum_comm, sum_comm (s := range code.tables.length), mul_sum, ← sum_sub_distrib]
  unfold ByteCode.Straight ByteCode.applied at straight; rw [pl] at straight
  have list (l : List Ints.Code) (f : ℕ → Ints.Code → ℤ) : (l.mapIdx f).sum = ∑ p ∈ range l.length, f p (l.getD p []) := by
    rw [show l.mapIdx f = (List.range l.length).map fun i => f i (l.getD i []) from List.ext_getElem (by simp) fun i h _ => by simp [show i < l.length by simpa using h]]
    rfl
  have pick (c p) (h : p ∈ range code.tables.length) : (if p = 0 then n c else n (P * (code.tables.length - 1) + c)) = n (P * p + c) := by
    have := mem_range.1 h; split; · subst p; simp
    rw [show code.tables.length - 1 = p by omega]
  have key (c) (h : c ∈ range P) : 64 * (2 ^ (code.bits - 1) * ∑ j ∈ range code.outputs, (code.tables.mapIdx fun i table => Ints.Code.feature table (n (P * i + c)) j).sum * u (P * j + c) -
      ∑ p ∈ range code.tables.length, (∑ j ∈ range code.outputs, (code.coding.gauge.getD p []).getD j 0 * u (P * j + c)) * (n (P * p + c) - 2 ^ (code.bits - 1))) =
      ∑ r ∈ range code.coding.bars.length, m c r * ∑ j ∈ range code.outputs, Ten.across code.coding (fun a => (code.coding.gauge.getD a []).getD j 0) r * u (P * j + c) := by
    simp only [mul_sub (64 : ℤ), sum_mul, mul_sum]
    rw [sum_comm (s := range code.tables.length), sum_comm (s := range code.coding.bars.length), ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have e := is c (mem_range.1 h) j (code.outputs_eq ▸ mem_range.1 hj)
    rw [← code.tables_eq, ← code.bits_eq, sum_congr rfl fun p hp => by rw [pick c p hp], sum_congr (s₁ := range code.tables.length) (f := fun p => (ite .. - _) * _) rfl fun p hp => by rw [pick c p hp], ← list code.tables fun i table => Ints.Code.feature table (n (P * i + c)) j] at e
    rw [← mul_assoc, ← mul_assoc, e, add_mul, mul_sum, sum_mul, sum_mul, add_sub_right_comm, ← sum_sub_distrib, sum_eq_zero fun _ _ => by ring, zero_add]
    exact sum_congr rfl fun _ _ => by ring
  refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < 64 by decide)
  rw [show (64 : ℤ) * |_| = |64 * _| by rw [abs_mul]; rfl, mul_sum, sum_congr rfl key, sum_comm]
  have one (r) (h : r < code.coding.bars.length) {x : List ℤ × ℤ} {root : ℤ} (s : ∑ c ∈ range P, (∑ j ∈ range code.outputs, x.1.getD j 0 * u (P * j + c)) ^ 2 ≤ P * x.2 * τ ^ 2) (b : x.2 ≤ root ^ 2) (r0 : 0 ≤ root)
      (e : ∀ j < code.outputs, Ten.across code.coding (fun a => (code.coding.gauge.getD a []).getD j 0) r = 64 * x.1.getD j 0) (M0 : 0 ≤ (code.coding.strays.getD r 0).1) :
      |∑ c ∈ range P, m c r * ∑ j ∈ range code.outputs, Ten.across code.coding (fun a => (code.coding.gauge.getD a []).getD j 0) r * u (P * j + c)| ≤ 64 * (P * τ * ((code.coding.strays.getD r 0).1 * root)) := by
    have := strays_le (fun c hc => bound c hc r h) s b M0 r0
    rw [sum_congr rfl fun c _ => show _ = 64 * (m c r * ∑ j ∈ range code.outputs, x.1.getD j 0 * u (P * j + c)) by
      rw [sum_congr rfl fun j hj => by rw [e j (mem_range.1 hj), mul_assoc], ← mul_sum]; ring, ← mul_sum, abs_mul]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  cases code
  · rw [show ByteCode.code10x2.coding.bars.length = 1 from rfl, sum_range_one]
    exact one 0 (by decide) (root := 11) (straight _ (.head _)) (by decide) (by decide) (by decide) (by decide)
  · rw [show ByteCode.code9x3.coding.bars.length = 1 from rfl, sum_range_one]
    exact one 0 (by decide) (root := 15) (straight _ (.head _)) (by decide) (by decide) (by decide) (by decide)
  · rw [show ByteCode.code11x2.coding.bars.length = 1 from rfl, sum_range_one]
    exact one 0 (by decide) (root := 11) (straight _ (.head _)) (by decide) (by decide) (by decide) (by decide)
  have a := one 0 (by decide) (root := 4) (straight _ (.head _)) (by decide) (by decide) (by decide) (by decide)
  have b := one 1 (by decide) (root := 5) (straight _ (.tail _ (.head _))) (by decide) (by decide) (by decide) (by decide)
  rw [show ByteCode.code11x3.coding.bars.length = 2 from rfl, sum_range_succ, sum_range_one]
  refine (abs_add_le ..).trans ((add_le_add a b).trans_eq ?_)
  simp [ByteCode.coding, Ten.Coding.stray, Ten.Coding.strays]; ring

end Proofs.Facts
