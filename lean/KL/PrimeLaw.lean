-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PrimeLaw.lean: the law of the drawn prime and of late coins. -/
import KL.PrimeCount
import KL.PrimeMean
import KL.PrimeTest
namespace KL
open Finset Function
open scoped ENNReal NNRat

theorem passesAt_iff (x : ℕ → ℕ) (i : ℕ) : passesAt x i ↔
    candidate (x i) ≠ 2 ^ 125 + 1 ∧ ∀ k < 208, strong (candidate (x i)) (1 + x (i + (k + 1)) % (candidate (x i) - 1)) := by
  simp only [passesAt, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, List.mem_range]
theorem primeFrom_range (x : ℕ → ℕ) : ∀ n i, primeFrom x n i % 2 = 1 ∧ 2 ^ 125 + 3 ≤ primeFrom x n i ∧ primeFrom x n i < 15 * 2 ^ 122
  | 0, _ => by rw [primeFrom]; omega
  | n + 1, i => by
    rw [primeFrom]; split
    · have := ((passesAt_iff x i).1 ‹_›).1
      unfold candidate at *; omega
    · exact primeFrom_range x n _
theorem primeOf_range (x : ℕ → ℕ) : primeOf x % 2 = 1 ∧ 2 ^ 125 + 3 ≤ primeOf x ∧ primeOf x < 15 * 2 ^ 122 := primeFrom_range x _ _

namespace Primes
variable {T : ℕ}
theorem shift (x : ℕ → ℕ) (k : ℕ) : ∀ n i, primeFrom x n (i + k) = primeFrom (fun j => x (j + k)) n i
  | 0, _ => rfl
  | n + 1, i => by
    rw [primeFrom, primeFrom, add_right_comm, shift x k n,
      show passesAt x (i + k) = passesAt (fun j => x (j + k)) i by simp only [passesAt, add_right_comm i k]]
theorem passes_congr {x y : ℕ → ℕ} (h : ∀ i < 209, x i = y i) : passesAt x 0 ↔ passesAt y 0 := by
  rw [passesAt_iff, passesAt_iff, h 0 (by omega)]
  exact and_congr_right fun _ => forall₂_congr fun k hk => by rw [h _ (by omega)]
/-- The first candidate that passes is bad about as often as a candidate that passes. -/
theorem first (hT : 0 < T) (bad : ℕ → Prop) {π γ : ℚ} (h0 : 0 ≤ γ) (h1 : π ≤ 1) (miss : meanQ T 209 (fun x => ind (¬ passesAt x 0)) ≤ 1 - π)
    (hit : meanQ T 209 (fun x => ind (passesAt x 0 ∧ bad (candidate (x 0)))) ≤ γ * π) (r : ℕ) :
    ∀ n, meanQ T (r + 209 * n) (fun x => ind (bad (primeFrom x n 0))) ≤ γ + (1 - π) ^ n
  | 0 => ((meanQ_mono _ fun _ => ind_le_one _).trans_eq (meanQ_const hT 1 _)).trans (by simpa using h0)
  | n + 1 => by
    have ih := first hT bad h0 h1 miss hit r n
    have e1 := meanQ_split (T := T) (r + 209 * n) (fun _ => 1) 209 (fun x => ind (passesAt x 0 ∧ bad (candidate (x 0))))
      fun x y h => by simp only [passes_congr h, h 0 (by omega)]
    have e2 := meanQ_split (T := T) (r + 209 * n) (fun x => ind (bad (primeFrom x n 0))) 209 (fun x => ind (¬ passesAt x 0))
      fun x y h => by simp only [passes_congr h]
    have e3 := mul_le_mul miss ih ((meanQ_const hT 0 _).ge.trans (meanQ_mono _ fun _ => ind_nonneg _)) (by linarith)
    rw [meanQ_const hT, mul_one] at e1
    rw [← e1] at hit; rw [← e2] at e3
    refine le_trans ?_ ((add_le_add hit e3).trans_eq (by ring))
    rw [← meanQ_add, mul_add_one, ← add_assoc r]
    refine meanQ_mono _ fun x => le_of_eq ?_
    rw [primeFrom, shift]
    rcases passesAt x 0 with _ | _ <;> simp [ind_false (P := False) id, ind_true trivial]
theorem passes_ahead (a : ℕ) (x : ℕ → ℕ) : passesAt (ahead a x) 0 ↔ candidate a ≠ 2 ^ 125 + 1 ∧ ∀ k < 208, strong (candidate a) (1 + x k % (candidate a - 1)) := by
  simp only [passesAt_iff, zero_add]; rfl
theorem many {M : ℕ} (hM : M = 7 * 2 ^ 121) : 29 * 2 ^ 113 ≤ #{v ∈ range M | (2 ^ 125 + 1 + 2 * v).Prime} := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ 125 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 30 * 2 ^ 121 := ⟨_, rfl⟩
  have odd {q} (h : q ∈ {q ∈ Ioc x y | q.Prime}) : x < q ∧ q ≤ y ∧ q % 2 = 1 := by
    have := mem_Ioc.1 (mem_filter.1 h).1
    have := (mem_filter.1 h).2.eq_two_or_odd
    omega
  refine (count hx hy).trans (card_le_card_of_injOn (fun q => (q - x) / 2) (fun q h => ?_) fun q h q' h' e => ?_)
  · have := odd h
    refine mem_filter.2 ⟨mem_range.2 (by beta_reduce; omega), ?_⟩
    convert (mem_filter.1 h).2; beta_reduce; omega
  · have := odd h; have := odd h'; beta_reduce at e; omega
theorem few (M : ℕ) {n L : ℕ} (h0 : n ≠ 0) (hn : n < 2 ^ L) : #{v ∈ range M | (2 ^ 125 + 1 + 2 * v).Prime ∧ 2 ^ 125 + 1 + 2 * v ∣ n} ≤ L / 125 := by
  rw [← card_image_of_injective _ (f := (2 ^ 125 + 1 + 2 * ·)) fun a b e => by beta_reduce at e; omega]
  generalize hS : image (β := ℕ) _ _ = S
  have mem (q) (h : q ∈ S) : 2 ^ 125 ≤ q ∧ q.Prime ∧ q ∣ n := by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (hS ▸ h)
    exact ⟨by omega, (mem_filter.1 hv).2⟩
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (prod_primes_dvd n (fun q h => (mem q h).2.1.prime) fun q h => (mem q h).2.2)
  have h2 := (pow_card_le_prod S _ _ fun q h => (mem q h).1).trans_lt (h1.trans_lt hn)
  rw [← pow_mul, Nat.pow_lt_pow_iff_right one_lt_two] at h2
  omega
theorem miss (hT : T = 2 ^ 256) : meanQ T 209 (fun x => ind (¬ passesAt x 0)) ≤ 1 - (T / (7 * 2 ^ 121) : ℕ) * (29 * 2 ^ 113) / T := by
  have T0 : 0 < T := by omega
  have T1 : (0 : ℚ) < T := by exact_mod_cast T0
  have h1 := sum_mod_ge T (m := 7 * 2 ^ 121) (by norm_num) (fun v => ind (2 ^ 125 + 1 + 2 * v).Prime) fun _ => ind_nonneg _
  rw [sum_ind] at h1
  have h2 := (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (many rfl)) (Nat.cast_nonneg _)).trans h1
  have h3 : ∑ a ∈ range T, meanQ T 208 (fun x => ind (¬ passesAt (ahead a x) 0)) ≤ ∑ a ∈ range T, (1 - ind (candidate a).Prime) :=
    sum_le_sum fun a _ => (meanQ_mono _ fun x => by
      by_cases h : (candidate a).Prime
      · have := h.two_le
        rw [ind_true h, ind_false (not_not.2 ((passes_ahead a x).2 ⟨fun e => ?_, fun k _ => strong_prime h (by omega) ?_⟩)), sub_self]
        · have := (Nat.dvd_prime h).1 (show 3 ∣ candidate a by omega); omega
        · have := Nat.mod_lt (x k) (show 0 < candidate a - 1 by omega); omega
      · rw [ind_false h, sub_zero]; exact ind_le_one _).trans_eq (meanQ_const T0 _ _)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_one] at h3
  rw [meanQ, one_sub_div T1.ne']
  exact div_le_div_of_nonneg_right (h3.trans (sub_le_sub_left (le_of_eq_of_le (by norm_num) h2) _)) T1.le
theorem liar (hT : T = 2 ^ 256) {a : ℕ} (no : ¬ (candidate a).Prime) : meanQ T 208 (fun x => ind (passesAt (ahead a x) 0)) ≤ (51 / 100) ^ 208 := by
  have T1 : (0 : ℚ) < T := by exact_mod_cast (by omega : 0 < T)
  obtain ⟨c1, c2, c3⟩ : 1 < candidate a ∧ candidate a % 2 = 1 ∧ candidate a < 2 ^ 126 := by unfold candidate; omega
  refine le_trans (meanQ_mono _ fun x => ?_) (meanQ_all (fun y => strong (candidate a) (1 + y % (candidate a - 1))) ?_ 208)
  · rw [passes_ahead, ind_and]; exact mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)
  · have h1 := strong_half c1 c2 no
    rw [div_le_iff₀ T1]
    refine (sum_mod_le T (by omega) (fun v => ind (strong (candidate a) (1 + v))) fun _ => ind_nonneg _).trans ?_
    rw [sum_ind, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    have h2 := Nat.div_mul_le_self T (candidate a - 1)
    have h3 := Nat.mul_le_mul_left (T / (candidate a - 1) + 1) h1
    rw [add_one_mul _ (candidate a - 1), mul_left_comm] at h3
    exact_mod_cast (by omega)
theorem hit (hT : T = 2 ^ 256) {n L : ℕ} (h0 : n ≠ 0) (hn : n < 2 ^ L) :
    meanQ T 209 (fun x => ind (passesAt x 0 ∧ (¬ (candidate (x 0)).Prime ∨ candidate (x 0) ∣ n))) ≤
      (T / (7 * 2 ^ 121) + 1 : ℕ) * (L / 125 : ℕ) / T + (51 / 100) ^ 208 := by
  have T0 : 0 < T := by omega
  have T1 : (0 : ℚ) < T := by exact_mod_cast T0
  have h1 := sum_mod_le T (m := 7 * 2 ^ 121) (by norm_num) (fun v => ind ((2 ^ 125 + 1 + 2 * v).Prime ∧ 2 ^ 125 + 1 + 2 * v ∣ n)) fun _ => ind_nonneg _
  rw [sum_ind (range (7 * _))] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (few _ h0 hn)) (Nat.cast_nonneg _))
  have h3 : ∑ a ∈ range T, meanQ T 208 (fun x => ind (passesAt (ahead a x) 0 ∧ (¬ (candidate a).Prime ∨ candidate a ∣ n))) ≤
      ∑ a ∈ range T, (ind ((candidate a).Prime ∧ candidate a ∣ n) + (51 / 100) ^ 208) := sum_le_sum fun a _ => by
    by_cases h : (candidate a).Prime
    · refine le_add_of_le_of_nonneg ((meanQ_mono _ fun x => ?_).trans_eq (meanQ_const T0 _ _)) (by positivity)
      simp only [h, not_true, false_or, true_and, ind_and]; exact mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)
    · simp only [h, not_false_iff, true_or, and_true]
      exact le_add_of_nonneg_of_le (ind_nonneg _) (liar hT h)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm] at h3
  rw [meanQ, div_add' _ _ _ T1.ne']
  exact div_le_div_of_nonneg_right (h3.trans (add_le_add_left h2 _)) T1.le
theorem tail {π : ℚ} (h : 1 / 64 ≤ π) (h1 : π ≤ 1) : (1 - π) ^ 16384 ≤ 1 / 2 ^ 194 :=
  calc _ ≤ ((63 / 64 : ℚ) ^ 64) ^ 256 := by rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ (1 / 2) ^ 256 := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ _ := by norm_num
end Primes

/-- The drawn number is a prime that doesn't divide a number fixed ahead. -/
theorem prime_law {counts : List ℕ} (l : ℕ) (fit : 209 * 16384 ≤ counts.getD l 0) {n : ℤ} {L : ℕ} (h0 : n ≠ 0) (hn : n.natAbs < 2 ^ L) :
    Pr counts (fun raw => ¬ (primeOf (raw l)).Prime ∨ (primeOf (raw l) : ℤ) ∣ n) ≤ up (errPrime L) := by
  refine law_mean l (fun x => ¬ (primeOf x).Prime ∨ (primeOf x : ℤ) ∣ n) _ ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' fit
  generalize hT : 2 ^ 256 = T
  have miss := Primes.miss hT.symm
  have hit := Primes.hit hT.symm (Int.natAbs_ne_zero.2 h0) hn
  have D0 : (0 : ℚ) ≤ (L / 125 : ℕ) := Nat.cast_nonneg _
  simp only [hr, Int.natCast_dvd, errPrime, NNRat.coe_add, NNRat.coe_div, NNRat.coe_mul, NNRat.coe_pow, NNRat.coe_natCast, NNRat.cast_ofNat, NNRat.coe_one]
  generalize ((L / 125 : ℕ) : ℚ) = D at *
  refine (Primes.first (by omega) (fun q => ¬ q.Prime ∨ q ∣ n.natAbs) (π := 1 / 63) (γ := D / (7 * 2 ^ 115) + 1 / 2 ^ 194) (by positivity) (by norm_num)
    (miss.trans ?_) (hit.trans ?_) r 16384).trans ?_
  · rw [← hT]; norm_num
  · rw [← hT]; norm_num; linarith
  · have := Primes.tail (π := 1 / 63) (by norm_num) (by norm_num)
    generalize (1 - 1 / 63 : ℚ) ^ 16384 = e at *
    linarith

open Classical in
/-- Late coins are independent and uniform among 2 ^ 125 numbers. -/
theorem law_late {counts : List ℕ} {ι : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0)
    (E : (ι → ℕ) → Prop) : Pr counts (fun raw => E fun i => lateCoin (raw (place i).1 (place i).2)) ≤
      up (#{y ∈ Fintype.piFinset fun _ : ι => Ico 2 (2 + 2 ^ 125) | E y} / (2 ^ 125) ^ Fintype.card ι) := by
  refine (law_raw place inj inside fun x => E fun i => lateCoin (x i)).trans_le ?_
  rw [show (2 : ℝ≥0∞) ^ 256 = ((2 ^ 256 : ℕ) : ℝ≥0∞) by rw [Nat.cast_pow, Nat.cast_ofNat], ← Nat.cast_pow, ← up_div _ _ (by positivity)]
  refine up_mono ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), show (2 : ℚ≥0) ^ 125 = ((2 ^ 125 : ℕ) : ℚ≥0) by rw [Nat.cast_pow, Nat.cast_ofNat],
    ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  unfold lateCoin
  rw [show 2 ^ 256 = 2 ^ 131 * 2 ^ 125 by norm_num]
  have Q0 : 0 < 2 ^ 125 := by positivity
  generalize 2 ^ 125 = Q at *
  generalize 2 ^ 131 = K
  rw [mul_pow, ← mul_assoc, mul_comm _ (K ^ _)]
  refine Nat.mul_le_mul_right _ (card_le_mul_card_image_of_maps_to (f := fun (x : ι → ℕ) i => 2 + x i % Q) (fun x h => mem_filter.2 ⟨?_, (mem_filter.1 h).2⟩) _ fun y _ => ?_)
  · exact Fintype.mem_piFinset.2 fun i => mem_Ico.2 ⟨by omega, Nat.add_lt_add_left (Nat.mod_lt _ Q0) 2⟩
  · refine (card_le_card (t := Fintype.piFinset fun i => (range K).image (Q * · + (y i - 2))) fun x h => ?_).trans ?_
    · refine Fintype.mem_piFinset.2 fun i => mem_image.2 ⟨x i / Q, mem_range.2 (Nat.div_lt_of_lt_mul ?_), ?_⟩
      · exact mul_comm K Q ▸ mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_filter.1 h).1).1 i)
      · rw [← (mem_filter.1 h).2, Nat.add_sub_cancel_left, Nat.div_add_mod]
    · rw [Fintype.card_piFinset, ← card_univ]; exact prod_le_pow_card _ _ _ fun i _ => card_image_le.trans_eq (card_range K)
/-- Schwartz-Zippel for late coins. -/
theorem law_late_deg {counts : List ℕ} {q n d : ℕ} [Fact q.Prime] (big : 2 ^ 125 + 2 ≤ q) (place : Fin n → ℕ × ℕ) (inj : Injective place)
    (inside : ∀ i, (place i).2 < counts.getD (place i).1 0) {f : MvPolynomial (Fin n) (ZMod q)} (h0 : f ≠ 0) (hd : f.totalDegree ≤ d) :
    Pr counts (fun raw => MvPolynomial.eval (fun i => (lateCoin (raw (place i).1 (place i).2) : ZMod q)) f = 0) ≤ up (d / 2 ^ 125) := by
  classical
  refine (law_late place inj inside fun y => MvPolynomial.eval (fun i => (y i : ZMod q)) f = 0).trans (up_mono ?_)
  rw [show (2 : ℚ≥0) ^ 125 = ((2 ^ 125 : ℕ) : ℚ≥0) by rw [Nat.cast_pow, Nat.cast_ofNat], Fintype.card_fin]
  generalize 2 ^ 125 = Q at *
  have one : Set.InjOn (Nat.cast : ℕ → ZMod q) (Ico 2 (2 + Q)) := fun a ha b hb => by
    have := (mem_Ico.1 ha).2; have := (mem_Ico.1 hb).2
    exact (cast_inj (by omega) (by omega)).1
  have := MvPolynomial.schwartz_zippel_totalDegree h0 ((Ico 2 (2 + Q)).image Nat.cast)
  rw [card_image_of_injOn one, Nat.card_Ico, Nat.add_sub_cancel_left] at this
  refine le_trans ?_ (this.trans (by gcongr))
  gcongr
  refine card_le_card_of_injOn (fun y i => (y i : ZMod q)) (fun y h => ?_) fun y h y' h' e => funext fun i => ?_
  all_goals simp only [coe_filter, Set.mem_ofPred, Fintype.mem_piFinset] at *
  · exact ⟨fun i => mem_image_of_mem _ (h.1 i), h.2⟩
  · exact one (h.1 i) (h'.1 i) (congrFun e i)
end KL
