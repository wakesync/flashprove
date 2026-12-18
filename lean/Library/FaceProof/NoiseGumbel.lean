-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/NoiseGumbel.lean: lemmas on the table of the noise, which is near -ln (-ln (1 - u)) + 5 ln 2.
-/
import Face.Gumbel
import FaceProof.NoiseLog

set_option autoImplicit false

namespace FlashProve.NoiseTable
open Real

theorem neg_log_bounds {u : ℝ} (below : u < 1) : u ≤ -log (1 - u) ∧ -log (1 - u) ≤ u / (1 - u) := by
  have p : 0 < 1 - u := by linarith
  have a := log_le_sub_one_of_pos p
  have b := one_sub_inv_le_log_of_pos p
  have e : u / (1 - u) = (1 - u)⁻¹ - 1 := by field_simp; ring
  exact ⟨by linarith, by linarith⟩

theorem value_near {u w a b : ℝ} (ha : 0 < a) (hb : 0 < b) (au : a ≤ u) (aw : a ≤ w) (bu : b ≤ 1 - u) (bw : b ≤ 1 - w) :
    |gumbelValue u - gumbelValue w| ≤ |u - w| / (a * b) := by
  have inner := log_near hb bw bu
  have outer := log_near ha (aw.trans (neg_log_bounds (by linarith)).1) (au.trans (neg_log_bounds (by linarith)).1)
  rw [show 1 - w - (1 - u) = u - w by ring] at inner
  rw [show -log (1 - w) - -log (1 - u) = -(log (1 - w) - log (1 - u)) by ring, abs_neg] at outer
  rw [show gumbelValue u - gumbelValue w = log (-log (1 - w)) - log (-log (1 - u)) by unfold gumbelValue; ring, mul_comm a,
    ← div_div]
  exact outer.trans (div_le_div_of_nonneg_right inner ha.le)

/-- The table at u / 2^55. -/
theorem table_near {u : ℕ} (pos : 0 < u) (high : u ≤ 2 ^ 55 - 2 ^ 31) :
    |((if u < 2 ^ 39 then logarithmBelow 60 u else logarithmBelow 53 (logarithmBelow 55 (2 ^ 55 - u)) : ℕ) : ℝ) / 2 ^ 48 -
      gumbelValue (u / 2 ^ 55)| ≤ 1 / 2 ^ 15 := by
  have two := log_two_gt_d9
  have two' := log_two_lt_d9
  have u1 : (1 : ℝ) ≤ u := by exact_mod_cast pos
  have uh : (u : ℝ) ≤ 2 ^ 55 - 2 ^ 31 := by
    have : (u : ℝ) ≤ ((2 ^ 55 - 2 ^ 31 : ℕ) : ℝ) := by exact_mod_cast high
    norm_num at this ⊢
    exact this
  obtain ⟨t1, t2⟩ := neg_log_bounds (u := u / 2 ^ 55) (by rw [div_lt_one (by positivity)]; linarith)
  unfold gumbelValue
  split
  · rename_i small
    have us : (u : ℝ) ≤ 2 ^ 39 := by exact_mod_cast small.le
    have near := abs_le.1 (logarithmBelow_near (k := 60) pos (by omega) (by omega))
    have U0 : (0 : ℝ) < u / 2 ^ 55 := by positivity
    have outer := log_near U0 t1 le_rfl
    have l0 := log_nonneg u1
    rw [log_div (by positivity) (by positivity), log_pow] at outer
    have Us : (u : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 16 := by linarith
    generalize (u : ℝ) / 2 ^ 55 = U at *
    have rel : |-log (1 - U) - U| / U ≤ 3 / 2 ^ 17 := by
      rw [abs_of_nonneg (by linarith), div_le_iff₀ U0]
      have : U / (1 - U) ≤ U + 3 / 2 ^ 17 * U := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have := abs_le.1 (outer.trans rel)
    push_cast at near this
    rw [abs_le]
    constructor <;> linarith [near.1, near.2, this.1, this.2]
  · rename_i large
    have ul : (2 : ℝ) ^ 39 ≤ u := by exact_mod_cast Nat.le_of_not_lt large
    have first := abs_le.1 (logarithmBelow_near (k := 55) (y := 2 ^ 55 - u) (by omega) (by omega) (by omega))
    have e : log (1 - (u : ℝ) / 2 ^ 55) = log ((2 ^ 55 - u : ℕ) : ℝ) - 55 * log 2 := by
      rw [Nat.cast_sub (by omega), one_sub_div (by positivity), log_div (by linarith) (by positivity), log_pow]
      norm_num
    have l31 : log (2 ^ 31) ≤ log ((2 ^ 55 - u : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ 31 ≤ 2 ^ 55 - u))
    rw [log_pow] at l31
    generalize logarithmBelow 55 (2 ^ 55 - u) = L at *
    generalize log ((2 ^ 55 - u : ℕ) : ℝ) = rest at *
    clear t2
    rw [e] at t1 ⊢
    push_cast at first l31
    rw [neg_sub] at t1 ⊢
    have th : 55 * log 2 - rest ≤ 17 := by linarith
    generalize 55 * log 2 - rest = t at *
    have tl : 1 / 2 ^ 16 ≤ t := by linarith
    have t0 : 0 < t := by linarith
    have L1 : (1 : ℝ) ≤ L := by linarith [first.1]
    have Lh : (L : ℝ) ≤ 2 ^ 53 := by linarith [first.2]
    have Lh' : L ≤ 2 ^ 53 := by exact_mod_cast Lh
    have second := abs_le.1 (logarithmBelow_near (k := 53) (y := L) (by exact_mod_cast L1) Lh' (by omega))
    have l0 := log_nonneg L1
    have outer := log_near (a := L) (b := 2 ^ 48 * t) (c := 2 ^ 47 * t) (by positivity) (by linarith [first.1]) (by linarith)
    have rel : |(L : ℝ) - 2 ^ 48 * t| / (2 ^ 47 * t) ≤ 1 / 2 ^ 28 := by
      rw [div_le_iff₀ (by positivity), abs_le]
      constructor <;> linarith [first.1, first.2]
    have := abs_le.1 (outer.trans rel)
    rw [log_mul (by positivity) t0.ne', log_pow] at this
    push_cast at second this
    rw [abs_le]
    constructor <;> linarith [second.1, second.2, this.1, this.2]

/-- The table at y is the value at a number within 3 · 2^-24 of y / 2^31, relatively. -/
theorem gumbel_at {y : ℕ} (below : y < 2 ^ 31) : ∃ u : ℝ, |u - (max y 1 : ℕ) / 2 ^ 31| ≤ (3 / 2 ^ 24 * ((max y 1 : ℕ) / 2 ^ 31) : ℝ) ∧
    u < 1 ∧ |(gumbel y : ℝ) / 2 ^ 48 - gumbelValue u| ≤ 1 / 2 ^ 15 := by
  have a := round_near y
  have b := round_near (roundTo24Bits y * (2 ^ 24 - 1))
  have c : roundTo24Bits y ≤ 2 ^ 31 := round_le (j := 7) below.le below (by norm_num)
  have d : roundTo24Bits (roundTo24Bits y * (2 ^ 24 - 1)) ≤ 2 ^ 55 - 2 ^ 31 := round_le (j := 31) (by omega) (by omega) (by norm_num)
  unfold gumbel
  dsimp only
  generalize roundTo24Bits (roundTo24Bits y * (2 ^ 24 - 1)) = r at *
  have range : (2 ^ 24 - 3) * max y 1 ≤ max r (2 ^ 24 - 1) ∧ max r (2 ^ 24 - 1) ≤ (2 ^ 24 + 3) * max y 1 ∧
      0 < max r (2 ^ 24 - 1) ∧ max r (2 ^ 24 - 1) ≤ 2 ^ 55 - 2 ^ 31 := by omega
  generalize max r (2 ^ 24 - 1) = u at *
  generalize max y 1 = z at *
  obtain ⟨l, h, p, top⟩ := range
  refine ⟨u / 2 ^ 55, ?_, ?_, table_near p top⟩
  · have l' : (16777213 : ℝ) * z ≤ u := by exact_mod_cast l
    have h' : (u : ℝ) ≤ 16777219 * z := by exact_mod_cast h
    rw [abs_le]
    constructor <;> linarith
  · rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : u < 2 ^ 55)

/-- The table at an end y of the cell of x, at the distance d. -/
theorem end_near {x y d : ℕ} (range : x ≤ 2 ^ 31 - 2 ^ 19) (near : max y 1 ≤ max x 1 + d ∧ max x 1 ≤ max y 1 + d)
    (small : 2 ^ 10 * d ≤ max x 1 ∧ 2 ^ 10 * d ≤ 2 ^ 31 - max x 1) :
    let U : ℝ := (max x 1 : ℕ) / 2 ^ 31
    |(gumbel y : ℝ) / 2 ^ 48 - gumbelValue U| ≤ 1 / 2 ^ 15 + 4 / 5 / 2 ^ 10 + 101 / 100 * (d / 2 ^ 31 / (U * (1 - U))) := by
  intro U
  obtain ⟨u, close, -, table⟩ := gumbel_at (y := y) (by omega)
  have x1 : (1 : ℝ) ≤ (max x 1 : ℕ) := by exact_mod_cast le_max_right x 1
  have xh : ((max x 1 : ℕ) : ℝ) + 2 ^ 19 ≤ 2 ^ 31 := by exact_mod_cast (by omega : max x 1 + 2 ^ 19 ≤ 2 ^ 31)
  have n1 : ((max y 1 : ℕ) : ℝ) ≤ (max x 1 : ℕ) + d := by exact_mod_cast near.1
  have n2 : ((max x 1 : ℕ) : ℝ) ≤ (max y 1 : ℕ) + d := by exact_mod_cast near.2
  have s1 : (2 : ℝ) ^ 10 * d ≤ (max x 1 : ℕ) := by exact_mod_cast small.1
  have s2 : (2 : ℝ) ^ 10 * d + (max x 1 : ℕ) ≤ 2 ^ 31 := by exact_mod_cast (by omega : 2 ^ 10 * d + max x 1 ≤ 2 ^ 31)
  have e : U = (max x 1 : ℕ) / 2 ^ 31 := rfl
  clear_value U
  generalize ((max x 1 : ℕ) : ℝ) = X at *
  generalize ((max y 1 : ℕ) : ℝ) = Y at *
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have U0 : 0 < U := by linarith
  have V0 : 1 / 2 ^ 12 ≤ 1 - U := by linarith
  have V0' : 0 < 1 - U := by linarith
  obtain ⟨c1, c2⟩ := abs_le.1 close
  have step := value_near (u := u) (w := U) (a := 499 / 500 * U) (b := 499 / 500 * (1 - U)) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have far : |u - U| ≤ d / 2 ^ 31 + 301 / 100 / 2 ^ 24 * U := abs_le.2 ⟨by linarith, by linarith⟩
  have bound : |u - U| / (499 / 500 * U * (499 / 500 * (1 - U))) ≤ 4 / 5 / 2 ^ 10 + 101 / 100 * (d / 2 ^ 31 / (U * (1 - U))) := by
    have p : 0 < U * (1 - U) := by positivity
    have q : (d : ℝ) / 2 ^ 31 = d / 2 ^ 31 / (U * (1 - U)) * (U * (1 - U)) := (div_mul_cancel₀ _ p.ne').symm
    have q0 : 0 ≤ (d : ℝ) / 2 ^ 31 / (U * (1 - U)) := by positivity
    have w := mul_le_mul_of_nonneg_left V0 U0.le
    rw [div_le_iff₀ (by positivity)]
    generalize (d : ℝ) / 2 ^ 31 / (U * (1 - U)) = ratio at *
    have := mul_nonneg q0 p.le
    nlinarith
  have := abs_sub_le ((gumbel y : ℝ) / 2 ^ 48) (gumbelValue u) (gumbelValue U)
  linarith

/-- Near the top of the range the table is small. -/
theorem end_small {y : ℕ} (low : 2 ^ 31 - 2 ^ 19 - 2 ^ 10 ≤ y) (below : y < 2 ^ 31) : (gumbel y : ℝ) / 2 ^ 48 ≤ 3 / 2 := by
  obtain ⟨u, close, lt, table⟩ := gumbel_at below
  have yl : (2 : ℝ) ^ 31 ≤ (max y 1 : ℕ) + 2 ^ 19 + 2 ^ 10 := by exact_mod_cast (by omega : 2 ^ 31 ≤ max y 1 + 2 ^ 19 + 2 ^ 10)
  have two := log_two_gt_d9
  have two' := log_two_lt_d9
  have inner : log (1 - u) ≤ log (2 ^ 11)⁻¹ := log_le_log (by linarith) (by linarith [(abs_le.1 close).1])
  rw [log_inv, log_pow] at inner
  have outer : 2 ≤ log (-log (1 - u)) := by
    rw [le_log_iff_exp_le (by push_cast at inner; linarith), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    have := exp_one_lt_d9
    have := exp_pos 1
    push_cast at inner
    nlinarith
  unfold gumbelValue at table
  linarith [(abs_le.1 table).2]

/-- The cell of k: it holds k and is at most 2^-10 of k wide. -/
theorem cell (k : ℕ) : let unit := 2 ^ (bitLength k - 11)
    k / unit * unit ≤ k ∧ k < k / unit * unit + unit ∧ 2 ^ 10 * (unit - 1) ≤ k := by
  intro unit
  have u : 0 < unit := Nat.two_pow_pos _
  have := Nat.div_add_mod' k unit
  have := Nat.mod_lt k u
  refine ⟨by omega, by omega, ?_⟩
  by_cases small : bitLength k ≤ 11
  · simp [unit, Nat.sub_eq_zero_of_le small]
  have pos : 0 < k := Nat.pos_of_ne_zero fun h => small (by simp [h, bitLength])
  have l := (bitLength_spec pos).1
  rw [show bitLength k - 1 = 10 + (bitLength k - 11) by omega, pow_add] at l
  omega

/-- The mean of two table values, cut to the given bits. -/
theorem mean_cut {bits : ℕ} (few : bits ≤ 48) (a b : ℕ) :
    let mean : ℝ := (a / 2 ^ 48 + b / 2 ^ 48) / 2
    let cut : ℝ := ((a + b) / 2 / 2 ^ (48 - bits) : ℕ) / 2 ^ bits
    cut ≤ mean ∧ mean ≤ cut + 1 / 2 ^ bits := by
  intro mean cut
  have split : (2 : ℝ) ^ 48 = 2 ^ (48 - bits) * 2 ^ bits := by rw [← pow_add]; congr 1; omega
  have p : 0 < 2 * 2 ^ (48 - bits) := by positivity
  have under : (((a + b) / (2 * 2 ^ (48 - bits)) : ℕ) : ℝ) * (2 * 2 ^ (48 - bits)) ≤ a + b := by
    exact_mod_cast Nat.div_mul_le_self (a + b) (2 * 2 ^ (48 - bits))
  have over : (a + b : ℝ) ≤ (((a + b) / (2 * 2 ^ (48 - bits)) : ℕ) + 1) * (2 * 2 ^ (48 - bits)) := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul p).1 (Nat.lt_succ_self ((a + b) / (2 * 2 ^ (48 - bits))))).le
  have e : mean = (a + b) / (2 * 2 ^ (48 - bits)) / 2 ^ bits := by simp only [mean]; rw [split]; field_simp
  simp only [cut]
  rw [e, Nat.div_div_eq_div_mul, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).2 under) (by positivity),
    div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 over) (by positivity)⟩

end FlashProve.NoiseTable
