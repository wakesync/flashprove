-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PrimeTest.lean: a prime passes the test at every base, an odd composite at half of them at most. -/
import KL.Prime
namespace KL
open Finset

theorem twos_spec (n : ℕ) (h : n ≠ 0) : ∃ d, d % 2 = 1 ∧ n = 2 ^ twos n * d := by
  fun_induction twos n with
  | case1 n g ih =>
    obtain ⟨d, h1, h2⟩ := ih (by omega)
    refine ⟨d, h1, ?_⟩
    rw [pow_succ', mul_assoc, ← h2]; omega
  | case2 n g => exact ⟨n, by omega, by simp⟩
theorem cast_pred {c : ℕ} (h : 1 < c) : ((c - 1 : ℕ) : ZMod c) = -1 := by rw [Nat.cast_sub h.le, ZMod.natCast_self]; simp
theorem cast_inj {c x y : ℕ} (hx : x < c) (hy : y < c) : (x : ZMod c) = y ↔ x = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem climbs_iff {c : ℕ} (h : 1 < c) : ∀ s x, x < c → (climbs c s x ↔ ∃ j < s, (x : ZMod c) ^ 2 ^ j = -1)
  | 0, _, _ => by simp [climbs]
  | s + 1, x, hx => by
    rw [climbs, Bool.or_eq_true, climbs_iff h s _ (Nat.mod_lt _ (by omega)), Nat.exists_lt_succ_left, beq_iff_eq, ← cast_inj hx (by omega), cast_pred h]
    simp only [ZMod.natCast_mod, ← pow_two, Nat.cast_pow, ← pow_mul, ← pow_succ', pow_zero, pow_one]
theorem strong_iff {c : ℕ} (h : 1 < c) : ∃ s d, d % 2 = 1 ∧ c - 1 = 2 ^ s * d ∧
    ∀ b, strong c b ↔ (b : ZMod c) ^ d = 1 ∨ ∃ j < s, ((b : ZMod c) ^ d) ^ 2 ^ j = -1 := by
  obtain ⟨d, h1, h2⟩ := twos_spec (c - 1) (by omega)
  refine ⟨_, d, h1, h2, fun b => ?_⟩
  have h3 : (c - 1) / 2 ^ twos (c - 1) = d := Nat.div_eq_of_eq_mul_right (by positivity) h2
  have h4 := Nat.mod_lt (b ^ d) (show 0 < c by omega)
  simp only [strong, h3, powMod_eq]
  rw [Bool.or_eq_true, climbs_iff h _ _ h4, beq_iff_eq, ← cast_inj h4 h, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
theorem root_of_one {F : Type} [Field F] : ∀ (s : ℕ) (x : F), x ^ 2 ^ s = 1 → x = 1 ∨ ∃ j < s, x ^ 2 ^ j = -1
  | 0, x, h => .inl (by simpa using h)
  | s + 1, x, h => by
    rw [pow_succ, pow_mul] at h
    rcases sq_eq_one_iff_of_ne_zero'.1 h with h | h
    · exact (root_of_one s x h).imp_right fun ⟨j, hj, e⟩ => ⟨j, by omega, e⟩
    · exact .inr ⟨s, by omega, h⟩
where sq_eq_one_iff_of_ne_zero' {y : F} : y ^ 2 = 1 ↔ y = 1 ∨ y = -1 := by rw [pow_two, mul_self_eq_one_iff]
theorem strong_prime {c b : ℕ} (h : c.Prime) (h0 : 0 < b) (hb : b < c) : strong c b := by
  have := Fact.mk h
  obtain ⟨s, d, -, e, iff⟩ := strong_iff h.one_lt
  refine (iff b).2 (root_of_one s _ ?_)
  rw [← pow_mul, mul_comm, ← e]
  exact ZMod.pow_card_sub_one_eq_one fun g => h0.ne' ((cast_inj hb h.pos).1 (g.trans Nat.cast_zero.symm))

section
variable {R : Type} [CommRing R]
theorem half_of_witness [Fintype R] [DecidableEq R] [Nontrivial R] {m : ℕ} (hm : m ≠ 0) {w w' : R} (unit : w' * w = 1) (h1 : w ^ m ≠ 1) (h2 : w ^ m ≠ -1) :
    2 * #{b : R | b ^ m = 1 ∨ b ^ m = -1} + 1 ≤ Fintype.card R := by
  set S : Finset R := {b | b ^ m = 1 ∨ b ^ m = -1}
  have mem {b} : b ∈ S ↔ b ^ m = 1 ∨ b ^ m = -1 := by simp [S]
  have inj : Function.Injective (w * ·) := fun a b e => by
    have := congrArg (w' * ·) e
    simpa [← mul_assoc, unit] using this
  have zero : 0 ∉ S := by simp [mem, hm]
  have apart : Disjoint S (S.image (w * ·)) := disjoint_right.2 fun a ha hS => by
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    rw [mem, mul_pow] at hS
    rcases mem.1 hb with e | e <;> simp [e, h1, h2, neg_eq_iff_eq_neg] at hS
  have := card_le_univ (insert 0 (S ∪ S.image (w * ·)))
  rw [card_insert_of_notMem, card_union_of_disjoint apart, card_image_of_injective _ inj] at this
  · omega
  · rw [mem_union, mem_image]
    rintro (g | ⟨b, hb, g⟩)
    · exact zero g
    · exact zero (inj (g.trans (mul_zero w).symm) ▸ hb)
theorem split_pow {e a : R} (he : e * e = e) : ∀ m : ℕ, (e * a + (1 - e)) ^ m = e * a ^ m + (1 - e)
  | 0 => by simp
  | m + 1 => by rw [pow_succ, split_pow he m]; linear_combination (a ^ m * a - a ^ m - a + 1) * he
theorem flat_pow {t : R} (ht : t * t = 0) : ∀ m : ℕ, (1 + t) ^ m = 1 + m * t
  | 0 => by simp
  | m + 1 => by rw [pow_succ, flat_pow ht m]; push_cast; linear_combination (m : R) * ht
theorem sign_up {x : R} {j k : ℕ} (h : x ^ 2 ^ j = -1) (hk : j ≤ k) : x ^ 2 ^ k = 1 ∨ x ^ 2 ^ k = -1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_mul, h]; exact neg_one_pow_eq_or R _
end

/-- All bases that pass lie where b ^ m is 1 or -1, and some unit doesn't. -/
theorem witness {c : ℕ} (h : 1 < c) (odd : c % 2 = 1) (no : ¬ c.Prime) : ∃ m ≠ 0, ∃ w w' : ZMod c, w' * w = 1 ∧ w ^ m ≠ 1 ∧ w ^ m ≠ -1 ∧
    ∀ b, strong c b → (b : ZMod c) ^ m = 1 ∨ (b : ZMod c) ^ m = -1 := by
  classical
  obtain ⟨s, d, hd, e, iff⟩ := strong_iff h
  obtain ⟨p, hp, v, hv⟩ := Nat.exists_prime_and_dvd h.ne'
  have p2 := hp.two_le
  have v2 : 2 ≤ v := by
    rcases v with _ | _ | v
    · omega
    · exact absurd (by simpa [hv] using hp) no
    · omega
  have ne {a : ℕ} (h0 : 0 < a) (ha : a < c) : (a : ZMod c) ≠ 0 := fun g => h0.ne' ((cast_inj ha (by omega)).1 (g.trans Nat.cast_zero.symm))
  have p0 := ne hp.pos (by nlinarith)
  have v0 := ne (a := v) (by omega) (by nlinarith)
  have pv : (p : ZMod c) * v = 0 := by rw [← Nat.cast_mul, ← hv, ZMod.natCast_self]
  have two : ((c / 2 + 1 : ℕ) : ZMod c) * 2 = 1 := by
    rw [← Nat.cast_two (R := ZMod c), ← Nat.cast_mul, show (c / 2 + 1) * 2 = c + 1 by omega]; simp
  generalize ((c / 2 + 1 : ℕ) : ZMod c) = u at two
  have up (k) (hk : ∀ j < s, ∀ b : ZMod c, (b ^ d) ^ 2 ^ j = -1 → j ≤ k) (b) (hb : strong c b) :
      (b : ZMod c) ^ (2 ^ k * d) = 1 ∨ (b : ZMod c) ^ (2 ^ k * d) = -1 := by
    rw [mul_comm, pow_mul]
    rcases (iff b).1 hb with g | ⟨j, hj, g⟩
    · simp [g]
    · exact sign_up g (hk j hj _ g)
  by_cases hpv : p ∣ v
  · obtain ⟨r, hr⟩ := hpv
    have vv : (v : ZMod c) * v = 0 := by
      have : (v : ZMod c) = p * r := by rw [hr, Nat.cast_mul]
      linear_combination r * pv + v * this
    refine ⟨c - 1, by omega, 1 + v, 1 - v, by linear_combination -vv, ?_, ?_, e ▸ up s fun j hj _ _ => hj.le⟩ <;> rw [flat_pow vv, cast_pred h] <;> intro g
    · exact v0 (by linear_combination -g)
    · exact v0 (by linear_combination u * v * g + u * vv - v * two)
  · obtain ⟨x, y, bez⟩ := Nat.Coprime.cast (R := ZMod c) ((Nat.Prime.coprime_iff_not_dvd hp).2 hpv)
    have he : x * p * (x * p) = x * p := by linear_combination x * p * bez - x * y * pv
    let P (j : ℕ) := ∃ a : ZMod c, (a ^ d) ^ 2 ^ j = -1
    obtain ⟨a, ha⟩ : P (Nat.findGreatest P s) := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) ⟨-1, by simp [Odd.neg_one_pow (Nat.odd_iff.2 hd)]⟩
    have := up _ fun j hj b g => Nat.le_findGreatest (P := P) hj.le ⟨b, g⟩
    rw [← pow_mul, mul_comm] at ha
    have m0 : 2 ^ Nat.findGreatest P s * d ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
    generalize 2 ^ Nat.findGreatest P s * d = m at *
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0
    refine ⟨_, m0, x * p * a + (1 - x * p), x * p * -a ^ m + (1 - x * p), ?_, ?_, ?_, this⟩
    · linear_combination (1 - a + a ^ m - a ^ (m + 1)) * he - x * p * ha
    · rw [split_pow he, ha]; intro g
      exact p0 (by linear_combination -p * bez + y * pv - p * u * g - x * p * p * two)
    · rw [split_pow he, ha]; intro g
      exact v0 (by linear_combination x * pv + v * u * g - v * (1 - x * p) * two)
theorem strong_half {c : ℕ} (h : 1 < c) (odd : c % 2 = 1) (no : ¬ c.Prime) : 2 * #{v ∈ range (c - 1) | strong c (1 + v)} ≤ c - 1 := by
  have := Fact.mk h
  obtain ⟨m, m0, w, w', unit, h1, h2, all⟩ := witness h odd no
  have half := half_of_witness m0 unit h1 h2
  rw [ZMod.card] at half
  refine le_trans (Nat.mul_le_mul_left 2 (card_le_card_of_injOn (fun v => ((1 + v : ℕ) : ZMod c)) (fun v hv => ?_) fun v hv v' hv' e => ?_)) (Nat.le_sub_one_of_lt half)
  · exact mem_filter.2 ⟨mem_univ _, all _ (mem_filter.1 hv).2⟩
  · have := mem_range.1 (mem_filter.1 hv).1
    have := mem_range.1 (mem_filter.1 hv').1
    have := (cast_inj (by omega) (by omega)).1 e
    omega
end KL
