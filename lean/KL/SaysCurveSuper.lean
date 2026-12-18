-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysCurveSuper.lean: the fixed curves of functions/super follow theirs, up to their clamps. -/
import KL.SaysCurveSilu
import KL.SuperSilu
import KL.SuperF
set_option compiler.extract_closed false
namespace KL.Says
open Spec Super Nemotron

def parts (test : ℤ → ℤ → Bool) : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => false
  | f + 1, a, b => test a b || parts test f a ((a + b) / 2) && parts test f ((a + b) / 2 + 1) b
theorem part_of {test x} : ∀ f a b, parts test f a b → a ≤ x → x ≤ b → ∃ c d, (a ≤ c ∧ c ≤ x ∧ x ≤ d) ∧ test c d
  | 0, _, _, h, _, _ => nomatch h
  | f + 1, a, b, h, l, r => by
    simp only [parts, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ⟨a, b, ⟨le_rfl, l, r⟩, h⟩
    by_cases m : x ≤ (a + b) / 2
    · exact part_of f _ _ h.1 l m
    · obtain ⟨c, d, i, t⟩ := part_of f _ _ h.2 (by omega) r; exact ⟨c, d, by omega, t⟩
theorem greatest_le {s : ℕ → ℤ} {n a b} (h : a ≤ b) : Nat.findGreatest (s · ≤ a) n ≤ Nat.findGreatest (s · ≤ b) n := Nat.findGreatest_mono_left (fun _ k => k.trans h) n

/-! ## Straight pieces -/
def ends (C : Super.Curve) (test : ℤ → ℤ → Bool) (a b : ℤ) : Bool := let i := C.knots.piece a; let s := C.slopes.getD i 0; let y (x : ℤ) := s * ((x - C.knots.start i) / 2 ^ C.cut) + C.constants.getD i 0
  decide (C.knots.piece b = i ∧ 0 ≤ s ∧ C.closer ≤ C.cut) && test (y a) (y b + s)
theorem ends_of {C test a b x} (h : ends C test a b) (l : a ≤ x) (r : x ≤ b) : ∃ lo hi, (lo ≤ C.value x ∧ C.value x ≤ hi) ∧ test lo hi := by
  simp only [ends, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e, s, c⟩, t⟩ := h
  have i : C.knots.piece x = C.knots.piece a := ((greatest_le r).trans e.le).antisymm (greatest_le l)
  refine ⟨_, _, ?_, t⟩; simp only [Curve.value, i]
  generalize C.slopes.getD _ 0 = S at *; generalize C.knots.start _ = z
  have m {u v} (h : u ≤ v) : S * ((u - z) / 2 ^ C.cut) ≤ S * ((v - z) / 2 ^ C.cut) := mul_le_mul_of_nonneg_left (Int.ediv_le_ediv (two_pow_pos _) (by omega)) s
  have k0 := Int.ediv_nonneg (Int.emod_nonneg (x - z) (two_pow_pos C.cut).ne') (two_pow_pos (C.cut - C.closer)).le
  have k1 : (x - z) % 2 ^ C.cut / 2 ^ (C.cut - C.closer) ≤ 2 ^ C.closer :=
    Int.ediv_le_of_le_mul (two_pow_pos _) (by rw [← pow_add, Nat.add_sub_cancel' c]; exact (Int.emod_lt_of_pos _ (two_pow_pos _)).le)
  have j := Int.ediv_nonneg s (two_pow_pos C.closer).le
  have := mul_nonneg j k0; have := (mul_le_mul_of_nonneg_left k1 j).trans (Int.ediv_mul_le S (two_pow_pos _).ne')
  have := m l; have := m r; omega
theorem level {C : Super.Curve} {a x : ℤ} (h : x ≤ a ∧ C.knots.piece a = 0 ∨ a ≤ x ∧ C.knots.piece a = C.knots.last) (s : C.slopes.getD (C.knots.piece a) 0 = 0) : C.value x = C.value a := by
  have : C.knots.piece x = C.knots.piece a := h.elim (fun h => (greatest_le h.1).antisymm (h.2.le.trans (Nat.zero_le _))) fun h => ((Nat.findGreatest_le _).trans h.2.ge).antisymm (greatest_le h.1)
  simp only [Curve.value, this, s, zero_mul, Int.zero_ediv]
def scoreOk (_ : Unit) : Bool := let l := sigmoidLow (2 ^ 33); let h := sigmoidHigh (2 ^ 33)
  shareSpan 30 (sigmoid.value (-2 ^ 37)) 0 (h (-2 ^ 37)) && shareSpan 30 (sigmoid.value (2 ^ 37)) (l (2 ^ 37)) (2 ^ 30) &&
    parts (fun a b => ends sigmoid (fun lo hi => shareSpan 30 lo (l a) (h b) && shareSpan 30 hi (l a) (h b)) a b) 20 (-2 ^ 37) (2 ^ 37 - 1)
theorem score_of (h : scoreOk ()) : IsSigmoid 30 sigmoid.value := by
  simp only [scoreOk, Bool.and_eq_true] at h
  refine ⟨(2 ^ 33 : ℕ), by norm_num, fun x => ?_⟩
  have m {a b : ℤ} (h : a ≤ b) : (a : ℝ) / (2 ^ 33 : ℕ) ≤ b / (2 ^ 33 : ℕ) := by gcongr
  rw [neg_div]
  by_cases l : x ≤ -2 ^ 37
  · rw [level (.inl ⟨l, by decide +kernel⟩) (by decide +kernel)]; exact share_span h.1.1 (sigmoid_range _).1 (le_high (m l))
  by_cases r : 2 ^ 37 ≤ x
  · rw [level (.inr ⟨r, by decide +kernel⟩) (by decide +kernel)]; exact share_span h.1.2 (low_le (m r)) (sigmoid_range _).2
  obtain ⟨a, b, i, t⟩ := part_of (x := x) _ _ _ h.2 (by omega) (by omega)
  obtain ⟨lo, hi, j, t⟩ := ends_of t i.2.1 i.2.2
  refine share_span ?_ (low_le (m i.2.1)) (le_high (m i.2.2))
  simp only [shareSpan, Bool.and_eq_true, decide_eq_true_eq] at t ⊢; omega

/-! ## A key's weight -/
open Attention in
def fallingOk (_ : Unit) : Bool := (List.range 1921).all fun y => expRun 163000 1024 1920 (falling 0) (falling (1024 * y + 1)) y
open Attention in
theorem falling_of (h : fallingOk ()) : IsExp falling := by
  refine exp_runs (n := 163000) (g := 1024) (N := 1920) (by norm_num) (by norm_num) (by decide +kernel) fun x => ?_
  convert List.all_eq_true.1 h (min (x / 1024) 1920) (List.mem_range.2 (by omega)) using 2
  have s : ∀ i ≤ 16, steps.start i = if i = 0 then 0 else 1 + 131072 * (i - 1 : ℕ) := by decide +kernel
  have p (z : ℕ) : steps.piece (z + 1) = min (z / 131072 + 1) 16 := Nat.findGreatest_eq_iff.2 ⟨min_le_right _ _, fun _ => by rw [s _ (by omega), if_neg (by omega)]; omega,
    fun i a (b : i ≤ 16) => by rw [s _ b, if_neg (by omega)]; omega⟩
  have q := p (1024 * min (x / 1024) 1920); rw [Nat.cast_mul, Nat.cast_ofNat] at q
  simp only [falling, p, q]
  by_cases i : x / 1024 < 1920
  · rw [show 1024 * min (x / 1024) 1920 / 131072 = x / 131072 by omega, s _ (by omega), if_neg (by omega)]
    generalize h1 : (x + 1 - _ : ℤ) / 2 ^ 10 % 2 ^ 7 = u; generalize h2 : (1024 * _ + 1 - _ : ℤ) / 2 ^ 10 % 2 ^ 7 = v
    rw [show u = v by omega]
  · rw [min_eq_right (by omega), min_eq_right (b := 16) (by omega)]; simp [Attention.coarse]

/-! ## SiLU, up to where it turns level -/
def slopeAt (S : Silu) (a : ℤ) (f : ℤ × ℤ → ℤ) : ℤ := let r := S.run (S.found a); weigh (bit (S.past a)) r.width (r.more.map f)
def siluPart (S : Silu) (n : ℕ) (R a b : ℤ) : Bool := let r := S.run (S.found a); let Q : ℤ := 2 ^ S.cut; let T : ℤ := 2 ^ S.slope; let J : ℤ := 2 ^ (S.slope - 1)
  let slope := r.slope + slopeAt S a (·.1); let d := -Q * (slope * (r.zero + slopeAt S a (·.2))); let w := Q * (|slope| + 2 * T + 2 ^ S.shift)
  R < a || decide (S.found b = S.found a ∧ S.past b / 2 ^ r.width = S.past a / 2 ^ r.width) &&
    cover T n R (slope + J - T) (d - w) (d + w) 64 a (min b R) && cover T n R (slope - J) (d - (slope - J) - w) (d - (slope - J) + w) 64 (a + 1) (min b R + 1)
def clampedOk (S : Silu) (n : ℕ) : Bool := let R := (2 ^ S.cut * S.most - 1).toNat
  decide ((64 * 1 ≤ n ∧ 7 * n ≤ 2 * (1 * R)) ∧ R < 2 ^ 40) && meansOk S.value 1 n (2 ^ S.cut * 2 ^ S.shift) (2 ^ S.slope * n) && parts (siluPart S n R) 40 0 (2 ^ 40 - 1)
theorem clamped_of {S : Silu} {n} (ok : S.sized) (h : clampedOk S n) : IsSilu S.value (2 ^ S.cut * S.most - 1).toNat (2 ^ S.cut * S.most - 1).toNat := by
  simp only [clampedOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, R⟩, m⟩, h⟩ := h
  have n0 : 0 < n := by omega
  refine silu_parts (by positivity) (by positivity) Nat.one_pos hn m fun x hx => ?_
  have lt : ¬2 ^ S.cut * S.most ≤ x := by rw [abs_le] at hx; omega
  generalize (2 ^ S.cut * S.most - 1).toNat = N at *
  have z : 0 ≤ Super.size x ∧ Super.size x ≤ N := by rw [abs_le] at hx; unfold Super.size; split_ifs <;> omega
  obtain ⟨a, b, i, t⟩ := part_of _ _ _ h z.1 (by omega)
  simp only [siluPart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨⟨⟨f, p⟩, up⟩, down⟩ := t.resolve_left (by omega)
  have sa : Super.size a = a := if_neg (by omega)
  have sb : Super.size b = b := if_neg (by omega)
  have e : S.found x = S.found a := le_antisymm (f ▸ greatest_le (sb.symm ▸ i.2.2)) (greatest_le (sa.symm ▸ i.2.1))
  have k (g) : weigh (bit (S.past x)) (S.run (S.found a)).width ((S.run (S.found a)).more.map g) = slopeAt S a g := weigh_congr _ fun k _ => by
    rw [← bit_div, ← bit_div]; congr 1; simp only [Silu.past, e, f, sa, sb] at p ⊢
    exact le_antisymm (le_trans (Int.ediv_le_ediv (two_pow_pos _) (by omega)) p.le) (Int.ediv_le_ediv (two_pow_pos _) (by omega))
  have v : S.value x = near (S.fine x) S.shift := by rw [Silu.value, if_neg lt]
  have u := Silu.under_le ok x; have J1 := two_pow_le (Nat.sub_le S.slope 1); have J0 := two_pow_pos (S.slope - 1)
  simp only [Silu.fine, e, k, near] at v
  have q := two_pow_pos S.cut; have g := two_pow_pos S.shift; have T0 := two_pow_pos S.slope
  rw [Nat.cast_one, one_mul, one_mul, Int.cast_mul (2 ^ S.slope), Int.cast_natCast]
  generalize (2 : ℤ) ^ S.cut = Q at *; generalize (2 : ℤ) ^ S.shift = G at *; generalize (2 : ℤ) ^ (S.slope - 1) = J at *; generalize (2 : ℤ) ^ S.slope = T at *
  generalize _ + slopeAt S a (·.1) = s at *; generalize _ + slopeAt S a (·.2) = o at *
  have r0 := Int.emod_nonneg (Super.size x) q.ne'; have r1 := (Int.emod_lt_of_pos (Super.size x) q).le; have w := Int.mul_ediv_add_emod (Super.size x) Q
  obtain ⟨F, hF⟩ : ∃ F, F = s * (Super.size x / Q - o) + (if x < 0 then -1 else 1) * (J * (Super.size x / Q) + S.under x) := ⟨_, rfl⟩
  rw [← hF] at v
  have c0 := Int.emod_nonneg (F + G / 2) g.ne'; have c1 := Int.emod_lt_of_pos (F + G / 2) g; have c := Int.mul_ediv_add_emod (F + G / 2) G
  have stair (r y d : ℤ) (hr : |r| ≤ |s| + T) (hy : |y| ≤ T + G) : d - Q * (|s| + 2 * T + G) ≤ d + (Q * y - r * (Super.size x % Q)) ∧ d + (Q * y - r * (Super.size x % Q)) ≤ d + Q * (|s| + 2 * T + G) := by
    have := abs_le.1 (abs_mul_le hr (abs_le.2 ⟨by omega, r1⟩)); rw [abs_le] at hy; constructor <;> nlinarith [hy.1, hy.2]
  have := le_abs_self s; have := neg_abs_le s
  by_cases t : x < 0 <;> simp only [t, if_true, if_false] at hF
  · exact (band_of (u := Super.size x + 1) T0 (stair (s - J) (G / 2 - (F + G / 2) % G - S.under x) _ (by rw [abs_le]; omega) (by rw [abs_le]; omega)) _ _ _ (by omega) (by omega) (by omega) down).near T0 n0 (mul_pos q g)
      (.inr ⟨by simp [Super.size, t], by rw [v]; linear_combination (s - J) * w + Q * c + Q * hF⟩)
  · exact (band_of (u := Super.size x) T0 (stair (s + J) (G / 2 - (F + G / 2) % G + S.under x) _ (by rw [abs_le]; omega) (by rw [abs_le]; omega)) _ _ _ i.1 i.2.1 (by omega) up).near T0 n0 (mul_pos q g)
      (.inl ⟨by simp [Super.size, t], by rw [v]; linear_combination (s + J) * w + Q * c + Q * hF⟩)
def silusOk (_ : Unit) : Bool := [(plainX, 30), (finerX, 30), (bcSilu, 30), (plainZ, 19), (finerZ, 19)].all fun q => clampedOk q.1 (2 ^ q.2)
theorem silus_of (h : silusOk ()) : ∀ S ∈ [plainX, finerX, bcSilu, plainZ, finerZ], IsSilu S.value (2 ^ S.cut * S.most - 1).toNat (2 ^ S.cut * S.most - 1).toNat := by
  simp only [silusOk, List.all_cons, Bool.and_eq_true, List.forall_mem_cons] at h ⊢
  refine ⟨clamped_of ?_ h.1, clamped_of ?_ h.2.1, clamped_of ?_ h.2.2.1, clamped_of ?_ h.2.2.2.1, clamped_of ?_ h.2.2.2.2.1, nofun⟩
  exacts [(Silu.all_ok.1 false).1, (Silu.all_ok.1 true).1, Silu.all_ok.2.1.1, (Silu.all_ok.2.2 false).1, (Silu.all_ok.2.2 true).1]

/-! ## The squared rectifier, up to 255 units -/
theorem square_near {p s a U K : ℤ} (u : 0 < U) (k : 16 ≤ K) (h : p = 0 ∧ 2 * a ≤ 2 * K * U ∨ 1 ≤ p ∧ (0 ≤ s ∧ s < 2 * K) ∧ |2 * a - 2 * U * (2 * K * p - K + s)| ≤ U) :
    |(p * (K * (p - 1) + s) : ℤ) / K - (max a 0 / (2 * K * U) : ℝ) ^ 2| ≤ 1 / 3 + |(a / (2 * K * U) : ℝ)| / 16 := by
  have u : (0 : ℝ) < U := by exact_mod_cast u
  have k : (16 : ℝ) ≤ K := by exact_mod_cast k
  have D : (0 : ℝ) < 2 * K * U := by positivity
  rw [Int.cast_max, Int.cast_zero, ← max_div_div_right D.le, zero_div]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, a = t * (2 * K * U) := ⟨_, (div_mul_cancel₀ _ D.ne').symm⟩
  rw [ht, mul_div_cancel_right₀ _ D.ne']; have := abs_nonneg t
  rcases h with ⟨rfl, h⟩ | ⟨p1, s1, h⟩
  · have h : 2 * (a : ℝ) ≤ 2 * K * U := by exact_mod_cast h
    have : t ≤ 1 / 2 := le_of_mul_le_mul_right (by linarith) D
    have a := le_max_right t 0; have b : max t 0 ≤ 1 / 2 := max_le this (by norm_num)
    rw [zero_mul, Int.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; nlinarith
  · have p1 : (1 : ℝ) ≤ p := by exact_mod_cast p1
    have s1 : (0 : ℝ) ≤ s ∧ (s : ℝ) < 2 * K := by exact_mod_cast s1
    have h : |2 * (a : ℝ) - 2 * U * (2 * K * p - K + s)| ≤ U := by exact_mod_cast h
    obtain ⟨d, hd⟩ : ∃ d : ℝ, s = (d + 1 / 2) * (2 * K) := ⟨s / (2 * K) - 1 / 2, by field_simp; ring⟩
    have d1 : -(1 / 2) ≤ d ∧ d ≤ 1 / 2 := by constructor <;> nlinarith [s1.1, s1.2]
    rw [ht, hd, show 2 * (t * (2 * K * U)) - 2 * U * (2 * K * p - K + (d + 1 / 2) * (2 * K)) = (t - p - d) * (4 * K) * U by ring, abs_le] at h
    have e : -(1 / 64) ≤ t - p - d ∧ t - p - d ≤ 1 / 64 := by
      have a : -1 ≤ (t - p - d) * (4 * K) := le_of_mul_le_mul_right (by linarith [h.1]) u
      have b : (t - p - d) * (4 * K) ≤ 1 := le_of_mul_le_mul_right (by linarith [h.2]) u
      constructor <;> nlinarith
    have t0 : 0 ≤ t := by linarith [d1.1, e.1]
    push_cast; rw [hd, show (p * (K * (p - 1) + (d + 1 / 2) * (2 * K)) / K : ℝ) = p * p + 2 * p * d by field_simp; ring, max_eq_left t0, abs_of_nonneg t0, abs_le]
    obtain ⟨y, rfl⟩ : ∃ y, t = p + d + y := ⟨t - p - d, by ring⟩
    have e : -(1 / 64) ≤ y ∧ y ≤ 1 / 64 := by constructor <;> linarith [e.1, e.2]
    constructor <;> nlinarith [d1.1, d1.2, e.1, e.2, sq_nonneg (d + y)]
theorem rectify_square : IsSquared (rectify 12 5) (255 * 2 ^ 12) ∧ IsSquared (rectify 13 6) (255 * 2 ^ 13) := by
  refine ⟨⟨2 * (16 : ℤ) * (128 : ℤ), (16 : ℤ), by norm_num, by norm_num, by norm_num, fun x h => square_near (by norm_num) (by norm_num) ?_⟩,
    2 * (32 : ℤ) * (128 : ℤ), (32 : ℤ), by norm_num, by norm_num, by norm_num, fun x h => square_near (by norm_num) (by norm_num) ?_⟩ <;> rw [abs_le] <;> omega
end KL.Says
