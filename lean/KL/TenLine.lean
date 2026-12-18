-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenLine.lean: the lengths of a norm's output, and sums on features under a cap (after IntsFillLine). -/
import KL.TenBounds
import KL.IntsFillLine
namespace KL.Ten
open Finset Function Spec
open Ints hiding Norm Input sixteenths
variable {K : Coding} {n V : ℕ → ℤ} {L : ℤ} {N : Norm} {b : ℕ}
theorem Dims.root_nonneg [Dims] : 0 ≤ Dims.root := Nat.cast_nonneg _
/-- A row of inputs, no longer than this around their middle. -/
def Input [Dims] (K : Coding) (L : ℤ) (n : ℕ → ℤ) : Prop := (∀ c < Dims.width, 0 ≤ n c ∧ n c < 2 ^ K.bits) ∧ ∑ c ∈ range Dims.width, (n c - 2 ^ (K.bits - 1)) ^ 2 ≤ L ^ 2
def Coding.of (K : Coding) (i : ℕ) (n : ℤ) : ℕ → ℤ := Code.feature (K.parts.getD i []) n
theorem two_gauges : ∀ n : ℕ, n < 1024 → let f := Coding.two.of 0 n; let u := 512 * f 0 - 97 * (n - 512); 512 * f 1 = -124 * (n - 512) + 4 * u ∧ |u| ≤ 640 := by decide +kernel
theorem three_gauges : ∀ n : ℕ, n < 512 → let f := Coding.three.of 0 n; let g := Coding.three.of 1 n; let u := 256 * (f 1 - f 0) + 120 * (n - 256) - 256 * 88; let v := 256 * (g 1 - g 0) + 88 * n
    (256 * f 0 = 16 * (n - 256) - 256 * 80 + 2 * u ∧ 256 * f 2 = 32 * (n - 256) + 256 * 96 + 4 * u ∧ -240 ≤ u ∧ u ≤ 120) ∧ 256 * g 0 = 80 * n + 2 * v ∧ 256 * g 2 = -96 * n + 4 * v ∧ -144 ≤ v ∧ v ≤ 312 := by decide +kernel
theorem Coding.sizes [Dims] (K : Coding) : K.gauge.length = K.features ∧ K.columns * K.parts.length = Dims.width ∧ 0 < K.columns ∧ 0 < K.features ∧ K.features ≤ 3 ∧ 9 ≤ K.bits ∧ K.bits ≤ 14 ∧ 0 ≤ K.off := by have := K.axes; have := K.off_nonneg; omega
/-- A column's features are multiples of the gauge's rows. -/
theorem Input.column [Dims] (h : Input K L n) {c} (hc : c < K.columns) : ∃ m : ℕ → ℤ, (∀ j < K.features, 64 * 2 ^ (K.bits - 1) * K.feature n j c = ∑ a ∈ range K.features, m a * (K.gauge.getD a []).getD j 0) ∧
    ∑ a ∈ range K.features, m a ^ 2 ≤ 4096 * (∑ i ∈ range K.parts.length, (n (K.columns * i + c) - 2 ^ (K.bits - 1)) ^ 2 + K.off) := by
  have old {code G off m} (g : Gauges code G off m) (h : 0 ≤ n c ∧ n c < 2048) : ∃ m : ℕ → ℤ, (∀ j < code.length, 65536 * code.feature (n c) j = ∑ a ∈ range code.length, m a * (G.getD a []).getD j 0) ∧
      ∑ a ∈ range code.length, m a ^ 2 ≤ 4096 * ((n c - 1024) ^ 2 + off) := ⟨_, Int.toNat_of_nonneg h.1 ▸ g.2 (n c).toNat (by omega)⟩
  cases K
  · have r : 0 ≤ n c ∧ n c < 1024 := h.1 c hc
    have g := two_gauges (n c).toNat (by omega)
    rw [Int.toNat_of_nonneg r.1] at g
    refine ⟨fun a => if a = 0 then 64 * (n c - 512) else 512 * Coding.two.of 0 (n c) 0 - 97 * (n c - 512), fun j (m : j < 2) => ?_, ?_⟩
    · rw [show Coding.two.feature n j c = Coding.two.of 0 (n c) j by simp [Coding.feature, Coding.of, Coding.parts]]
      interval_cases j <;> simp [Coding.features, Coding.bits, Coding.gauge, sum_range_succ] <;> linarith [g.1]
    · have := abs_le.1 g.2
      simp [Coding.features, Coding.bits, Coding.parts, Coding.off, sum_range_succ]; nlinarith
  · replace hc : c < Dims.width / 2 := hc
    have r : 0 ≤ n c ∧ n c < 512 := h.1 c (by omega); have r' : 0 ≤ n (Dims.width / 2 + c) ∧ n (Dims.width / 2 + c) < 512 := h.1 (Dims.width / 2 + c) (by omega)
    have g := (three_gauges (n c).toNat (by omega)).1; have g' := (three_gauges (n (Dims.width / 2 + c)).toNat (by omega)).2
    rw [Int.toNat_of_nonneg r.1] at g; rw [Int.toNat_of_nonneg r'.1] at g'
    generalize hu : _ - (256 * 88 : ℤ) = u at g; generalize hv : _ + 88 * n _ = v at g'
    refine ⟨fun a => if a = 0 then 64 * (n c - 256) else if a = 1 then 64 * (n (Dims.width / 2 + c) - 256) else u + v, fun j (m : j < 3) => ?_, ?_⟩
    · rw [show Coding.three.feature n j c = Coding.three.of 0 (n c) j + Coding.three.of 1 (n (Dims.width / 2 + c)) j by simp [Coding.feature, Coding.of, Coding.parts, Coding.columns, sum_range_succ]]
      interval_cases j <;> simp [Coding.features, Coding.bits, Coding.gauge, sum_range_succ] <;> omega
    · simp [Coding.features, Coding.bits, Coding.parts, Coding.off, Coding.columns, sum_range_succ]; nlinarith
  · simpa [Coding.feature, Coding.parts, Coding.bits] using! old fine_gauges (h.1 c hc)
  · simpa [Coding.feature, Coding.parts, Coding.bits] using! old finest_gauges (h.1 c hc)
  · have b (j) (m : j < 2) := abs_le.1 (Coding.abs_feature (K := .split) n m c)
    refine ⟨(2 ^ 19 * Coding.split.feature n · c), fun j (m : j < 2) => by interval_cases j <;> simp [Coding.features, Coding.bits, Coding.gauge, sum_range_succ], ?_⟩
    have := b 0 (by omega); have := b 1 (by omega)
    simp [Coding.features, Coding.parts, Coding.off, sum_range_succ]; nlinarith [sq_nonneg (n c - 2 ^ (Coding.split.bits - 1))]
theorem Input.gauges [Dims] (h : Input K L n) : ∃ m : ℕ → ℕ → ℤ, (∀ w, 64 * 2 ^ (K.bits - 1) * line K n w = ∑ a ∈ range K.features, ∑ c ∈ range K.columns, m a c * gauged K.gauge w a c) ∧
    ∑ a ∈ range K.features, ∑ c ∈ range K.columns, m a c ^ 2 ≤ 4096 * (L ^ 2 + K.columns * K.off) := by
  choose! m p q using fun c => h.column (c := c)
  refine ⟨fun a c => m c a, fun w => ?_, ?_⟩
  · rw [line, sum_comm, mul_sum, sum_comm (t := range K.columns)]
    refine sum_congr rfl fun c hc => ?_
    simp only [gauged, K.sizes.1, mul_sum, ← mul_assoc]
    rw [sum_comm]; exact sum_congr rfl fun j hj => by rw [p c (mem_range.1 hc) j (mem_range.1 hj), sum_mul]
  · rw [sum_comm]
    refine (sum_le_sum fun c hc => q c (mem_range.1 hc)).trans ?_
    have e : ∑ c ∈ range K.columns, ∑ i ∈ range K.parts.length, (n (K.columns * i + c) - 2 ^ (K.bits - 1)) ^ 2 = ∑ c ∈ range Dims.width, (n c - 2 ^ (K.bits - 1)) ^ 2 := by
      rw [sum_comm]; cases K <;> simp only [Coding.parts, Coding.columns, List.length_cons, List.length_nil, sum_range_succ _ 1, zero_add, sum_range_one, mul_zero, mul_one]
      rw [← sum_range_add (fun c => (n c - 2 ^ (Coding.three.bits - 1)) ^ 2), show Dims.width / 2 + Dims.width / 2 = Dims.width by have := Dims.sizes.1; omega]
    rw [← mul_sum, sum_add_distrib, e, sum_const, card_range, nsmul_eq_mul]; linarith [h.2]
theorem Input.line [Dims] {cap A} {w : List ℕ → ℤ} (hn : Input K L n) (hw : Capped K.gauge K.columns cap w) (hA : 0 ≤ A) (h : (L ^ 2 + K.columns * K.off) * cap ≤ (A * 2 ^ (K.bits - 1)) ^ 2) : |line K n w| ≤ A := by
  obtain ⟨m, e, s⟩ := hn.gauges
  replace e := e w
  rw [Capped, K.sizes.1] at hw
  simp only [← sum_product'] at e s hw
  have u := (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul s hw (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans s))
  rw [← e] at u
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left (a := (2 ^ (K.bits - 1)) ^ 2) (by linarith) (by positivity)) hA
/-- The bound on the length of the next matrices' input. -/
def Norm.reach [Dims] (N : Norm) : ℤ := N.target / 2 ^ (N.shift + (3 - N.less)) + (Dims.half + 1)
/-- The length of x. -/
def Norm.wide [Dims] (N : Norm) : ℤ := 2 ^ (4 - N.less) * (N.reach - Dims.half) + Dims.root
theorem Coding.cap_le [Dims] (K : Coding) (ht : 0 ≤ N.target) (A) : 0 < N.reach ^ 2 + K.columns * K.off ∧ (N.reach ^ 2 + K.columns * K.off) * K.cap N A ≤ (A * 2 ^ (K.bits - 1)) ^ 2 :=
  have p : 0 < N.reach ^ 2 + K.columns * K.off := by have := K.sizes.2.2.2.2.2.2.2; unfold Norm.reach Dims.half; positivity
  ⟨p, Int.mul_ediv_self_le p.ne'⟩
/-- **No sum exceeds the bound.** -/
theorem Input.sum [Dims] {A} {w : List ℕ → ℤ} (hn : Input K N.reach n) (ht : 0 ≤ N.target) (hw : Capped K.gauge K.columns (K.cap N A) w) (hA : 0 ≤ A) : |Ten.line K n w| ≤ A := hn.line hw hA (K.cap_le ht A).2

namespace Norm
def product [Dims] (N : Norm) (V : ℕ → ℤ) (c : ℕ) : ℤ := N.target / N.length V * V c
theorem length_pos [Dims] : 0 < N.length V := Int.lt_add_one_of_le (Int.sqrt_nonneg _)
theorem products [Dims] (ok : N.ok b) : ∑ c ∈ range Dims.width, N.product V c ^ 2 ≤ N.target ^ 2 := by
  have k := of_decide_eq_true ok
  have r : _ ∧ _ ∧ _ < N.length V * N.length V := Ints.Norm.sqrt_is (q := ∑ c ∈ range Dims.width, V c * V c + N.eps) (add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by omega))
  have l := length_pos (N := N) (V := V); have e : 0 ≤ N.eps := by omega
  have m := Int.ediv_nonneg (show 0 ≤ N.target by omega) l.le
  simp only [product, mul_pow, ← mul_sum, sq (V _)]
  exact (mul_le_mul_of_nonneg_left (c := N.length V ^ 2) (by linarith) (sq_nonneg _)).trans
    (mul_pow _ (N.length V) 2 ▸ pow_le_pow_left₀ (mul_nonneg m l.le) (Int.ediv_mul_le _ l.ne') 2)
theorem code_range [Dims] (ok : N.ok b) (c) : 0 ≤ N.code b V c ∧ N.code b V c < 2 ^ b := by
  have := of_decide_eq_true ok; have r := clamp_range (N.product V c / 2 ^ N.shift + 2 ^ (b - N.less - 1) + 2 ^ (2 - N.less)) (b - N.less - N.top) N.top
  exact ⟨mul_nonneg (two_pow_pos _).le r.1, (mul_lt_mul_of_pos_left r.2 (two_pow_pos _)).trans_eq (by rw [← pow_add]; congr 1; omega)⟩
theorem clamp_near {n k : ℕ} {g : ℤ} (hn : 10 ≤ n ∧ n ≤ 14) (hk : 2 ≤ k ∧ k ≤ n) (hg : 0 < g ∧ g ≤ 4) (y) : let z := clamp (y + 2 ^ (n - 1) + g) (n - k) k - (2 ^ (n - 1) + g); z = y ∨ 8 ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ -8 := by
  obtain ⟨_, _⟩ := hn; obtain ⟨_, _⟩ := hk; simp only [clamp]
  interval_cases n <;> interval_cases k <;> omega
/-- The lengths of the next matrices' input and of x. -/
theorem lengths [Dims] (ok : N.ok (K.bits + 3)) (top : 2 ≤ N.top) : Input K N.reach (N.code (K.bits + 3) V · / 8) ∧ ∑ c ∈ range Dims.width, halfSteps (K.bits + 3) N.less (N.code (K.bits + 3) V c) ^ 2 ≤ N.wide ^ 2 := by
  have k := of_decide_eq_true ok; have p := two_pow_pos N.shift; have s := K.sizes
  have hL : N.target ≤ 2 ^ N.shift * (2 ^ (3 - N.less) * (N.reach - Dims.half)) := by
    have := Int.lt_ediv_add_one_mul_self N.target (two_pow_pos (N.shift + (3 - N.less))); rw [reach]; generalize N.target / _ = y at *; rw [pow_add] at this; linarith
  obtain ⟨H, hH, e1, e2⟩ : ∃ H : ℤ, 2 ^ (K.bits - 1) = H ∧ 2 ^ K.bits = 2 * H ∧ 2 ^ (K.bits + 3) = 16 * H := ⟨_, rfl, by cases K <;> decide⟩
  have a0 : N.less ≤ 2 := by omega
  have near (c) : let y := N.product V c / 2 ^ N.shift; ∃ z, N.code (K.bits + 3) V c = 2 ^ N.less * z + (8 * H + 4) ∧ (z = y ∨ 8 ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ -8) := by
    refine ⟨_, ?_, clamp_near (n := K.bits + 3 - N.less) (k := N.top) (by omega) (by omega) (half_range N.less) _⟩
    rw [code, product, mul_sub, mul_add, ← pow_add, ← pow_add, show N.less + (K.bits + 3 - N.less - 1) = 3 + (K.bits - 1) by omega, Nat.add_sub_cancel' a0, pow_add, hH]; ring
  choose Z hZ near using near
  have one (j : ℤ) (hj : 0 < j) (g : ℤ → ℤ) (L') (hL' : 2 * (2 ^ (3 - N.less) * (N.reach - Dims.half)) + Dims.root * j ≤ j * L') (hg : ∀ y z, z = y ∨ 8 ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ -8 → j * |g z| ≤ (if 0 ≤ y then 2 * y else -2 * y - 2) + j) :
      ∑ c ∈ range Dims.width, g (Z c) ^ 2 ≤ L' ^ 2 :=
    rounded_short (u := fun c => 2 * N.product V c) (A := 2 * N.target) (K := 2 ^ N.shift * j) (R := 2 ^ N.shift * j) (h := Dims.root) (by positivity) (by positivity) (by omega) Dims.root_nonneg (by simpa using Dims.roots.1)
      (by simp only [mul_pow, ← mul_sum]; linarith [products (V := V) ok]) (fun c _ => by
        have := mul_le_mul_of_nonneg_left (hg _ _ (near c)) p.le
        have := Int.mul_ediv_add_emod (N.product V c) (2 ^ N.shift); have := Int.emod_nonneg (N.product V c) p.ne'; have := Int.emod_lt_of_pos (N.product V c) p
        have := le_abs_self (2 * N.product V c); have := neg_abs_le (2 * N.product V c)
        split_ifs at * <;> linarith) (by linarith [mul_le_mul_of_nonneg_left hL' p.le])
  refine ⟨⟨fun c _ => by have := code_range (V := V) ok c; dsimp only; omega, ?_⟩, ?_⟩ <;> simp only [hZ, hH, wide] <;> generalize N.less = l at one a0 ⊢
  · have := one (2 ^ (3 - l)) (two_pow_pos _) (fun z => 2 * ((2 ^ l * z + (8 * H + 4)) / 8 - H)) (2 * N.reach) (by linarith [mul_le_mul_of_nonneg_right Dims.roots.2.2.2.1 (two_pow_pos (3 - l)).le]) fun y z h => by rw [abs_eq_max_neg]; interval_cases l <;> omega
    simp only [mul_pow, ← mul_sum] at this; linarith
  · exact one 1 (by omega) (fun z => halfSteps (K.bits + 3) l (2 ^ l * z + (8 * H + 4))) _ (by interval_cases l <;> omega) fun y z h => by rw [halfSteps, sixteenths, abs_eq_max_neg]; interval_cases l <;> omega
end Norm
/-- A share of the input is no longer than the input. -/
theorem Input.share [Dims] {S k l} {code : ℕ → ℤ} (hl : l ≤ 2) (h : Input K L (2 ^ l * code · / 8)) (hS : 0 ≤ S ∧ S ≤ 2 ^ k) : Input K L fun c => round (S * halfSteps (K.bits + 3) l (2 ^ l * code c)) (k + (4 - l)) + 2 ^ (K.bits - 1) := by
  have e (x : ℤ) : round (2 ^ k * x) (k + (4 - l)) = (2 ^ l * x + 8) / 16 := by
    rw [Ints.round, show k + (4 - l) - 1 = k + (3 - l) by omega, pow_add, pow_add, ← mul_add, Int.mul_ediv_mul_of_pos _ _ (two_pow_pos k)]; interval_cases l <;> omega
  have z := e 0; rw [mul_zero (2 ^ l)] at z
  have m {x y : ℤ} (h : x ≤ y) : round x (k + (4 - l)) ≤ round y (k + (4 - l)) := Int.ediv_le_ediv (two_pow_pos _) (by omega)
  have p (x : ℤ) : 0 ≤ round (S * x) (k + (4 - l)) ∧ round (S * x) (k + (4 - l)) ≤ (2 ^ l * x + 8) / 16 ∨ round (S * x) (k + (4 - l)) ≤ 0 ∧ (2 ^ l * x + 8) / 16 ≤ round (S * x) (k + (4 - l)) :=
    (le_total 0 x).imp (fun u => ⟨z.ge.trans (m (by nlinarith)), (m (by nlinarith)).trans (e x).le⟩) fun u => ⟨(m (by nlinarith)).trans z.le, (e x).ge.trans (m (by nlinarith))⟩
  obtain ⟨e1, e2⟩ : (2 : ℤ) ^ K.bits = 2 * 2 ^ (K.bits - 1) ∧ (2 : ℤ) ^ (K.bits + 3) = 16 * 2 ^ (K.bits - 1) := by cases K <;> decide
  have := two_pow_pos (K.bits - 1)
  refine ⟨fun c m => ?_, (sum_le_sum fun c _ => sq_le_sq.2 ?_).trans h.2⟩
  all_goals have := p (halfSteps (K.bits + 3) l (2 ^ l * code c)); have := h.1 c; simp only [abs_eq_max_neg] at *; generalize round _ _ = y at *; unfold halfSteps sixteenths at *; clear e p z h; interval_cases l <;> omega
theorem round_near {x : ℤ} {k} (hk : 0 < k) : 2 ^ k * |round x k| ≤ |x| + 2 ^ (k - 1) ∧ (2 : ℤ) ^ k = 2 ^ (k - 1) * 2 := by
  have e : (2 : ℤ) ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have p := two_pow_pos k; have := Int.mul_ediv_add_emod (x + 2 ^ (k - 1)) (2 ^ k); have := Int.emod_nonneg (x + 2 ^ (k - 1)) p.ne'; have := Int.emod_lt_of_pos (x + 2 ^ (k - 1)) p
  refine ⟨?_, e⟩
  nth_rw 1 [← abs_of_pos p]; rw [← abs_mul, Ints.round]; simp only [abs_eq_max_neg]; omega
theorem Norm.x_short [Dims] (ok : N.ok b) : 0 ≤ N.wide ∧ N.wide ≤ 2 * N.target / 2 ^ N.shift + 2 * Dims.root := by
  obtain ⟨ht, hl⟩ : 0 ≤ N.target ∧ N.less ≤ 2 := by have := of_decide_eq_true ok; omega
  have := Int.ediv_nonneg ht (two_pow_pos (N.shift + (3 - N.less))).le
  have := Int.le_ediv_of_mul_le (a := 2 * (2 ^ (3 - N.less) * (N.target / 2 ^ (N.shift + (3 - N.less))))) (b := 2 * N.target) (two_pow_pos N.shift) (by
    have := Int.ediv_mul_le N.target (two_pow_pos (N.shift + (3 - N.less))).ne'; generalize N.target / _ = y at *; rw [pow_add] at this; linarith)
  have := Dims.roots.2; unfold wide reach; generalize N.target / 2 ^ (_ + _) = y at *; generalize N.less = l at *; interval_cases l <;> omega
theorem dot_le [Dims] {A cut} {w : List ℕ → ℤ} (hn : ∑ c ∈ range Dims.width, n c ^ 2 ≤ N.plain cut ^ 2) (ht : 0 ≤ N.target) (hw : ∑ c ∈ range Dims.width, w [c] ^ 2 ≤ N.cap A cut) (hA : 0 ≤ A) : |dot n w| ≤ A :=
  cauchy hA ((mul_le_mul hn hw (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans (Int.mul_ediv_self_le (by unfold Norm.plain Dims.root Dims.half; positivity)))
/-- A narrow expert's input. -/
theorem Input.narrow [Dims] {S k} (ok : N.ok (K.bits + 3)) (h0 : N.less = 0) (hS : 0 ≤ S ∧ S ≤ 2 ^ k) (hk : 0 < k) :
    Input .split (N.plain (K.bits - 9)) fun c => round (S * sixteenths (K.bits + 3) (N.code (K.bits + 3) V c)) (k + (K.bits - 9)) + 2 ^ 13 := by
  have o := of_decide_eq_true ok; have l := (Norm.lengths (V := V) ok (by omega)).2; have x := N.x_short ok
  simp only [h0, halfSteps_zero] at l
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le' K.sizes.2.2.2.2.2.1
  rw [e] at ok l ⊢; rw [Nat.add_sub_cancel]; clear o e
  have r (y) := round_near (x := y) (k := k + j) (by omega); have p := two_pow_pos k; have q := two_pow_pos j; have s := (abs_of_nonneg hS.1).trans_le hS.2
  refine ⟨fun c _ => ?_, ?_⟩
  · have := N.code_range (V := V) ok c
    have b := abs_mul_le s (y := sixteenths (j + 9 + 3) (N.code (j + 9 + 3) V c)) (B := 2 ^ j * 4103) (by simp only [sixteenths, pow_add, abs_le] at this ⊢; omega)
    have := abs_le.1 (le_of_mul_le_mul_left (c := 4104) ((r _).1.trans ((add_le_add_left b _).trans (by have := (r 0).2; have := two_pow_pos (k + j - 1); rw [← mul_assoc, ← pow_add]; omega))) (two_pow_pos _))
    simp only [Coding.bits]; omega
  simp only [Coding.bits, add_sub_cancel_right]
  refine rounded_short (A := 2 ^ k * (2 * N.target / 2 ^ N.shift + 2 * Dims.root)) (h := Dims.root) (two_pow_pos _) (two_pow_pos _).le (mul_nonneg p.le (x.1.trans x.2)) Dims.root_nonneg (by simpa using Dims.roots.1) ?_ (fun c _ => (r _).1) ?_
  · simp only [mul_pow, ← mul_sum]
    exact mul_le_mul (pow_le_pow_left₀ hS.1 hS.2 2) (l.trans (pow_le_pow_left₀ x.1 x.2 2)) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  · have := mul_le_mul_of_nonneg_left (Int.lt_ediv_add_one_mul_self (2 * N.target / 2 ^ N.shift + 2 * Dims.root) q).le p.le
    have := mul_le_mul_of_nonneg_right Dims.roots.2.2.2.1 (two_pow_pos (k + j - 1)).le
    have : _ * Dims.half = _ * _ := congrArg (· * Dims.half) (r 0).2; rw [Norm.plain]; rw [pow_add] at *; linarith
end KL.Ten
