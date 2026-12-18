-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysCurveSilu.lean: a check that a half's groups follow SiLU. -/
import KL.SaysCurveSoft
import KL.Ten
namespace KL.Says
open Ten Ints Spec Finset

/-! ## A line against SiLU. At u or -u, SiLU less max(x, 0) is -u sigmoid(-u). -/
def Under (T : ℤ) (n : ℕ) (bar : ℤ → ℤ) (k d : ℤ) (u : ℤ) : Prop := |(k * u + d : ℝ) + T * (u * (1 / (1 + Real.exp (u / n))))| ≤ T * bar u / 16
def span (T : ℤ) (n : ℕ) (m k lo hi a b : ℤ) : Bool :=
  2 ^ 30 * (max (k * a) (k * b) + hi) + T * (b * sigmoidHigh n (-a)) ≤ 2 ^ 26 * (T * m) ∧ -(2 ^ 26 * (T * m)) ≤ 2 ^ 30 * (min (k * a) (k * b) + lo) + T * (a * sigmoidLow n (-b))
def coverBy (T : ℤ) (n : ℕ) (bar : ℤ → ℤ) (k lo hi : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => false
  | f + 1, a, b => span T n (bar a) k lo hi a b || bar a < 1024 * (b - a) && coverBy T n bar k lo hi f a ((a + b) / 2) && coverBy T n bar k lo hi f ((a + b) / 2) b
theorem under_of {T n bar k lo hi d u} (up : Monotone bar) (p : 0 < T) (hd : lo ≤ d ∧ d ≤ hi) : ∀ f a b, 0 ≤ a → a ≤ u → u ≤ b → coverBy T n bar k lo hi f a b → Under T n bar k d u
  | 0, _, _, _, _, _, h => nomatch h
  | f + 1, a, b, z, l, r, h => by
    simp only [coverBy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · have m : min (k * a) (k * b) ≤ k * u ∧ k * u ≤ max (k * a) (k * b) := by
        rcases le_total 0 k with s | s
        · exact ⟨min_le_of_left_le (by gcongr), le_max_of_le_right (by gcongr)⟩
        · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩
      have h := of_decide_eq_true h; have g := mul_le_mul_of_nonneg_left (up l) p.le; unfold Under; generalize bar u = M at *
      have h : 2 ^ 30 * (k * u + d) + T * (b * sigmoidHigh n (-a)) ≤ 2 ^ 26 * (T * M) ∧ -(2 ^ 26 * (T * M)) ≤ 2 ^ 30 * (k * u + d) + T * (a * sigmoidLow n (-b)) := by omega
      have h : (2 : ℝ) ^ 30 * (k * u + d) + T * (b * sigmoidHigh n (-a)) ≤ 2 ^ 26 * (T * M) ∧ -((2 : ℝ) ^ 26 * (T * M)) ≤ 2 ^ 30 * (k * u + d) + T * (a * sigmoidLow n (-b)) := by exact_mod_cast h
      have z : (0 : ℝ) ≤ a := by exact_mod_cast z
      have l : (a : ℝ) ≤ u := by exact_mod_cast l
      have r : (u : ℝ) ≤ b := by exact_mod_cast r
      have p : (0 : ℝ) ≤ T := by exact_mod_cast p.le
      have x := low_le (n := n) (x := -b) (t := -(u / n)) (by push_cast; rw [neg_div]; gcongr)
      have y := le_high (n := n) (x := -a) (t := -(u / n)) (by push_cast; rw [neg_div]; gcongr)
      have s := (sigmoid_range (u / n)).1
      rw [neg_neg] at x y; rw [Int.cast_zero] at s; generalize 1 / (1 + Real.exp (u / n)) = e at *
      have x := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left x z).trans (mul_le_mul_of_nonneg_right l s)) p
      have y := mul_le_mul_of_nonneg_left (mul_le_mul r y s (by linarith)) p
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    · rcases le_total u ((a + b) / 2) with m | m
      exacts [under_of up p hd f _ _ z l m h.1.2, under_of up p hd f _ _ (by omega) m r h.2]
theorem Under.near {T bar k d u s x q : _} {n : ℕ} (h : Under T n bar k d u) (p : 0 < T) (hn : 0 < n) (hq : 0 < q) (e : x = u ∧ s * q = (k + T) * u + d ∨ x = -u ∧ s * q = k * u + d) :
    |s / (T * n / q) - silu (x / n)| ≤ bar u / 16 / n := by
  have p : (0 : ℝ) < T := by exact_mod_cast p
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) < q := by exact_mod_cast hq
  have : s / (T * n / q) - silu (x / n) = ((k * u + d : ℝ) + T * (u * (1 / (1 + Real.exp (u / n))))) / (T * n) := by
    rw [div_div_eq_mul_div, ← Int.cast_mul, silu, div_eq_mul_one_div (_ / _)]
    rcases e with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> push_cast
    · rw [turned, neg_neg]; generalize 1 / (1 + Real.exp _) = y; field_simp; ring
    · rw [neg_div, neg_neg]; generalize 1 / (1 + Real.exp _) = y; field_simp; ring
  rw [this, abs_div, abs_of_pos (mul_pos p hn), div_le_iff₀ (mul_pos p hn)]; refine le_trans h (le_of_eq ?_); field_simp
def looseBar (n : ℕ) (c u : ℤ) : ℤ := 2 * min (n : ℤ) (u + c)
theorem loose_up (n c) : Monotone (looseBar n c) := fun _ _ h => by unfold looseBar; omega
theorem loose_le {n : ℕ} {c u x : ℤ} (hn : 0 < n) (g : u ≤ |x|) : looseBar n c u / 16 / n ≤ min (1 : ℝ) ((|x| + c : ℤ) / n) / 8 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  have : (looseBar n c u : ℝ) ≤ looseBar n c |x| := by exact_mod_cast loose_up n c g
  rw [← div_self hn.ne', min_div_div_right hn.le]; unfold looseBar at *; push_cast at *; field_simp; linarith
abbrev Band (T : ℤ) (n : ℕ) (c k d u : ℤ) : Prop := Under T n (looseBar n c) k d u
def cover (T : ℤ) (n : ℕ) (c : ℤ) := coverBy T n (looseBar n c)
theorem band_of {T n c k lo hi d u} (p : 0 < T) (hd : lo ≤ d ∧ d ≤ hi) : ∀ f a b, 0 ≤ a → a ≤ u → u ≤ b → cover T n c k lo hi f a b → Band T n c k d u := under_of (loose_up n c) p hd
theorem Band.near {T c k d u s x q : ℤ} {n : ℕ} (h : Band T n c k d u) (p : 0 < T) (hn : 0 < n) (hq : 0 < q) (e : x = u ∧ s * q = (k + T) * u + d ∨ x = -u ∧ s * q = k * u + d) :
    |s / (T * n / q) - silu (x / n)| ≤ min (1 : ℝ) ((|x| + c : ℤ) / n) / 8 :=
  (Under.near h p hn hq e).trans (loose_le hn (by rcases e with e | e <;> simp [e.1, le_abs_self]))

/-! ## Means -/
def point (a : ℤ) (k : ℕ) : ℤ := 128 * a + 2 * k - 63
/-- Bounds on the sum of SiLU's values, in units of 2^-37. -/
def sums (a : ℤ) : ℤ × ℤ := (∑ k ∈ range 64, min (point a k * sigmoidLow 128 (point a k)) (point a k * sigmoidHigh 128 (point a k)),
  ∑ k ∈ range 64, max (point a k * sigmoidLow 128 (point a k)) (point a k * sigmoidHigh 128 (point a k)))
def miss (s : ℤ → ℤ) (gate n : ℕ) (q D a : ℤ) (known : ℤ × ℤ) : ℤ × ℤ := let S := 2 ^ 37 * q * ∑ k ∈ range 64, s (n * point a k / (128 * gate)); (S - D * known.2, S - D * known.1)
theorem miss_is {s : ℤ → ℤ} {gate n : ℕ} {q D : ℤ} (a : ℤ) (hq : 0 < q) (hD : 0 < D) : let m := mean (fun t => s ⌊n / gate * t⌋ / (D / q) - silu t) a
    (miss s gate n q D a (sums a)).1 ≤ 2 ^ 43 * D * m ∧ 2 ^ 43 * D * m ≤ (miss s gate n q D a (sums a)).2 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast hD
  have hq : (0 : ℝ) < q := by exact_mod_cast hq
  have t (k : ℕ) : (a : ℝ) + (2 * k - 63) / 128 = point a k / (128 : ℕ) := by unfold point; push_cast; ring
  have f (j : ℤ) : ⌊(n / gate * (j / (128 : ℕ)) : ℝ)⌋ = n * j / (128 * gate) := by
    rw [show (n / gate * (j / (128 : ℕ)) : ℝ) = (n * j : ℤ) / (128 * gate : ℕ) by push_cast; ring, Int.floor_div_natCast, Int.floor_intCast]; push_cast; rfl
  have b (j : ℤ) : min ((j : ℝ) * sigmoidLow 128 j) (j * sigmoidHigh 128 j) ≤ 2 ^ 37 * silu (j / (128 : ℕ)) ∧ 2 ^ 37 * silu (j / (128 : ℕ)) ≤ max ((j : ℝ) * sigmoidLow 128 j) (j * sigmoidHigh 128 j) := by
    have x := low_le (n := 128) (x := j) le_rfl; have y := le_high (n := 128) (x := j) le_rfl
    rw [show 2 ^ 37 * silu (j / (128 : ℕ)) = j * (2 ^ 30 * (1 / (1 + Real.exp (-(j / (128 : ℕ)))))) by unfold silu; push_cast; ring]
    rcases le_total (0 : ℝ) j with s | s
    · exact ⟨min_le_of_left_le (by gcongr), le_max_of_le_right (by gcongr)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left y s), le_max_of_le_left (mul_le_mul_of_nonpos_left x s)⟩
  have x := mul_le_mul_of_nonneg_left (sum_le_sum fun k (_ : k ∈ range 64) => (b (point a k)).1) hD.le
  have y := mul_le_mul_of_nonneg_left (sum_le_sum fun k (_ : k ∈ range 64) => (b (point a k)).2) hD.le
  simp only [mean, t, f, miss, sums, sum_sub_distrib, ← sum_div, ← mul_sum] at x y ⊢
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_min, Int.cast_max, Int.cast_pow, Int.cast_ofNat]
  generalize ∑ k ∈ range 64, (s _ : ℝ) = S; generalize ∑ k ∈ range 64, silu _ = C at *
  rw [show 2 ^ 43 * D * ((S / (D / q) - C) / 64) = 2 ^ 37 * q * S - D * (2 ^ 37 * C) by field_simp; ring]
  constructor <;> linarith
def allSums : List (ℤ × ℤ) := [1, -1, 3, -3].map sums
def meansOk (s : ℤ → ℤ) (gate n : ℕ) (q D : ℤ) : Bool := let m (a i) := miss s gate n q D a (allSums.getD i default); let a := m 1 0; let b := m (-1) 1; let c := m 3 2; let d := m (-3) 3
  let pair (x y : ℤ × ℤ) : ℤ := max (20 * max (x.2 + y.2) (-x.1 - y.1)) (32 * max (x.2 - y.1) (y.2 - x.1))
  max (max (pair a b) (pair c d)) (9 * max (4 * a.2 + 4 * b.2 - c.1 - 3 * d.1) (c.2 + 3 * d.2 - 4 * a.1 - 4 * b.1)) ≤ 2 ^ 43 * D
theorem silu_at {s : ℤ → ℤ} {gate n reach slack : ℕ} {q D : ℤ} (hq : 0 < q) (hD : 0 < D) (g : 0 < gate) (hn : 64 * gate ≤ n ∧ 7 * n ≤ 2 * (gate * reach)) (h : meansOk s gate n q D)
    (all : ∀ x : ℤ, |x| ≤ reach → |s x / (D / q) - silu ((gate * x : ℤ) / n)| ≤ min (1 : ℝ) ((|gate * x| + gate * slack : ℤ) / n) / 8) : IsSiluAt (n / gate) (D / q) s reach slack := by
  have g : (0 : ℝ) < gate := by exact_mod_cast g
  have hn : 64 * (gate : ℝ) ≤ n ∧ 7 * (n : ℝ) ≤ 2 * (gate * reach) := by exact_mod_cast hn
  refine ⟨(le_div_iff₀ g).2 hn.1, by positivity, by rw [← mul_div_assoc, div_le_iff₀ g]; linarith,
    fun x hx => by have := all x hx; rw [div_div_eq_mul_div (x : ℝ), div_div_eq_mul_div (_ + _), add_mul, mul_comm, mul_comm _ (gate : ℝ), mul_comm _ (gate : ℝ)]; simpa [abs_mul] using this, ?_⟩
  have k a := miss_is (s := s) (gate := gate) (n := n) a hq hD
  have a := k 1; have b := k (-1); have c := k 3; have d := k (-3)
  simp only [meansOk, allSums, List.map, List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq, mul_max_of_nonneg, Nat.ofNat_nonneg, max_le_iff] at h
  simp only [← Int.cast_le (R := ℝ)] at h; push_cast at h a b c d
  have p : (0 : ℝ) < 2 ^ 43 * D := by positivity
  generalize mean _ = m at *; rw [show (8796093022208 : ℝ) = 2 ^ 43 by norm_num] at h; generalize (2 : ℝ) ^ 43 * D = E at *
  have z {x y : ℝ} (h : E * x ≤ E * y ∧ E * -x ≤ E * y) : |x| ≤ y := abs_le'.2 ⟨le_of_mul_le_mul_left h.1 p, le_of_mul_le_mul_left h.2 p⟩
  obtain ⟨⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _, _⟩, _, _⟩ := h
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, div_le_iff₀ (two_pos (α := ℝ))]
  refine ⟨⟨⟨z ?_, z ?_⟩, z ?_, z ?_⟩, z ?_⟩ <;> constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
theorem silu_parts {s : ℤ → ℤ} {gate n reach slack : ℕ} {q D : ℤ} (hq : 0 < q) (hD : 0 < D) (g : 0 < gate) (hn : 64 * gate ≤ n ∧ 7 * n ≤ 2 * (gate * reach)) (h : meansOk s gate n q D)
    (all : ∀ x : ℤ, |x| ≤ reach → |s x / (D / q) - silu ((gate * x : ℤ) / n)| ≤ min (1 : ℝ) ((|gate * x| + gate * slack : ℤ) / n) / 8) : IsSilu s reach slack := ⟨_, _, silu_at hq hD g hn h all⟩

/-! ## Cells -/
def same : List (ℕ × ℕ) → ℤ → ℤ → Bool
  | [], _, _ => true
  | (bits, step) :: more, a, b => taken bits step a = taken bits step b && same more (a - 2 ^ step * taken bits step a) (b - 2 ^ step * taken bits step a)
theorem same_bits : ∀ {l a b z}, same l a b → a ≤ z → z ≤ b → stepBit l z = stepBit l a
  | [], _, _, _, _, _, _ => rfl
  | (bits, step) :: more, a, b, z, h, l, r => by
    simp only [same, Bool.and_eq_true, decide_eq_true_eq] at h
    have m {x y} (h : x ≤ y) : taken bits step x ≤ taken bits step y := min_le_min_right _ (Int.ediv_le_ediv (two_pow_pos _) h)
    have e : taken bits step z = taken bits step a := ((m r).trans h.1.ge).antisymm (m l)
    funext k; rw [stepBit, stepBit, e, same_bits h.2 (by omega) (by omega)]
def chain (R : ℤ) : List (ℤ × ℤ) → ℤ → Bool | [], x => R < x | c :: l, x => c.1 ≤ x && chain R l (c.2 + 1)
theorem chain_has {R z} (r : z ≤ R) : ∀ l x, chain R l x → x ≤ z → ∃ c ∈ l, c.1 ≤ z ∧ z ≤ c.2
  | [], x, h, _ => by simp [chain] at h; omega
  | c :: l, x, h, _ => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    exact if k : z ≤ c.2 then ⟨c, by simp, by omega, k⟩ else (chain_has r l _ h.2 (by omega)).imp fun _ m => ⟨by simp [m.1], m.2⟩
def cellsOf (stages : List (ℕ × ℕ)) : List (ℤ × ℤ) := let starts := (stages.flatMap fun (bits, step) => List.replicate (min 256 (2 ^ bits - 1)) ((2 : ℤ) ^ step)).scanl (· + ·) (0 : ℤ)
  starts.zip (starts.tail.map (· - 1) ++ [2 ^ 60])
@[noinline] def listed (a : Array ℤ) (f : ℕ → ℤ) (k : ℕ) : ℤ := match a[k]? with | some x => x | none => f k
theorem listed_eq (f n) : listed ((Array.range n).map f) f = f := by funext k; unfold listed; by_cases h : k < n <;> simp [h]
/-- In a cell from a to b the curve is rate (size / 2^cut) + start + what lies under the cut, for either sign. -/
structure Line where
  (a b : ℤ) (up down : ℤ × ℤ)
def lineOf (G : Group) (c : (ℤ × ℤ) × (ℕ → ℤ)) : Line := let form (l : List ℤ) := l.headD 0 + weigh c.2 0 l.tail; let lag := form G.lag; let slope := form G.slope; let lift := form G.lift; let steep := slope + G.long.headD 0
  ⟨c.1.1, c.1.2, (slope + G.half, lift - lag * slope + G.base), (steep - G.half, G.base - lift - lag * steep)⟩
def size (x : ℤ) : ℤ := if x < 0 then -1 - x else x
def Line.side (L : Line) (x : ℤ) : ℤ × ℤ := if x < 0 then L.down else L.up
theorem curve_eq {G : Group} {l c x} (h : same l c.1 c.2) (m : c.1 ≤ size x ∧ size x ≤ c.2) : let y := (lineOf G (c, stepBit l c.1)).side x
    G.curve l x = y.1 * (size x / 2 ^ G.cut) + y.2 + G.under x := by
  have := same_bits h m.1 m.2
  unfold size at *; simp only [Group.curve, lineOf, Line.side, this]; split_ifs <;> ring
def edge (G : Group) (pick : ℤ → ℤ → ℤ) : ℤ := ∑ k ∈ range G.cut, pick 0 (G.long.getD (G.cut - k) 0)
theorem edge_le (G : Group) (x) : edge G min ≤ G.under x ∧ G.under x ≤ edge G max := by
  constructor <;> refine sum_le_sum fun k _ => ?_ <;> rcases bit_bits x (k + 1) k k.lt_succ_self with b | b <;> simp [b]
def quick (G : Group) (l : List (ℕ × ℕ)) (lines : List Line) (q lo hi x : ℤ) : ℤ := let z := size x; match lines.find? fun L => z ≤ L.b ∧ L.a ≤ z with
  | some L => (L.side x).1 * (z / q) + (L.side x).2 + if lo = hi then lo else G.under x
  | none => G.curve l x
/-- A hint: the unit at which the means add up to 0. -/
def siluUnit (lines : List Line) (T q level : ℤ) (most : ℕ) : ℕ :=
  let lines := lines.map fun L => (Float.ofInt L.b, Float.ofInt (L.up.1 + L.down.1), Float.ofInt (q * (2 * (L.up.2 + L.down.2 + level) - L.up.1 - L.down.1)) / 2)
  let points : List Float := [0.6, 0.8, 1, 1.2, 1.4, 2.6, 2.8, 3, 3.2, 3.4]; let wanted := Float.ofInt T * points.foldl (fun s t => s + t * (t / 2).tanh) 0
  least (fun n => let n := n.toFloat; wanted * n ≤ points.foldl (fun s t => match lines.find? (t * n ≤ ·.1) with | some L => s + L.2.1 * t * n + L.2.2 | none => s) 0) 64 64 most
def slopeOk (T : ℤ) (n : ℕ) (step a r : ℤ) : Bool := let l := sigmoidLow n a; let h := sigmoidHigh n a; let bar := (2 * n + 15 * step) * T * 2 ^ 60
  30 * (2 ^ 60 * n * r - T * (n * 2 ^ 30 * l + a * (max 0 l * max 0 (2 ^ 30 - h)))) ≤ bar ∧ 30 * (T * (n * 2 ^ 30 * h + a * (h * (2 ^ 30 - l))) - 2 ^ 60 * n * r) ≤ bar
theorem slope_of {T step a r : ℤ} {n : ℕ} (h : slopeOk T n step a r) (p : 0 < T) (hn : 0 < n) (z : 0 ≤ a) : |r / T - siluSlope (a / n)| ≤ 1 / 15 + step / n / 2 := by
  have x := low_le (n := n) (x := a) le_rfl; have y := le_high (n := n) (x := a) le_rfl; have u := sigmoid_range (-(a / n)); replace h := of_decide_eq_true h
  have p : (0 : ℝ) < T := by exact_mod_cast p
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  have z : (0 : ℝ) ≤ a := by exact_mod_cast z
  simp only [← Int.cast_le (R := ℝ)] at h; push_cast at h u; unfold siluSlope; dsimp only
  generalize 1 / (1 + Real.exp _) = s at *; generalize (sigmoidLow n a : ℝ) = l at *; generalize (sigmoidHigh n a : ℝ) = k at *
  have lo : max 0 l * max 0 (2 ^ 30 - k) ≤ 2 ^ 30 * s * (2 ^ 30 - 2 ^ 30 * s) := mul_le_mul (max_le u.1 x) (max_le (by linarith [u.2]) (by linarith)) (le_max_left ..) u.1
  have hi : 2 ^ 30 * s * (2 ^ 30 - 2 ^ 30 * s) ≤ k * (2 ^ 30 - l) := mul_le_mul y (by linarith) (by linarith [u.2]) (u.1.trans y)
  have e : r / T - (s + a / n * (s * (1 - s))) = (2 ^ 60 * n * r - T * (n * 2 ^ 30 * (2 ^ 30 * s) + a * (2 ^ 30 * s * (2 ^ 30 - 2 ^ 30 * s)))) / (T * n * 2 ^ 60) := by field_simp
  have a1 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left x (by positivity : (0 : ℝ) ≤ n * 2 ^ 30)) (mul_le_mul_of_nonneg_left lo z)) p.le
  have a2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left y (by positivity : (0 : ℝ) ≤ n * 2 ^ 30)) (mul_le_mul_of_nonneg_left hi z)) p.le
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < T * n * 2 ^ 60), div_le_iff₀ (by positivity), show (1 / 15 + step / n / 2) * (T * n * 2 ^ 60) = (2 * n + 15 * step) * T * 2 ^ 60 / (30 : ℝ) by field_simp; ring, abs_le]
  norm_num at *; constructor <;> linarith [h.1, h.2]
theorem siluSlope_neg (t : ℝ) : siluSlope (-t) = 1 - siluSlope t := by unfold siluSlope; dsimp only; rw [turned t]; ring
/-- From the last grain of one line to the first of the next. -/
def meets (T q a w : ℤ) (y x : ℤ × ℤ) : Bool := 8 * |x.1 * a + q * x.2 - y.1 * (a - q) - q * y.2| ≤ (16 * q + w) * T
theorem meets_le {T Q A w a₁ a₂ : ℤ} {p p' : ℤ × ℤ} (T0 : 0 < T) (q : 0 < Q) (a : 2 * |p.1| ≤ 3 * T) (a' : 2 * |p'.1| ≤ 3 * T) (c : meets T Q (Q * A) w p' p) (lo : A ≤ a₁) (hi : a₂ < A) :
    8 * |(p.1 * a₁ + p.2 - (p'.1 * a₂ + p'.2)) * Q| ≤ (16 * ((a₁ - a₂) * Q) + w) * T := by
  have n₁ : 0 ≤ (a₁ - A) * Q := mul_nonneg (by omega) q.le; have n₂ : 0 ≤ (A - 1 - a₂) * Q := mul_nonneg (by omega) q.le
  have c₁ := mul_le_mul_of_nonneg_right a n₁; have c₂ := mul_le_mul_of_nonneg_right a' n₂; have := mul_nonneg n₁ T0.le; have := mul_nonneg n₂ T0.le; replace c := of_decide_eq_true c
  rw [show (p.1 * a₁ + p.2 - (p'.1 * a₂ + p'.2)) * Q = p.1 * ((a₁ - A) * Q) + (p.1 * (Q * A) + Q * p.2 - p'.1 * (Q * A - Q) - Q * p'.2) + p'.1 * ((A - 1 - a₂) * Q) by ring]
  have := abs_add_three (p.1 * ((a₁ - A) * Q)) (p.1 * (Q * A) + Q * p.2 - p'.1 * (Q * A - Q) - Q * p'.2) (p'.1 * ((A - 1 - a₂) * Q))
  rw [abs_mul p.1, abs_mul p'.1, abs_of_nonneg n₁, abs_of_nonneg n₂] at this; linarith
theorem middle_le {T Q a₁ a₂ : ℤ} {p p' : ℤ × ℤ} (T0 : 0 < T) (q : 0 < Q) (a : 2 * |p.1| ≤ 3 * T) (a' : 2 * |p'.1| ≤ 3 * T) (c : |p.2 - p'.2| ≤ 2 * T) (n₁ : 0 ≤ a₁) (n₂ : 0 ≤ a₂) :
    8 * |(p.1 * a₁ + p.2 - (p'.1 * a₂ + p'.2)) * Q| ≤ (16 * |(a₁ + a₂ + 1) * Q| + 0) * T := by
  have c₁ := mul_le_mul_of_nonneg_right a n₁; have c₂ := mul_le_mul_of_nonneg_right a' n₂; have := mul_nonneg n₁ T0.le; have := mul_nonneg n₂ T0.le
  have := abs_add_three (p.1 * a₁) (p.2 - p'.2) (-p'.1 * a₂); rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg n₁, abs_of_nonneg n₂, show p.1 * a₁ + (p.2 - p'.2) + -p'.1 * a₂ = p.1 * a₁ + p.2 - (p'.1 * a₂ + p'.2) by ring] at this
  have := mul_le_mul_of_nonneg_right (show |p.1 * a₁ + p.2 - (p'.1 * a₂ + p'.2)| ≤ 2 * (a₁ + a₂ + 1) * T by linarith) q.le
  rw [abs_mul, abs_mul, abs_of_pos q, abs_of_nonneg (a := a₁ + a₂ + 1) (by omega)]; linarith
def piecesOk (lines : List Line) (T : ℤ) (n : ℕ) (q step R : ℤ) : Bool := lines.all fun L => R < L.a || (step ≤ L.b + 1 - L.a ∧ L.a % q = 0 ∧ 2 * |L.up.1| ≤ 3 * T ∧ 2 * |L.down.1| ≤ 3 * T ∧ (L.a = 0 → |L.up.2 - L.down.2| ≤ 2 * T)) &&
  slopeOk T n step L.a L.up.1 && slopeOk T n step L.a (L.down.1 + T) && lines.all fun M => M.b + 1 ≠ L.a || meets T q L.a (L.a - M.a) M.up L.up && meets T q L.a (L.a - M.a) M.down L.down
def groupOk (G : Group) (l : List (ℕ × ℕ)) (cells : List ((ℤ × ℤ) × (ℕ → ℤ))) (reach : ℕ) : Bool :=
  let lines := cells.map (lineOf G); let q : ℤ := 2 ^ G.cut; let T := 2 * G.half - G.long.headD 0; let lo := edge G min; let hi := edge G max; let R := G.gate * reach
  let n := siluUnit lines T q (lo + hi) (2 * R / 7); let step := (lines.headD ⟨1, 0, 0, 0⟩).b + 1
  let band (k r d a b : ℤ) := coverBy T n (fun u => min (looseBar n (G.gate * (2 ^ 14 : ℕ)) u) (u + (step / 2 + 16 * q))) k (d + q * (lo - max r 0)) (d + q * (hi - min r 0)) 64 a b
  decide (0 < T ∧ 0 < G.gate ∧ (64 * G.gate ≤ n ∧ 7 * n ≤ 2 * R) ∧ R ≤ 2 ^ 60 ∧ 4 * q ≤ step ∧ 4096 * q ≤ R ∧ 2 * step ≤ n) && piecesOk lines T n q step R && meansOk (fun x => quick G l lines q lo hi (G.gate * x)) G.gate n q (T * n) &&
    lines.all fun L => R < L.a || 0 ≤ L.a && band (L.up.1 - T) L.up.1 (q * L.up.2) L.a (min L.b R) && band L.down.1 L.down.1 (q * L.down.2 - L.down.1) (L.a + 1) (min L.b R + 1)
set_option maxHeartbeats 800000 in
theorem group_of {G : Group} {l cells reach} (s : ∀ c ∈ cells, same l c.1 c.2) (k : chain (2 ^ 60) cells 0) (apart : ∀ c ∈ cells, ∀ d ∈ cells, c = d ∨ c.2 < d.1 ∨ d.2 < c.1) (h : groupOk G l (cells.map fun c => (c, stepBit l c.1)) reach) :
    IsCloseSilu (fun x => G.curve l (G.gate * x)) reach := by
  simp only [groupOk, piecesOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.map_map, List.forall_mem_map, Bool.or_eq_true, Function.comp_def] at h
  generalize siluUnit _ _ _ _ _ = n at h; generalize 2 * G.half - G.long.headD 0 = T at h; generalize Line.b (List.headD _ _) + 1 = S at h
  obtain ⟨⟨⟨⟨T0, g, hn, R, fine⟩, pieces⟩, m⟩, b⟩ := h
  have e x : quick G l (cells.map fun c => lineOf G (c, stepBit l c.1)) (2 ^ G.cut) (edge G min) (edge G max) x = G.curve l x := by
    unfold quick; dsimp only; split
    · next L f =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some f)
      have := edge_le G x; have i := List.find?_some f
      rw [curve_eq (s c hc) (of_decide_eq_true i).symm]; split_ifs <;> omega
    · rfl
  simp only [e] at m
  have q := two_pow_pos G.cut; have n0 : 0 < n := by omega
  have sized {X : ℤ} (hx : |X| ≤ (G.gate * reach : ℕ)) : (0 ≤ size X ∧ size X ≤ (G.gate * reach : ℕ)) ∧ size X ≤ |X| ∧ |X| ≤ size X + 1 := by rw [abs_le] at hx; unfold size; rw [abs_eq_max_neg]; split_ifs <;> omega
  have has (X : ℤ) : ∃ c, |X| ≤ (G.gate * reach : ℕ) → c ∈ cells ∧ c.1 ≤ size X ∧ size X ≤ c.2 := (em _).elim (fun hx => (chain_has ((sized hx).1.2.trans (by exact_mod_cast R)) _ _ k (sized hx).1.1).imp fun _ a _ => a) fun hx => ⟨0, (absurd · hx)⟩
  choose C has using has
  have all (X : ℤ) (hx : |X| ≤ (G.gate * reach : ℕ)) : |G.curve l X / (T * n / (2 ^ G.cut : ℤ)) - silu (X / n)| ≤ (min (looseBar n (G.gate * (2 ^ 14 : ℕ)) |X|) (|X| + (S / 2 + 16 * 2 ^ G.cut)) : ℤ) / (16 : ℝ) / n := by
    have z := (sized hx).1; obtain ⟨hc, i⟩ := has X hx; generalize C X = c at hc i; clear has sized pieces; generalize G.gate * reach = N at *
    have v := curve_eq (G := G) (s c hc) i; have u := edge_le G X
    obtain ⟨⟨a0, up⟩, down⟩ := (b c hc).resolve_left (not_lt.2 (i.1.trans z.2))
    change (lineOf G (c, stepBit l c.1)).a ≤ _ ∧ _ ≤ (lineOf G (c, stepBit l c.1)).b at i
    generalize lineOf G (c, _) = L at *; generalize (2 : ℤ) ^ G.cut = Q at *
    have r0 := Int.emod_nonneg (size X) q.ne'; have r1 := (Int.emod_lt_of_pos (size X) q).le; have w := Int.mul_ediv_add_emod (size X) Q
    have stair (r d : ℤ) : d + Q * (edge G min - max r 0) ≤ d + (Q * G.under X - r * (size X % Q)) ∧ d + (Q * G.under X - r * (size X % Q)) ≤ d + Q * (edge G max - min r 0) := by
      rcases le_total r 0 with t | t <;> simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, t] <;> constructor <;> nlinarith [u.1, u.2]
    have mono (a) : Monotone fun u => min (looseBar n (G.gate * (2 ^ 14 : ℕ)) u) (u + a) := (loose_up _ _).min (monotone_id.add_const a)
    by_cases t : X < 0 <;> simp only [Line.side, t, if_true, if_false] at v
    · rw [show |X| = size X + 1 by simp [size, t, abs_of_neg t]; ring]; exact (under_of (u := size X + 1) (mono _) T0 (stair _ _) _ _ _ (by omega) (by omega) (by omega) down).near (x := X) (s := G.curve l X) T0 n0 q (.inr ⟨by simp [size, t], by rw [v]; linear_combination L.down.1 * w⟩)
    · rw [show |X| = size X by simp [size, t, abs_of_nonneg (not_lt.1 t)]]; exact (under_of (u := size X) (mono _) T0 (stair _ _) _ _ _ a0 i.1 (by omega) up).near (x := X) (s := G.curve l X) T0 n0 q (.inl ⟨by simp [size, t], by rw [v]; linear_combination L.up.1 * w⟩)
  have stairs : 16 * ((edge G max - edge G min) * 2 ^ G.cut) ≤ (S + 32 * 2 ^ G.cut) * T := by
    obtain ⟨hc, i⟩ := has 0 (by rw [abs_zero]; exact Int.natCast_nonneg _); change _ ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ _ at i
    obtain ⟨⟨a0, up⟩, -⟩ := (b _ hc).resolve_left (not_lt.2 (i.1.trans (Int.natCast_nonneg _)))
    change (lineOf G (C 0, stepBit l (C 0).1)).a ≤ _ ∧ _ ≤ (lineOf G (C 0, stepBit l (C 0).1)).b at i; generalize lineOf G _ = L at *
    have e := (edge_le G 0).1.trans (edge_le G 0).2; have m1 := le_max_right L.up.1 0; have m2 := min_le_right L.up.1 0
    have at' (d) (hd) := abs_le.1 (under_of (u := 0) (d := d) ((loose_up _ _).min (monotone_id.add_const _)) T0 hd _ _ _ a0 i.1 (le_min i.2 (Int.natCast_nonneg _)) up)
    have o : 2 ^ G.cut * L.up.2 + 2 ^ G.cut * (edge G min - max L.up.1 0) ≤ 2 ^ G.cut * L.up.2 + 2 ^ G.cut * (edge G max - min L.up.1 0) := by gcongr; omega
    have x := (at' _ ⟨le_rfl, o⟩).1; have y := (at' _ ⟨o, le_rfl⟩).2
    have w : ((min (looseBar n (G.gate * (2 ^ 14 : ℕ)) 0) (0 + (S / 2 + 16 * 2 ^ G.cut)) : ℤ) : ℝ) * 2 ≤ (S + 32 * 2 ^ G.cut : ℤ) := by exact_mod_cast (by omega : min _ (0 + (S / 2 + 16 * 2 ^ G.cut)) * 2 ≤ S + 32 * 2 ^ G.cut)
    have T' : (0 : ℝ) ≤ T := by exact_mod_cast T0.le
    have f : (16 * (2 ^ G.cut * (edge G max - min L.up.1 0) - 2 ^ G.cut * (edge G min - max L.up.1 0)) : ℤ) ≤ (S + 32 * 2 ^ G.cut) * T := by
      have := mul_le_mul_of_nonneg_left w T'; simp only [id] at x y; rw [← Int.cast_le (R := ℝ)]; push_cast at *; linarith
    nlinarith [mul_nonneg q.le m1, mul_nonneg q.le (neg_nonneg.2 m2)]
  have wider {x : ℤ} (hx : |x| ≤ reach) : |G.gate * x| ≤ (G.gate * reach : ℕ) := by rw [abs_mul, Nat.abs_cast]; push_cast; gcongr
  have g₀ : (0 : ℤ) < G.gate := by exact_mod_cast g
  have g' : (0 : ℝ) < G.gate := by exact_mod_cast g
  have n' : (0 : ℝ) < n := by exact_mod_cast n0
  have T' : (0 : ℝ) < T := by exact_mod_cast T0
  have q' : (0 : ℝ) < (2 ^ G.cut : ℤ) := by exact_mod_cast q
  have fine' : 4 * ((2 ^ G.cut : ℤ) : ℝ) ≤ S ∧ 4096 * ((2 ^ G.cut : ℤ) : ℝ) ≤ G.gate * reach ∧ 2 * (S : ℝ) ≤ n := by exact_mod_cast fine
  have le' {a c : ℤ} : (a : ℝ) / G.gate ≤ (c : ℝ) / G.gate ↔ a ≤ c := (div_le_div_iff_of_pos_right g').trans Int.cast_le
  have ab (x : ℤ) : ((|x| : ℤ) : ℝ) = (|G.gate * x| : ℤ) / G.gate := by rw [abs_mul, Nat.abs_cast]; push_cast; field_simp
  have sign (x : ℤ) : x < 0 ↔ G.gate * x < 0 := by simp only [mul_neg_iff, g₀, g₀.not_gt, true_and, false_and, or_false]
  refine ⟨n / G.gate, (T * n : ℤ) / (2 ^ G.cut : ℤ), S / G.gate, (2 ^ G.cut : ℤ) / G.gate, fun x => (C (G.gate * x)).1 / G.gate, fun x => ((C (G.gate * x)).2 + 1 : ℤ) / G.gate, silu_at q (by positivity) g hn m fun x hx => ?_,
    ⟨by positivity, by rw [← mul_div_assoc]; gcongr; exact fine'.1, by rw [← mul_div_assoc, div_le_iff₀ g']; linarith [fine'.2.1], by rw [← mul_div_assoc]; gcongr; exact fine'.2.2⟩, fun x hx => ⟨?_, ?_, fun y hy => ?_⟩⟩
  · rw [Int.cast_mul T, Int.cast_natCast]
    exact (all _ (wider hx)).trans ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Int.cast_le.2 (min_le_left ..)) (by norm_num)) n'.le).trans (loose_le n0 le_rfl))
  · have a := (all _ (wider hx)).trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Int.cast_le.2 (min_le_right ..)) (by norm_num)) n'.le)
    have half : ((S / 2 : ℤ) : ℝ) ≤ S / 2 := by rw [le_div_iff₀ two_pos]; exact_mod_cast Int.ediv_mul_le _ two_ne_zero
    rw [div_div_eq_mul_div (x : ℝ), mul_comm (x : ℝ), Int.cast_mul T, Int.cast_natCast]
    refine le_trans (by simpa using a) ?_
    generalize (S / 2 : ℤ) = H at *; push_cast; field_simp; linarith
  · obtain ⟨hc, i⟩ := has _ (wider hx); have z := sized (wider hx); have far := not_lt.2 (i.1.trans z.1.2)
    have a0 : 0 ≤ (C (G.gate * x)).1 := ((b _ hc).resolve_left far).1.1; have w : S ≤ (C (G.gate * x)).2 + 1 - (C (G.gate * x)).1 := ((pieces _ hc).resolve_left far).1.1.1.1
    rw [ab, ← add_div, ← Int.cast_add, le', le', le']; exact ⟨by positivity, by omega, by omega, by omega⟩
  obtain ⟨hc, i⟩ := has _ (wider hx); obtain ⟨hd, i'⟩ := has _ (wider hy); have z := sized (wider hx); have z' := sized (wider hy)
  have far := not_lt.2 (i.1.trans z.1.2); have far' := not_lt.2 (i'.1.trans z'.1.2)
  have a0 : 0 ≤ (C (G.gate * x)).1 := ((b _ hc).resolve_left far).1.1; obtain ⟨⟨⟨⟨-, whole, r1, r2, mid⟩, up⟩, down⟩, join⟩ := (pieces _ hc).resolve_left far; obtain ⟨⟨⟨⟨-, -, r3, r4, -⟩, -⟩, -⟩, -⟩ := (pieces _ hd).resolve_left far'
  have u := curve_eq (G := G) (s _ hc) i; have v := curve_eq (G := G) (s _ hd) i'; have one := apart _ hc _ hd; replace join := join _ hd
  have eq' {a c : ℤ} : (a : ℝ) / G.gate = (c : ℝ) / G.gate ↔ a = c := by rw [div_left_inj' g'.ne', Int.cast_inj]
  have le₂ {a c : ℤ} : (a : ℝ) / G.gate + S / G.gate ≤ (c : ℝ) / G.gate ↔ a + S ≤ c := by rw [← add_div, ← Int.cast_add, le']
  have gap : ((|x - y| : ℤ) : ℝ) = (|G.gate * x - G.gate * y| : ℤ) / G.gate := by rw [ab, mul_sub]
  have gap' : (x - y : ℝ) = (G.gate * x - G.gate * y : ℤ) / G.gate := by push_cast; field_simp
  have low : 16 * |(G.under (G.gate * x) - G.under (G.gate * y)) * 2 ^ G.cut| ≤ (S + 32 * 2 ^ G.cut) * T := by
    have a := edge_le G (G.gate * x); have a' := edge_le G (G.gate * y)
    rw [abs_mul, abs_of_pos q]; nlinarith [mul_le_mul_of_nonneg_right (show |G.under (G.gate * x) - G.under (G.gate * y)| ≤ edge G max - edge G min from abs_le.2 ⟨by omega, by omega⟩) q.le]
  have value (d : ℤ) : (d : ℝ) / ((T * n : ℤ) / (2 ^ G.cut : ℤ)) = (d * 2 ^ G.cut : ℤ) / T / n := by push_cast; field_simp
  have small {d z w : ℤ} (h : 16 * |d| ≤ (32 * z + 2 * w + (S + 64 * 2 ^ G.cut)) * T) : |(d : ℝ) / T / n| ≤ (2 * (z / G.gate) + w / G.gate / 8) / (n / G.gate) + (S / G.gate / 16 + 4 * ((2 ^ G.cut : ℤ) / G.gate)) / (n / G.gate) := by
    have : 16 * |(d : ℝ)| ≤ (32 * z + 2 * w + (S + 64 * (2 ^ G.cut : ℤ))) * T := by exact_mod_cast h
    rw [abs_div, abs_div, abs_of_pos T', abs_of_pos n']; generalize |(d : ℝ)| = A at *; generalize ((2 ^ G.cut : ℤ) : ℝ) = Q at *; field_simp; linarith
  dsimp only at u v ⊢
  simp only [ab y, gap, gap', sign x, sign y, eq', ← Int.cast_sub (G.curve l _), value, div_eq_zero_iff, g'.ne', or_false, Int.cast_eq_zero, ← not_le (a := (_ : ℝ) / _), le₂, le']
  change (C (G.gate * x)).1 % _ = 0 at whole; change (C (G.gate * x)).1 = 0 → _ at mid; change slopeOk _ _ _ (C (G.gate * x)).1 _ = true at up down
  change (C (G.gate * y)).2 + 1 ≠ (C (G.gate * x)).1 ∨ meets _ _ (C (G.gate * x)).1 ((C (G.gate * x)).1 - (C (G.gate * y)).1) _ _ = true ∧ meets _ _ (C (G.gate * x)).1 ((C (G.gate * x)).1 - (C (G.gate * y)).1) _ _ = true at join
  have tiles (lt : (C (G.gate * y)).1 < (C (G.gate * x)).1) : (C (G.gate * y)).2 + 1 = (C (G.gate * x)).1 ∨ (C (G.gate * y)).2 + 1 + S ≤ (C (G.gate * x)).1 := by
    have p : 0 ≤ (C (G.gate * y)).2 + 1 ∧ (C (G.gate * y)).2 + 1 ≤ (C (G.gate * x)).1 := by rcases one with o | o | o; exacts [absurd (o ▸ lt) (lt_irrefl _), by omega, by omega]
    obtain ⟨he, k⟩ := has ((C (G.gate * y)).2 + 1) (by rw [abs_of_nonneg p.1]; omega); rw [size, if_neg (not_lt.2 p.1)] at k
    have w : S ≤ (C ((C (G.gate * y)).2 + 1)).2 + 1 - (C ((C (G.gate * y)).2 + 1)).1 := ((pieces _ he).resolve_left (not_lt.2 (k.1.trans (p.2.trans (not_lt.1 far))))).1.1.1.1
    have a := apart _ he _ hd; have a' := apart _ he _ hc; generalize C ((C (G.gate * y)).2 + 1) = c at *
    rcases a with rfl | a | a <;> rcases a' with o | o | o <;> first | omega | (subst o; omega)
  have px (h : 0 ≤ x) : ¬G.gate * x < 0 := mt (sign x).2 (not_lt.2 h)
  clear has all pieces b m apart s k hc hd
  generalize G.gate * x = X, G.gate * y = Y at *; generalize G.under X = ux, G.under Y = uy at *
  have dx := Int.mul_ediv_add_emod (size X) (2 ^ G.cut); have dy := Int.mul_ediv_add_emod (size Y) (2 ^ G.cut)
  have x0 := Int.emod_nonneg (size X) q.ne'; have x1 := Int.emod_lt_of_pos (size X) q; have y0 := Int.emod_nonneg (size Y) q.ne'; have y1 := Int.emod_lt_of_pos (size Y) q
  have sides (side : X < 0 ↔ Y < 0) : size X - size Y = if X < 0 then -(X - Y) else X - Y := by by_cases t : X < 0 <;> simp only [size, t, ← side, if_true, if_false]; ring
  have plus (d : ℤ) : |(d + ux - uy) * 2 ^ G.cut| ≤ |d * 2 ^ G.cut| + |(ux - uy) * 2 ^ G.cut| := by rw [add_sub_assoc, add_mul]; exact abs_add_le ..
  refine ⟨fun side => ⟨⟨fun lo hi => ?_, fun lt => tiles (not_le.1 lt)⟩, fun same => ?_, fun next => ?_⟩, fun neg pos zx zy => ?_⟩
  · rcases one with o | o | o; exacts [by rw [o], by omega, by omega]
  · obtain e₁ : C X = C Y := by rcases one with o | o | o; exacts [o, by omega, by omega]
    rw [← e₁] at v; have st := sides side; generalize lineOf G _ = L at *
    have up := slope_of up T0 n0 a0; have down := slope_of down T0 n0 a0
    have part (p : ℤ × ℤ) (a : 2 * |p.1| ≤ 3 * T) : 16 * |(p.1 * (size X / 2 ^ G.cut) + p.2 + ux - (p.1 * (size Y / 2 ^ G.cut) + p.2 + uy)) * 2 ^ G.cut - p.1 * (size X - size Y)| ≤ (S + 64 * 2 ^ G.cut) * T := by
      rw [show (p.1 * (size X / 2 ^ G.cut) + p.2 + ux - (p.1 * (size Y / 2 ^ G.cut) + p.2 + uy)) * 2 ^ G.cut - p.1 * (size X - size Y) = p.1 * (size Y % 2 ^ G.cut - size X % 2 ^ G.cut) + (ux - uy) * 2 ^ G.cut by linear_combination p.1 * dx - p.1 * dy]
      have := abs_add_le (p.1 * (size Y % 2 ^ G.cut - size X % 2 ^ G.cut)) ((ux - uy) * 2 ^ G.cut); have := abs_mul_le (le_refl |p.1|) (show |size Y % 2 ^ G.cut - size X % 2 ^ G.cut| ≤ 2 ^ G.cut from abs_le.2 ⟨by omega, by omega⟩)
      have := mul_le_mul_of_nonneg_right a q.le; have := mul_pos T0 q; linarith
    obtain ⟨r, hr, d⟩ : ∃ r : ℤ, |r / T - siluSlope ((if X < 0 then -((C X).1 / G.gate) else (C X).1 / G.gate : ℝ) / (n / G.gate))| ≤ 1 / 15 + S / n / 2 ∧ 16 * |(G.curve l X - G.curve l Y) * 2 ^ G.cut - r * (X - Y)| ≤ (S + 64 * 2 ^ G.cut) * T := by
      have w : ((C X).1 / G.gate : ℝ) / (n / G.gate) = (C X).1 / n := by field_simp
      by_cases t : X < 0 <;> simp only [Line.side, t, ← side, if_true, if_false] at u v st ⊢
      · refine ⟨-L.down.1, ?_, by rw [u, v, neg_mul_comm, ← st]; exact part _ r2⟩
        rw [neg_div, w, siluSlope_neg, ← abs_neg]; convert down using 2; push_cast; field_simp; ring
      · exact ⟨L.up.1, w ▸ up, by rw [u, v, ← st]; exact part _ r1⟩
    have d := small (z := 0) (w := 0) (by simpa using d)
    generalize siluSlope _ = D at hr ⊢; generalize (G.curve l X - G.curve l Y) * 2 ^ G.cut = E at *; generalize X - Y = Z at *
    rw [show (E : ℝ) / T / n - D * (Z / G.gate / (n / G.gate)) = (r / T - D) * (Z / n) + (E - r * Z : ℤ) / T / n by push_cast; field_simp; ring,
      show (S : ℝ) / G.gate / (n / G.gate) = S / n by field_simp, show ((|Z| : ℤ) : ℝ) / G.gate / (n / G.gate) = |(Z : ℝ) / n| by rw [abs_div, abs_of_pos n']; push_cast; field_simp]
    exact (abs_add_le ..).trans (add_le_add (abs_mul (_ : ℝ) _ ▸ mul_le_mul_of_nonneg_right hr (abs_nonneg _)) (by simpa using d))
  · rw [← sub_div, ← Int.cast_sub]; refine small ?_
    replace join := join.resolve_left (not_not.2 next); have st := sides side; rw [next]
    obtain ⟨A, hA⟩ := Int.dvd_of_emod_eq_zero whole
    have lo : A ≤ size X / 2 ^ G.cut := Int.le_ediv_of_mul_le q (by linarith [i.1]); have hi : size Y / 2 ^ G.cut < A := Int.ediv_lt_of_lt_mul q (by linarith [i'.2])
    have far : (size X / 2 ^ G.cut - size Y / 2 ^ G.cut) * 2 ^ G.cut ≤ |X - Y| + 2 ^ G.cut := by have := le_abs_self (X - Y); have := neg_abs_le (X - Y); split_ifs at st <;> linarith
    have key (p p' : ℤ × ℤ) (a : 2 * |p.1| ≤ 3 * T) (a' : 2 * |p'.1| ≤ 3 * T) (c : meets T (2 ^ G.cut) (C X).1 ((C X).1 - (C Y).1) p' p) :
        16 * |(p.1 * (size X / 2 ^ G.cut) + p.2 + ux - (p'.1 * (size Y / 2 ^ G.cut) + p'.2 + uy)) * 2 ^ G.cut| ≤ (32 * |X - Y| + 2 * ((C X).1 - (C Y).1) + (S + 64 * 2 ^ G.cut)) * T := by
      have := meets_le (w := (C X).1 - (C Y).1) (p := p) (p' := p') T0 q a a' (hA ▸ c) lo hi; have := plus (p.1 * (size X / 2 ^ G.cut) + p.2 - (p'.1 * (size Y / 2 ^ G.cut) + p'.2)); have := mul_le_mul_of_nonneg_right far T0.le
      rw [show p.1 * (size X / 2 ^ G.cut) + p.2 + ux - (p'.1 * (size Y / 2 ^ G.cut) + p'.2 + uy) = p.1 * (size X / 2 ^ G.cut) + p.2 - (p'.1 * (size Y / 2 ^ G.cut) + p'.2) + ux - uy by ring]; linarith
    rw [u, v]
    by_cases t : X < 0 <;> simp only [Line.side, t, ← side, if_true, if_false]; exacts [key _ _ r2 r4 join.2, key _ _ r1 r3 join.1]
  obtain e₁ : C X = C Y := by rcases one with o | o | o; exacts [o, by omega, by omega]
  have := small (d := (G.curve l X - G.curve l Y) * 2 ^ G.cut) (z := |X - Y|) (w := 0) ?_; · simpa using this
  rw [← e₁] at v; replace mid := mid zx; generalize lineOf G _ = L at *
  simp only [Line.side, neg, px pos, if_true, if_false] at u v
  have p₁ := Int.ediv_nonneg z.1.1 q.le; have p₂ := Int.ediv_nonneg z'.1.1 q.le
  have a := middle_le T0 q r1 r2 mid p₁ p₂; have := plus (L.up.1 * (size X / 2 ^ G.cut) + L.up.2 - (L.down.1 * (size Y / 2 ^ G.cut) + L.down.2))
  have t : size X + size Y + 1 = X - Y := by simp only [size, neg, px pos, if_true, if_false]; ring
  rw [abs_of_nonneg (mul_nonneg (show 0 ≤ size X / 2 ^ G.cut + size Y / 2 ^ G.cut + 1 by omega) q.le)] at a
  have := mul_le_mul_of_nonneg_right (show (size X / 2 ^ G.cut + size Y / 2 ^ G.cut + 1) * 2 ^ G.cut ≤ |X - Y| + 2 ^ G.cut by linarith [le_abs_self (X - Y)]) T0.le
  rw [u, v, show L.up.1 * (size X / 2 ^ G.cut) + L.up.2 + ux - (L.down.1 * (size Y / 2 ^ G.cut) + L.down.2 + uy) = L.up.1 * (size X / 2 ^ G.cut) + L.up.2 - (L.down.1 * (size Y / 2 ^ G.cut) + L.down.2) + ux - uy by ring]; linarith
def siluOk (H : Half) (reach : ℕ) : Bool := let cells := cellsOf H.stages; let kept := cells.map fun c => (c, listed ((Array.range 32).map (stepBit H.stages c.1)) (stepBit H.stages c.1))
  cells.all (fun c => same H.stages c.1 c.2) && (chain (2 ^ 60) cells 0 && decide (∀ c ∈ cells, ∀ d ∈ cells, c = d ∨ c.2 < d.1 ∨ d.2 < c.1)) && (List.range H.groups.size).all fun g => groupOk (H.group g) H.stages kept reach
theorem silu_of {H : Half} {reach : ℕ} (h : siluOk H reach) {g} (hg : g < H.groups.size) :
    IsCloseSilu (fun x => (H.group g).curve H.stages ((H.group g).gate * x)) reach := by
  simp only [siluOk, listed_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact group_of h.1.1 h.1.2.1 h.1.2.2 (h.2 g hg)
end KL.Says
