-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridKit.lean: rows are short in step with their width, and what the bounds on lines give. After SuperKit and SuperBounds. -/
import KL.HybridSite
import KL.SuperBounds
namespace KL.Super.Hybrid
open Finset Function Spec Super.Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries Bound val_times
variable {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {w : Layer} {r : ℕ → Row} {ρ : Row} {l : List ℕ} {L : List Weight} {C : Cut} {ε : ℤ}
theorem cauchy_scaled {ι} {t : Finset ι} {x y : ι → ℤ} {m k X Y : ℤ} (h : 0 < m ∧ 0 < k ∧ 0 ≤ X * Y) (hx : m * ∑ c ∈ t, x c ^ 2 ≤ k * X ^ 2) (hy : k * ∑ c ∈ t, y c ^ 2 ≤ Y ^ 2 * m) : |∑ c ∈ t, x c * y c| ≤ X * Y :=
  abs_le_of_sq_le_sq (le_of_mul_le_mul_left (by
    linear_combination mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq t x y) (mul_pos h.1 h.2.1).le + mul_le_mul hx hy (mul_nonneg h.2.1.le (sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg h.2.1.le (sq_nonneg _))) (mul_pos h.1 h.2.1)) h.2.2
theorem sides_scaled {x y : ℕ → ℤ} {m k X Y : ℤ} (h : 0 ≤ m ∧ 0 ≤ k ∧ 0 ≤ X * Y) (hx : m * ∑ c ∈ range n, x c ^ 2 ≤ k * X ^ 2) (hy : m * ∑ c ∈ range n, y c ^ 2 ≤ k * Y ^ 2) : m * ∑ c ∈ range n, (x c + y c) ^ 2 ≤ k * (X + Y) ^ 2 := by
  have : m * ∑ c ∈ range n, x c * y c ≤ k * (X * Y) := (le_abs_self _).trans (abs_le_of_sq_le_sq (by
    linear_combination mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq (range n) x y) (sq_nonneg m) + mul_le_mul hx hy (mul_nonneg h.1 (sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg h.2.1 (sq_nonneg _))) (mul_nonneg h.2.1 h.2.2))
  simp only [add_sq, sum_add_distrib, mul_assoc (2 : ℤ), ← mul_sum]; linarith
theorem sized (F : Kept L w) (key) (axes : List Var) (A) (hl : List.Forall₂ (· ≤ ·) l (tops axes)) (h : ∃ q ∈ L, q.key = key ∧ q.lines ++ q.line = axes ∧ -A ≤ q.least ∧ q.most ≤ A) : |w key l| ≤ A := by
  obtain ⟨q, m, rfl, rfl, h⟩ := h
  have := (F q m).1 l hl; rw [abs_le]; omega
macro "listed" : tactic => `(tactic| repeat first | exact .head _ | apply List.Mem.tail)
variable [Shape] {S : Source}
theorem fits : d.top ≤ 8191 ∧ group.top ≤ 15 ∧ head.top ≤ 15 ∧ query.top ≤ 15 ∧ keyHead.top ≤ 31 ∧ pick.top ≤ 31 ∧ expert.top ≤ 63 ∧ neuron.top ≤ 16383 ∧ shared.top ≤ 16383 ∧ 2 ^ 20 ≤ Shape.least ∧ Shape.least ≤ 2 ^ 40 := Shape.fits
/-- The source's tensors hold these rows. -/
structure Carries (S : Source) (B : Batch) (W : World) (a s n : ℕ) (r : ℕ → Row) : Prop where
  x : ∀ t < n, ∀ c ≤ d.top, W (S.name "x") [a, s, t, c] = (r t).x c ∧ |(r t).x c| ≤ 2 ^ 14
  feature : ∀ {t}, t < n → ∀ {c j}, c ≤ 2 → j ≤ d.top → W (S.name "features") [a, s, t, c, j] = (r t).feature streamCode c j
  step : ∀ e, In B a s n e → S.step.val W e = (r (row B e)).step ∧ |(r (row B e)).step| ≤ 2 ^ 19
def Source.named (S : Source) : Prop := S.scope ∈ ["stream/", "middle/"]
omit [Shape] in
theorem Source.named.ne (h : S.named) (key k : String) (hk : ∀ p ∈ ["stream/", "middle/"], p ++ key ≠ k := by simp) : S.name key ≠ cell i k := fun c => hk _ h (congrArg Nm.key c)
theorem row_le {x : ℕ → ℤ} {u : List ℕ → ℤ} (hx : ∀ j ≤ d.top, |x j| ≤ 2 ^ 14) (hu : ∀ j ≤ d.top, |u (l ++ [j])| ≤ 2 ^ 16) : |line width x u l| ≤ 2 ^ 43 := (line_le hx hu).trans (by have := fits.1; omega)
theorem onStream_le {u : List ℕ → ℤ} (hu : ∀ c ≤ 2, ∀ j ≤ d.top, |u (l ++ [c] ++ [j])| ≤ 2 ^ 7) : |onStream ρ u l| ≤ 2 ^ 29 :=
  (coded_le (fun _ _ _ _ => feature_le streamCode_ok ..) fun c h => hu c (by omega)).trans (by have := fits.1; omega)
theorem Carries.x_le (h : Carries S B W a s n r) {t} (ht : t < n) (j) (hj : j ≤ d.top) : |(r t).x j| ≤ 2 ^ 14 := (h.x t ht j hj).2
theorem Carries.line (h : Carries S B W a s n r) (he : In B a s n e) (k lines) (hl : ∀ j, vals (update e d j) lines = vals e lines := by simp) :
    (times i (S.x B) k lines d).val W e = line width (r (row B e)).x (W.weights i k) (vals e lines) :=
  val_times (fun j hj => by simpa [Source.x, he.card, he.slot] using (h.x _ he.row j hj).1) hl
theorem Carries.coded (h : Carries S B W a s n r) (he : In B a s n e) (k lines)
    (hl : ∀ c j, vals (update (update e (byte 3) c) d j) lines = vals e lines ∧ vals (update e (byte 3) c) lines = vals e lines := by simp) :
    (timesCoded i (S.features B) k lines d).val W e = onStream (r (row B e)) (W.weights i k) (vals e lines) :=
  val_coded (m := 2) (fun c hc j hj => by simpa [Source.features, he.card, he.slot] using h.feature he.row hc hj) (by simp) hl
structure Short (r : Row) : Prop where
  x : 4096 * ∑ c ∈ range width, r.x c ^ 2 ≤ width * 92714 ^ 2
  entry : ∀ c, |r.x c| ≤ 8194
  features : 4096 * ∑ i ∈ range 3, ∑ c ∈ range width, r.feature streamCode i c ^ 2 ≤ width * 2270 ^ 2
  step : 0 < r.step ∧ r.step < 2 ^ 19
theorem main_is (h : C.main) : 0 < C.grain ∧ C.cap = 18 ∧ 0 < C.shift ∧ C.grain * (2 ^ C.top) ^ 2 = 2 ^ 21 * ((2 : ℤ) ^ C.shift) ^ 2 := by revert C; unfold Cut.main; decide +kernel
theorem row_short (hC : C.main) (hε : 0 ≤ ε) (V) : Short ((across C).row streamBox ε V) := by
  obtain ⟨g, c, k0, u⟩ := main_is hC
  have ho : 0 < (across C).grain * (across C).width := Nat.mul_pos g (Nat.succ_pos _)
  have k (v) : 0 ≤ streamBox.code v ∧ streamBox.code v < 2 ^ 14 ∧ |streamBox.code v - 8194| ≤ |v| := by
    simp only [Box.code, streamBox]; have := le_abs_self v; have := neg_abs_le v; rw [abs_le]; omega
  have l : 4096 * ∑ c ∈ range width, (across C).value ε V c ^ 2 ≤ width * 92714 ^ 2 := by
    obtain ⟨d0, -, d2⟩ := (across C).step_is ho hε V
    have f0 := Int.ediv_nonneg (two_pow_pos C.top).le d0.le; have f1 := pow_le_pow_left₀ (mul_nonneg f0 d0.le) (Int.ediv_mul_le (2 ^ C.top) d0.ne') 2; have p := two_pow_pos C.shift
    simp only [Cut.value, Cut.squares, show (across C).width = width from rfl, show (across C).grain = C.grain from rfl, show (across C).top = C.top from rfl, show (across C).shift = C.shift from rfl] at *
    generalize (across C).step ε V = δ at *; generalize 2 ^ C.top / δ = f at *
    have z : (0 : ℤ) ≤ width * (2 ^ C.shift) ^ 2 := by positivity
    have := sides_scaled (n := width) (x := fun c => V c * f) (y := fun c => 2 ^ C.shift * near (V c * f) C.shift - V c * f) (m := 4096) (k := width) (X := 2 ^ C.shift * 92682) (Y := 2 ^ C.shift * 32) ⟨by omega, by omega, by positivity⟩
      (by simp only [mul_pow (V _), ← sum_mul, sq (V _)]
          linear_combination 4096 * mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hε).trans d2.le) (sq_nonneg f) + 4096 * mul_le_mul_of_nonneg_left f1 (show (0 : ℤ) ≤ C.grain * width by positivity) + 4096 * width * u + 18532 * z)
      (by obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero k0.ne'
          have := squares_le (n := width) (x := fun c => 2 ^ C.shift * near (V c * f) C.shift - V c * f) (A := 2 ^ j) fun c _ => by
            have := Int.mul_ediv_add_emod (V c * f + 2 ^ C.shift / 2) (2 ^ C.shift); have := Int.emod_nonneg (V c * f + 2 ^ C.shift / 2) p.ne'; have := Int.emod_lt_of_pos (V c * f + 2 ^ C.shift / 2) p
            have : (2 : ℤ) ^ C.shift = 2 ^ j * 2 := by rw [hj, pow_succ]
            rw [near, abs_le]; omega
          exact (mul_le_mul_of_nonneg_left this (by omega)).trans_eq (by rw [hj]; ring))
    simp only [add_sub_cancel, mul_pow (2 ^ C.shift : ℤ), ← mul_sum] at this
    exact le_of_mul_le_mul_left (by linear_combination this) (pow_pos p 2)
  have x : 4096 * ∑ c ∈ range width, ((across C).row streamBox ε V).x c ^ 2 ≤ width * 92714 ^ 2 := (mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => sq_le_sq.2 (k _).2.2) (by omega)).trans l
  refine ⟨x, fun c => by have := k ((across C).value ε V c); simp only [Cut.row, abs_le, show streamBox.middle = 8194 from rfl]; omega, ?_, by simpa [across, c] using (across C).row_step ho hε streamBox V⟩
  have := features_sum (ρ := (across C).row streamBox ε V) (n := width) (fun k => max (max (4 * k - 8194) (8191 - 4 * k)) 0) stream_squares (by omega) fun c _ => by
    have := k ((across C).value ε V c)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := streamBox.code ((across C).value ε V c) / 2 ^ 2) (by omega)
    refine ⟨m, by omega, hm, show _ ≤ |streamBox.code ((across C).value ε V c) - 8194| from ?_⟩
    have := le_abs_self (streamBox.code ((across C).value ε V c) - 8194); have := neg_abs_le (streamBox.code ((across C).value ε V c) - 8194); rw [abs_le]; omega
  rw [show streamCode.forms.length = 3 from rfl] at this; omega
theorem added_le {k K A : ℤ} {U : ℕ → ℤ} (s : Short ρ) (hk : |k| ≤ K) (hU : ∀ c ≤ d.top, |U c| ≤ A) : let V c := k * (ρ.step * ρ.x c) + U c
    (∀ c ≤ d.top, |V c| ≤ K * (2 ^ 19 * 8194) + A) ∧ 4096 * ∑ c ∈ range width, V c ^ 2 ≤ width * (K * 2 ^ 19 * 92714 + 64 * A) ^ 2 := by
  have t : |ρ.step| ≤ 2 ^ 19 := abs_le.2 (by have := s.step; omega)
  have K0 := (abs_nonneg _).trans hk; have A0 := (abs_nonneg _).trans (hU 0 (by omega))
  refine ⟨fun c hc => abs_add_le' (abs_mul_le hk (abs_mul_le t (s.entry c))) (hU c hc), sides_scaled ⟨by omega, by omega, by positivity⟩ ?_ (by linear_combination 4096 * squares_le (n := width) fun c hc => hU c (Nat.le_of_lt_succ hc))⟩
  simp only [← mul_assoc k, mul_pow (k * _), ← mul_sum]
  linear_combination mul_le_mul (sq_le_sq.2 ((abs_mul_le hk t).trans (le_abs_self _))) s.x (mul_nonneg (by omega) (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
theorem Kept.meets (h : Kept L w) (s : Short ρ) (key lines) (hl : List.Forall₂ (· ≤ ·) l (tops lines)) (m : meets key lines ∈ L := by listed) : |onStream ρ (w key) l| ≤ 8353600 := by
  have := (h _ m).2 l hl; have f := s.features
  simp only [onStream, coded, line, along, List.foldr, ← sum_product'] at this f ⊢
  exact cauchy_scaled (X := 2270) (Y := 3680) ⟨by omega, by positivity, by omega⟩ f (by simpa using this)
theorem Kept.onRow (h : Kept L w) (s : Short ρ) (key lines) (most : ℕ) (hl : List.Forall₂ (· ≤ ·) l (tops lines)) (m : onRow key lines most ∈ L := by listed) : |line width ρ.x (w key) l| ≤ 92714 * most :=
  cauchy_scaled ⟨by omega, by positivity, by omega⟩ s.x (by simpa [along] using (h _ m).2 l hl)
end KL.Super.Hybrid
