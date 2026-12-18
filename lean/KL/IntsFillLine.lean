-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsFillLine.lean: sums on features under a cap, and norms whose words suit their inputs. -/
import KL.IntsFillNorm
namespace KL.Ints
open Finset Function Spec Nemotron
/-- A row of 11-bit inputs, no longer than this around their middle. -/
def Input (width : ℕ) (length : ℤ) (n : ℕ → ℤ) : Prop := (∀ c < width, 0 ≤ n c ∧ n c < 2048) ∧ ∑ c ∈ range width, (n c - 1024) ^ 2 ≤ length ^ 2
/-- The features are these multiples of the gauge's rows. -/
def Gauges (code : Code) (G : List (List ℤ)) (off : ℤ) (m : ℤ → ℕ → ℤ) : Prop := G.length = code.length ∧ ∀ n : ℕ, n < 2048 →
  (∀ j < code.length, 65536 * code.feature n j = ∑ a ∈ range code.length, m n a * (G.getD a []).getD j 0) ∧ ∑ a ∈ range code.length, m n a ^ 2 ≤ 4096 * ((n - 1024) ^ 2 + off)
theorem fine_gauges : Gauges codeFine gaugeFine 225 fun n a => if a = 0 then 64 * (n - 1024) else 1024 * (codeFine.feature n 0 + codeFine.feature n 1) - 224 * (n - 1024) := by unfold Gauges; decide +kernel
theorem finest_gauges : Gauges codeFinest gaugeFinest 9770 fun n a => let u := (112 * (n - 1024) - 1024 * codeFinest.feature n 2) / 3
    if a = 0 then 64 * (n - 1024) else if a = 1 then 1024 * codeFinest.feature n 0 - 96 * (n - 1024) - 2 * u else u := by unfold Gauges; decide +kernel
theorem Gauges.line {code G off m width length cap A} {n : ℕ → ℤ} {w : List ℕ → ℤ} (g : Gauges code G off m) (hn : Input width length n) (hw : Capped G width cap w) (hA : 0 ≤ A)
    (h : (length ^ 2 + width * off) * cap ≤ (1024 * A) ^ 2) : |∑ j ∈ range code.length, ∑ c ∈ range width, code.feature (n c) j * w [j, c]| ≤ A := by
  have p (c) (hc : c ∈ range width) := by
    have := hn.1 c (mem_range.1 hc); have q := g.2 (n c).toNat (by omega)
    rw [Int.toNat_of_nonneg this.1] at q; exact q
  have e : 65536 * ∑ j ∈ range code.length, ∑ c ∈ range width, code.feature (n c) j * w [j, c] = ∑ a ∈ range code.length, ∑ c ∈ range width, m (n c) a * gauged G w a c := by
    rw [sum_comm, mul_sum, sum_comm (t := range width)]
    refine sum_congr rfl fun c hc => ?_
    simp only [gauged, g.1, mul_sum, ← mul_assoc]
    rw [sum_comm]; exact sum_congr rfl fun j hj => by rw [(p c hc).1 j (mem_range.1 hj), sum_mul]
  have s := sum_le_sum fun c hc => (p c hc).2
  have l := hn.2
  rw [sum_comm, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s
  rw [Capped, g.1] at hw
  simp only [← sum_product'] at e s hw
  have u := (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul (s.trans (show _ ≤ 4096 * (length ^ 2 + width * off) by linarith)) hw (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans (s.trans (by linarith))))
  rw [← e] at u; rw [← sum_product']
  exact abs_le_of_sq_le_sq (by linarith) hA

namespace Norm
variable (N : Norm) (w : Layer) {V : ℕ → ℤ} {length : ℤ}
def longest (length : ℤ) : ℤ := max ((length ^ 2 + word w ("words/" ++ N.name ++ "_eps")).sqrt + 1) (N.floor w)
/-- For all inputs up to this length, L and m fit their planes. -/
def Suits (length : ℤ) : Prop := N.target / N.longest w 0 < 2 ^ N.m ∧ N.longest w length < 2 ^ N.root
def Carries (length : ℤ) : Prop := word w "words/gain" * N.longest w length / 2 ^ 32 + 1 < 2 ^ N.spill
variable {N w}
theorem length_range (hV : ∑ c ∈ range N.width, V c ^ 2 ≤ length ^ 2) : 0 < N.longest w 0 ∧ N.longest w 0 ≤ N.length w V ∧ N.length w V ≤ N.longest w length := by
  have m {x y : ℤ} (h : x ≤ y) : max (x.sqrt + 1) (N.floor w) ≤ max (y.sqrt + 1) (N.floor w) := max_le_max_right _ (add_le_add_left (Int.ofNat_le.2 (Nat.sqrt_le_sqrt (Int.toNat_le_toNat h))) 1)
  exact ⟨lt_max_of_lt_left (Int.lt_add_one_of_le (Int.sqrt_nonneg _)), m (add_le_add_left (sum_nonneg fun _ _ => mul_self_nonneg _) _), m (add_le_add_left (by simpa only [sq] using hV) _)⟩
theorem Suits.fits (h : N.Suits w length) (ok : N.roomy) (he : 0 ≤ word w ("words/" ++ N.name ++ "_eps")) (hf : 0 ≤ N.floor w ∧ N.floor w ≤ 2 ^ N.floorBits) (hV : ∑ c ∈ range N.width, V c ^ 2 ≤ length ^ 2) : N.Fits w V :=
  have r := length_range (w := w) hV
  ⟨he, hf, r.2.2.trans_lt h.2, (Int.le_ediv_of_mul_le r.1 ((mul_le_mul_of_nonneg_left r.2.1 (Int.ediv_nonneg (of_decide_eq_true ok).2.1 (by omega))).trans (Int.ediv_mul_le _ (by omega)))).trans_lt h.1⟩
theorem Carries.fits (h : N.Carries w length) (hg : 0 ≤ word w "words/gain") (hV : ∑ c ∈ range N.width, V c ^ 2 ≤ length ^ 2) :
    round (word w "words/gain" * N.length w V) 32 < 2 ^ N.spill ∧ 0 ≤ (N.row w V).carry ∧ (N.row w V).carry < 2 ^ 24 := by
  have r := length_range (w := w) hV
  have := mul_le_mul_of_nonneg_left r.2.2 hg; have := mul_nonneg hg (r.1.le.trans r.2.1)
  simp only [Carries, row, round] at h ⊢; omega
theorem input (ok : N.roomy) (he : 0 ≤ word w ("words/" ++ N.name ++ "_eps")) {h L : ℤ} (hh : 0 ≤ h) (hn : N.width ≤ (2 * h) ^ 2) (hL : N.target ≤ 2 ^ N.shift * (8 * L)) : Input N.width (L + h) (N.code w V · / 8) :=
  ⟨fun c _ => by have := code_range (w := w) (V := V) ok c; dsimp only; omega, by have := (lengths (V := V) ok he (by omega) hn hL).2.1; simp only [mul_pow, ← mul_sum] at this; linarith⟩
end Norm
theorem Input.mono {width L L' n} (h : Input width L n) (hL : L ^ 2 ≤ L' ^ 2 := by norm_num) : Input width L' n := ⟨h.1, h.2.trans hL⟩
/-- A share of the input is no longer than the input. -/
theorem Input.share {width L S} {code : ℕ → ℤ} (h : Input width L (code · / 8)) (hS : 0 ≤ S ∧ S ≤ 2048) : Input width L fun c => round (S * sixteenths (code c)) 15 + 1024 := by
  have p (c) : 0 ≤ sixteenths (code c) ∧ 0 ≤ S * sixteenths (code c) ∧ S * sixteenths (code c) ≤ 2048 * sixteenths (code c) ∨ sixteenths (code c) ≤ 0 ∧ S * sixteenths (code c) ≤ 0 ∧ 2048 * sixteenths (code c) ≤ S * sixteenths (code c) :=
    (le_total 0 _).imp (fun u => ⟨u, by nlinarith, by nlinarith⟩) fun u => ⟨u, by nlinarith, by nlinarith⟩
  refine ⟨fun c m => ?_, (sum_le_sum fun c _ => sq_le_sq.2 ?_).trans h.2⟩
  all_goals have := p c; have := h.1 c; simp only [round, abs_eq_max_neg] at *; generalize S * _ = y at *; unfold sixteenths at *; omega
theorem entries_short {n} {f : ℕ → ℤ} {A h : ℤ} (hf : ∀ c < n, |f c| ≤ A) (hn : n ≤ h ^ 2) : ∑ c ∈ range n, f c ^ 2 ≤ (h * A) ^ 2 := by
  have := (abs_le.1 (abs_sum_le fun c m => abs_mul_le (hf c m) (hf c m))).2
  simp only [← sq] at this; exact this.trans (mul_pow h A 2 ▸ mul_le_mul_of_nonneg_right hn (sq_nonneg _))
end KL.Ints
