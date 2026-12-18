-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadGaps.lean: gaps and ranks of the experts (after WideFillRanks). -/
import KL.BroadFacts
namespace KL.Broad
open Finset Function Spec KL.Ints
theorem number_lt {k} (h : k < 256) : 0 ≤ number k ∧ number k < 256 := by unfold number; omega
theorem number_inj {x y} (hx : x < 256) (hy : y < 256) {n : ℤ} (h : number x = number y + 256 * n) : x = y := by
  have := number_lt hx; have := number_lt hy; obtain rfl : n = 0 := by omega
  unfold number at h; have : x % 8 = y % 8 := by omega
  omega
theorem ranked_is {n : ℕ} {K : ℕ → ℤ} (inj : ∀ x < n + 1, ∀ y < n + 1, K x = K y → x = y) {c p : ℕ → ℕ} (hc : c = fun e => #{x ∈ range (n + 1) | K e < K x}) (hp : p = fun r => first (fun e => if c e = r then 1 else 0) n) :
    (∀ x < n + 1, ∀ y < n + 1, K x < K y ↔ c y < c x) ∧ ∀ r < n + 1, p r < n + 1 ∧ c (p r) = r := by
  have lt (x y) (hy : y < n + 1) (h : K x < K y) : c y < c x := hc ▸ card_lt_card ⟨fun z m => by simp only [mem_filter] at m ⊢; exact ⟨m.1, by omega⟩, fun m => by simpa using @m y (mem_filter.2 ⟨mem_range.2 hy, h⟩)⟩
  have iff (x) (hx : x < n + 1) (y) (hy : y < n + 1) : K x < K y ↔ c y < c x := ⟨lt x y hy, fun h => by
    by_contra q
    rcases (not_lt.1 q).eq_or_lt with q | q
    exacts [by rw [inj y hy x hx q] at h; omega, by have := lt y x hx q; omega]⟩
  refine ⟨iff, fun r hr => ?_⟩
  obtain ⟨x, hx, e⟩ := surj_on_of_inj_on_of_card_le (s := range (n + 1)) (t := range (n + 1)) (fun x _ => c x)
    (fun x m => mem_range.2 (hc ▸ (card_lt_card (filter_ssubset.2 ⟨x, m, lt_irrefl (K x)⟩)).trans_eq (card_range _)))
    (fun x y m m' h => inj x (mem_range.1 m) y (mem_range.1 m') (by have := iff x (mem_range.1 m) y (mem_range.1 m'); have := iff y (mem_range.1 m') x (mem_range.1 m); omega)) le_rfl r (mem_range.2 hr)
  have := Wide.first_is (fun e => if c e = r then (1 : ℤ) else 0) n
  have := this.2.1 x (by simpa [Nat.lt_succ_iff] using hx)
  subst hp; dsimp only; omega

variable [Z : Shape] [Reach] {w : Layer} {L : ℕ → ℤ}
variable (L) in
/-- The expert without a gap. -/
def leading : ℕ := first (fun x => 256 * L x - number x) Z.e
variable (z : Z.e < 256)
include z
theorem gap_is (L) : (leading L < Z.e + 1 ∧ L (leading L) = largest L Z.e) ∧ (∀ k, gap L k = 256 * (largest L Z.e - L k) + number k - number (leading L)) ∧ ∀ k < Z.e + 1, 0 ≤ gap L k ∧ (gap L k = 0 ↔ k = leading L) := by
  obtain ⟨p, q, -⟩ : leading L ≤ Z.e ∧ (∀ k ≤ Z.e, 256 * L k - number k ≤ 256 * L (leading L) - number (leading L)) ∧ _ := Wide.first_is (fun x => 256 * L x - number x) Z.e
  have g (k) : gap L k = 256 * L (leading L) - number (leading L) - (256 * L k - number k) := rfl
  have l := largest_eq (f := L) (fun k m => by have := q k m; unfold number at this; omega) ⟨_, p, rfl⟩
  exact ⟨⟨by omega, l.symm⟩, fun k => by rw [g, l]; ring, fun k m => by have := q k (by omega); rw [g]; exact ⟨by omega, fun c => number_inj (by omega) (by omega) (n := L k - L (leading L)) (by omega), fun c => by rw [← c]; ring⟩⟩
theorem key_inj : ∀ x < Z.e + 1, ∀ y < Z.e + 1, keyOf w L x = keyOf w L y → x = y := fun x _ y _ h => number_inj (by omega) (by omega) (n := (number x - number y) / 256) (by unfold keyOf gap at h; omega)
theorem ranked_order (w L) : ∃ c : ℕ → ℕ, (∀ x < Z.e + 1, ∀ y < Z.e + 1, keyOf w L x < keyOf w L y ↔ c y < c x) ∧ ∀ r < Z.e + 1, ranked w L r < Z.e + 1 ∧ c (ranked w L r) = r := ⟨_, ranked_is (key_inj z) rfl rfl⟩
theorem power_le (L) {k} (hk : k < Z.e + 1) : 0 ≤ powerOf L k ∧ powerOf L k ≤ 16384 * 505 := by
  have := ((gap_is z L).2.2 k hk).1; rw [powerOf, finer_exp, finer_exp]; exact power_range (by omega)
theorem Ranks.gaps (R : Ranks w L) (k) (hk : k < Z.e + 1) : (0 ≤ gap L k ∧ gap L k < 2 ^ 51) ∧ (gap L k = 0 ↔ k = leading L) ∧ |lifted w L k| ≤ 2 ^ 51 ∧ 0 ≤ powerOf L k ∧ powerOf L k ≤ 16384 * 505 := by
  obtain ⟨p, q, r⟩ := gap_is z L
  have := q k; have := abs_le.1 (R.logits k hk); have := abs_le.1 (R.logits _ p.1); have := abs_le.1 R.lift; have := number_lt (k := k) (by omega); have := number_lt (k := leading L) (by omega)
  exact ⟨⟨(r k hk).1, by omega⟩, (r k hk).2, by rw [lifted, abs_le]; omega, power_le z L hk⟩
omit z in
theorem ranked_lt (w L r) : ranked w L r < Z.e + 1 := Nat.lt_succ_of_le (Wide.first_is ..).1
end KL.Broad
