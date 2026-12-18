-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarNarrow.lean: where the first program of the far function has tables (functions/far/FUNCTION.md, section 2). -/
import KL.FarF
namespace KL.Far
open Finset Bf16

/-- The size of v, rounded up to four bits, or 2 low if it is under low. -/
def cap (low v : ℚ) : ℚ := let u : ℚ := 2 ^ (Int.log 2 |v| - 3); if |v| < low then 2 * low else (⌊|v| / u⌋ + 1) * u
def extent (low : ℚ) (v : ℕ → ℚ) : ℚ := ∑ c ∈ range 128, cap low (v c) ^ 2
/-- **A layer is narrow** on the first n rows. Keys are divided by a power of two, and their queries multiplied by it. Then reference and lengths
bound the scores, the weights add up to over 2 ^ -8, and the cells of all keys up to the end of the row's band lie in the table, those of later keys with an offset. -/
def Narrow (Z : Frame) (chunk : ℕ) (w : Layer) (x : ℕ → ℕ → ℚ) (band offset n : ℕ) : Prop := ∃ (lift : ℕ → ℤ) (longest : ℕ → ℚ),
  (∀ g < Z.sources, (-99 ≤ lift g ∧ lift g ≤ 113) ∧ longest g ≤ 1 ∧ ∀ j < n, extent (1 / 1024) (key Z chunk w x j g · * 2 ^ (-lift g)) ≤ longest g) ∧
  ∀ t < n, ∀ h < Z.heads, let q := extent (1 / 4) (query Z chunk w x t h · * 2 ^ ⌊source Z w h (lift ·)⌋)
    let r := reference Z chunk w x t h; let y j := cellOf r (score Z chunk w x t h j)
    q ≤ 2 ^ 28 ∧ (source Z w h 1 = 1 → (|r| ≤ 126 ∧ q * source Z w h longest ≤ (64 * (126 - |r|)) ^ 2) ∧ 1 / 256 < ∑ j ∈ seen chunk w t, decay (y j) ∧
      (∀ j ∈ seen chunk w t, y j < 130560) ∧ ∀ j < n, t < j → j / band = t / band → 0 ≤ y j + offset ∧ y j + offset < 130560)
end KL.Far
