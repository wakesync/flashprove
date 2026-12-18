-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. ArkLib (Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part.
Cb/Bridge/CodeListRSFromLines.lean: arithmetic and counting for agreement of Reed-Solomon codes
below the Johnson radius. It proves nothing on codes by itself.

The parameters: degree bound D := k (polynomials of degree at most k), agreement threshold
A := n - e, and slack above the Johnson fraction eta := 1 - sqrt(k/n) - e/n (`etaOf`).

This file does not count as written independently of a file of
ArkLib that is not in ThirdParty/ArkLib:
ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/Johnson/Probability.lean
(https://github.com/Verified-zkEVM/ArkLib, commit 2817d8c7d2f28d706b17f8de0f885880d0b2eb13,
Copyright ArkLib Contributors, Apache-2.0). What is alike: with that file, the division into two
files; with two further files of ArkLib, the form of `LineFact` and the steps of the proof of
`bchks46_of_lineFact`‡. The last two rows of Library/ThirdParty/TAKEN-OVER.tsv tell what this file and
Cb/Bridge/CodeListRSProved.lean take over from ArkLib, and from which files.
-/
import Mathlib.FieldTheory.Finite.Extension
import Cb.Gen.CodeListRS
import Mathlib.Algebra.Order.Chebyshev
import Cb.Ld.LdRelRowsEAbs
noncomputable section

set_option autoImplicit false

namespace Cb.Bridge
open Prob Polynomial

/-! ## Arithmetic -/

/-- The slack above the Johnson agreement fraction at the radius e / n. -/
def etaOf (n k e : ℕ) : ℝ := 1 - Real.sqrt ((k : ℝ) / n) - (e : ℝ) / n

/-- The premises of `BCHKS46` use truncated subtraction on natural numbers. They still give e < n,
k ≤ n - 2 and 2 ≤ n, so neither n - e nor n - 2 is truncated. -/
theorem side {n k e : ℕ} (he : 0 < e) (h : n * k < (n - e) ^ 2) : e < n ∧ k ≤ n - 2 ∧ 2 ≤ n := by
  have hen : e < n := by
    by_contra hc
    have h0 : n - e = 0 := by omega
    rw [h0] at h
    simp at h
  refine ⟨hen, ?_, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : (m + 2 - e) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (m + 2) * k < (m + 1) ^ 2 := lt_of_lt_of_le h h1
  by_contra hc
  have hk' : m + 1 ≤ k := by omega
  have h3 : (m + 2) * (m + 1) ≤ (m + 2) * k := Nat.mul_le_mul_left (m + 2) hk'
  nlinarith [h2, h3]

/-- The premise n k < (n - e)^2 makes the slack positive. -/
theorem eta_pos {n k e : ℕ} (hen : e < n) (h : n * k < (n - e) ^ 2) : 0 < etaOf n k e := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n - e : ℕ) : ℝ) = (n : ℝ) - e := Nat.cast_sub hen.le
  have hR : (n : ℝ) * k < ((n : ℝ) - e) ^ 2 := by
    have h' : ((n * k : ℕ) : ℝ) < (((n - e) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_pow, hcast] at h'
    exact h'
  have hpos : 0 < 1 - (e : ℝ) / n := by
    rw [sub_pos, div_lt_one hn]; exact_mod_cast hen
  have hs : Real.sqrt ((k : ℝ) / n) < 1 - (e : ℝ) / n := by
    rw [Real.sqrt_lt' hpos, div_lt_iff₀ hn]
    have hid : (1 - (e : ℝ) / n) ^ 2 * n = ((n : ℝ) - e) ^ 2 / n := by field_simp
    rw [hid, lt_div_iff₀ hn]
    linarith [hR]
  unfold etaOf; linarith

/-- At this slack the agreement fraction is 1 - e/n. -/
theorem agreement_eq (n k e : ℕ) :
    Real.sqrt ((k : ℝ) / n) + etaOf n k e = 1 - (e : ℝ) / n := by
  unfold etaOf; ring

/-- At this slack the agreement threshold is n - e. -/
theorem threshold {n k e : ℕ} (hen : e < n) :
    (Real.sqrt ((k : ℝ) / n) + etaOf n k e) * n ≤ ((n - e : ℕ) : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [agreement_eq, Nat.cast_sub hen.le]
  apply le_of_eq; field_simp

/-! ## Counting -/

/-- If every element with the property P lies in the finite set s, then `cnt P` is at most the size
of s. -/
theorem cnt_le_card_of_mem {α : Type} [Finite α] (P : α → Prop) (s : Finset α)
    (h : ∀ a, P a → a ∈ s) : cnt P ≤ s.card := by
  have h1 : cnt P ≤ Nat.card {a : α // a ∈ s} :=
    Nat.card_le_card_of_injective (fun a : {a : α // P a} => (⟨a.1, h a.1 a.2⟩ : {a : α // a ∈ s}))
      (fun _ _ hab => Subtype.ext (congrArg (fun y : {a : α // a ∈ s} => y.1) hab))
  have h2 : Nat.card {a : α // a ∈ s} = s.card := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe s
  omega

end Cb.Bridge
