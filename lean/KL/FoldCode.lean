-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldCode.lean: the folded code: leaves of 16 values, its list and the numbers that bound it. -/
import KL.Ext
import HashCore.HashPts
namespace KL
open Finset HashCore

/-- n leaves, len coefficients; the list is of the words that agree on "agree" leaves; D and r are the interpolation's degree and multiplicity; answers leave out the first "skip" coefficients. -/
structure FoldCode where
  (n len agree D r : ℕ)
  skip : ℕ := 0
deriving DecidableEq, Repr
/-- Guruswami and Rudra, with five shifts and 12 windows a leaf: more monomials than conditions, and more zeros than the degree. -/
def FoldCode.ok (C : FoldCode) : Bool := let m := C.D / (C.len - 1)
  12 * C.n * ((C.r + 5).descFactorial 6 / 720) + 5 * (C.len - 1) * ((m + 5).descFactorial 6 / 720) < (C.D + 1) * ((m + 5).descFactorial 5 / 120) ∧
  C.D < 12 * C.r * C.agree ∧ 2 ≤ C.len ∧ C.D < 2 ^ 64 - 1 ∧ C.n ≤ 2 ^ 31 ∧ C.agree ≤ C.n
def FoldCode.list (C : FoldCode) : ℕ := C.D / (C.len - 1) * 2 ^ 256
/-- The last outside point. -/
def foldTop : ℕ := if extTop = 1 then 6 else 3

noncomputable section
namespace Fold
def T : Bf := ⟨2⟩
def cp (be : ℕ → Bf) (x : ℕ) : Bf := be 31 + ∑ b ∈ range 31, if x.testBit b then be b else 0
/-- Point j of leaf a. -/
def pt (a j : ℕ) : Bf := T ^ j * cp HashPts.be a
def ev (k : ℕ) (c : ℕ → Bf) (z : Bf) : Bf := ∑ i ∈ range k, c i * z ^ i
def evK (k : ℕ) (c : ℕ → Bf) (z : Ef) : Ef := ∑ i ∈ range k, Ef.ofB (c i) * z ^ i
def Agree (k : ℕ) (V : ℕ → ℕ → Bf) (c : ℕ → Bf) (a : ℕ) : Prop := ∀ j < 16, V a j = ev k c (pt a j)
/-- The words that agree with the table V [leaf, j] on enough leaves. -/
def lst (C : FoldCode) (V : ℕ → ℕ → Bf) : Set (ℕ → Bf) := {c | (∀ i, C.len ≤ i → c i = 0) ∧ ∃ A ⊆ range C.n, C.agree ≤ #A ∧ ∀ a ∈ A, Agree C.len V c a}
/-- The word without its first coefficients. -/
def past (skip : ℕ) (c : ℕ → Bf) (i : ℕ) : Bf := if skip ≤ i then c i else 0
/-- A word of the list that fits the answers. -/
def member (C : FoldCode) (V : ℕ → ℕ → Bf) (z ans : ℕ → Ef) (c : ℕ → Bf) : Prop := c ∈ lst C V ∧ ∀ i < foldTop + 1, ans i = evK C.len (past C.skip c) (z i)
end Fold
end
end KL
