-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LlamaBounds.lean: what the format gives, and the sizes of F's numbers. -/
import KL.LlamaRules
import KL.IntsAttend
import KL.IntsSteps
namespace KL.Llama
open Finset Function Spec Ints Nemotron
variable {w : Layer} {i : ℕ}
variable [R : Reach]
variable [Dial]
omit R in
theorem turn_is : turnBits = 23 ∨ turnBits = 24 := by unfold turnBits; split_ifs <;> simp

structure Half (w : Layer) (name : String) (top : ℕ) (under : List ℕ) : Prop where
  gate : ∀ g ≤ top, ∀ j < 128, ∀ f < 2, ∀ c < 5120, |w (name ++ "gate") (under ++ [g, j, f, c])| ≤ 128
  up : ∀ g ≤ top, ∀ j < 128, ∀ f < 2, ∀ c < 5120, |w (name ++ "up") (under ++ [g, j, f, c])| ≤ 128
  down : ∀ c < 5120, ∀ g ≤ top, ∀ j < 128, |w (name ++ "down") (under ++ [c, g, j])| ≤ 512
  times : ∀ g ≤ top, 0 ≤ w ("words/" ++ name ++ "times") [g] ∧ w ("words/" ++ name ++ "times") [g] ≤ 127
  counts : ∀ g ≤ top, |w ("words/" ++ name ++ "counts") [g]| ≤ 2 ^ 22
  short : Short w name top
structure Facts (w : Layer) (i : ℕ) : Prop where
  q : ∀ g < 5, ∀ h < 8, ∀ p < 2, ∀ c < 64, ∀ f < 3, ∀ d < 5120, |w "q" [g, h, p, c, f, d]| ≤ 128
  kv : ∀ key ∈ ["k", "v"], ∀ h < 8, ∀ p < 2, ∀ c < 64, |w ("first_" ++ key) [h, p, c]| ≤ 2 ^ 22 ∧ ∀ f < 3, ∀ d < 5120, |w key [h, p, c, f, d]| ≤ 128
  o : ∀ d < 5120, ∀ g < 5, ∀ h < 8, ∀ p < 2, ∀ c < 64, |w "o" [d, g, h, p, c]| ≤ 512
  turn : ∀ t < 32 * Reach.spans, ∀ c < 64, |w "words/cos" [t, c]| ≤ 2 ^ 13 ∧ |w "words/sin" [t, c]| ≤ 2 ^ 13
  scaleQ : ∀ g < 5, ∀ h < 8, ∀ c < 64, |w "words/q" [g, h, c]| ≤ 2 ^ 16
  scaleK : ∀ h < 8, ∀ c < 64, |w "words/k" [h, c]| ≤ 2 ^ 16
  scaleO : ∀ g < 5, ∀ h < 8, |w "words/o" [g, h]| ≤ 2 ^ 44
  boost : |word w "words/boost"| ≤ 8 * 2 ^ 22
  weight : |word w "words/weight"| ≤ 8 * 2 ^ 22
  keep : |word w "words/keep"| ≤ 8 * 2 ^ 22
  inner : inner.Words w
  plain : Half w "" (group i).top []
  routed : routes i → ∀ e < 128, (∀ d < 5120, |w "router" [e, d]| ≤ 2 ^ 15) ∧ Half w "routed_" (group i).top [e]
theorem outer_is (i) : (outer i).width = 5120 ∧ (outer i).channel = channel ∧ (outer i).name = "outer" ∧ (outer i).floored = false ∧ (outer i).ok (2 ^ 88) := by
  unfold outer; split_ifs <;> decide
end KL.Llama
