-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CondClass.lean: masks, switches and ends of a class, as plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondKit
noncomputable section
open Finset
open scoped Classical
namespace Conditions
def IsMask (W : Tensors) (layer : ℕ) (name : String)
    (entries grain n : ℕ) : Prop :=
  n ≤ entries ∧ grain ∣ n ∧ ∀ j < entries,
    W layer (name ++ "*") [j] = (if j < n then 1 else 0) ∧
    W layer name [j / grain] = (if j < n then 1 else 0)
/-- For so many tokens, bytes of the head's input and live channels, with 4096 times the input's squared length. -/
def AllowsEnds (W : Tensors) (tokens outputs n : ℕ) (squares : ℤ) : Prop :=
  let number (name : String) : ℤ := W 0 ("model/" ++ name) [0]
  ((∀ x ∈ [("wide", 8), ("half_root", 7), ("turn", 14),
      ("head_cap", 44), ("gain", 7)],
      0 ≤ number x.1 ∧ number x.1 < 2 ^ x.2) ∧
    n ≤ number "wide" ^ 2 ∧ n < 4 * (number "half_root" + 1) ^ 2) ∧
  (∀ u < tokens, ∀ c < 8192,
    W 0 "embedding/lines" [u, c] ∈
      Set.Icc (-2 ^ 22 - 32896) (2 ^ 22 + 32639) ∧
    (n ≤ c → W 0 "embedding/lines" [u, c] = 0)) ∧
  HasBits 15 [tokens, 3 * 8192] (W 0 "head/lines") ∧
  (∀ u < tokens, ∀ j < 3, ∀ c < 8192, n ≤ c ∨ outputs ≤ j →
    W 0 "head/lines" [u, 8192 * j + c] = 0) ∧
  W 0 "head/unused" [0] = 0 ∧
  (∀ u < tokens, W 0 "head/unused" [u] ∈ Set.Icc 0 1 ∧
    ∑ c ∈ range (3 * 8192), W 0 "head/lines" [u, c] ^ 2 ≤
      number "head_cap" * (1 - W 0 "head/unused" [u])) ∧
  number "gain" ^ 2 * number "head_cap" * squares ≤
    4096 * (2 ^ 31 - 33 * 2 ^ 21) ^ 2
end Conditions
