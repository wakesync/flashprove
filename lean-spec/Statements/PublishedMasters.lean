-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.DescriptionTools
import Statements.PickedDescriptions
import Statements.ReferenceSeparators
import Statements.Together
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Algorithms with given coins.** A randomized oracle algorithm and a sequence of numbers, its _coins_, give a deterministic algorithm, in which each draw from $\{0, \dots, n\}$ is the next coin modulo $n + 1$. -/
def RandomizedAlgorithm.withCoins {α : Type} :
    RandomizedAlgorithm α → (ℕ → ℕ) → DeterministicAlgorithm α
  | .done result, _ => .done result
  | .query input next, coins =>
      .query input fun answer => (next answer).withCoins coins
  | .sample bound next, coins =>
      (next (.ofNat (bound + 1) (coins 0))).withCoins (coins <| · + 1)

/-! **Published randomness.** _Published randomness_ consists of a tag, a list of at most $2^{43}$ strings of bytes, the _hash inputs_, and a map from lists of hashes to sequences of natural numbers. The tag is a number below $128$ other than $2$, $3$, $7$, $8$, $12$ and $44$. -/
structure PublishedRandomness where
  tag : ℕ
  inputs : List Bytes
  read : (hashes : List Bytes) → ℕ → ℕ
  free : tag < 128 ∧ tag ∉ [2, 3, 7, 8, 12, 44]
  few : inputs.length ≤ 2 ^ 43

/-! **Execution with published randomness.** An algorithm is run _with published randomness_ in two steps. The hash inputs are hashed with the tag (`tagged`), under the proof-of-work fallback (`withWorkFallback`). The map turns the hashes into a sequence, and the algorithm is run with this sequence as its coins (`RandomizedAlgorithm.withCoins`). -/
def PublishedRandomness.run {α : Type} (coins : PublishedRandomness)
    (A : RandomizedAlgorithm α) : RandomizedAlgorithm α := do
  let hashOf (input : Bytes) := hash (tagged coins.tag input)
  let hashes ← withWorkFallback (coins.inputs.mapM hashOf)
  (A.withCoins (coins.read hashes)).toRandomized

end Statements
