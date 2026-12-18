-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/RegimeBounds.lean: Reed-Solomon words near a table, the challenges at which a line of tables comes near the code,
and the bounds on both below the Johnson radius.
-/
import Face.CompilerRounds

set_option autoImplicit false

namespace FlashProve.Regime
open Polynomial

section
variable {K Row : Type} [Field K] {n : ℕ} (points : Fin n → K) (k agreement : ℕ)

/-- On these places the word takes the values of a polynomial of degree below k. -/
def IsCodeWordOn (word : Fin n → K) (places : Finset (Fin n)) : Prop :=
  ∃ polynomial : K[X], polynomial.degree < k ∧ ∀ place ∈ places, word place = polynomial.eval (points place)

/-- **The list of a table**: a polynomial of degree below k for each row, all agreeing with the table on one set of at
least so many columns. -/
def nearWords (table : Row → Fin n → K) : Set (Row → K[X]) :=
  {words | (∀ row, (words row).degree < k) ∧ ∃ places : Finset (Fin n), agreement ≤ places.card ∧
    ∀ row, ∀ place ∈ places, table row place = (words row).eval (points place)}

/-- **The bad challenges of a line** (mutual correlated agreement): on some set of at least so many columns all rows of
first + z second are code words, and not all rows of first and of second are. -/
def badChallenges (first second : Row → Fin n → K) : Set K :=
  {z | ∃ places : Finset (Fin n), agreement ≤ places.card ∧
    (∀ row, IsCodeWordOn points k (fun place => first row place + z * second row place) places) ∧
    ¬ ∀ row, IsCodeWordOn points k (first row) places ∧ IsCodeWordOn points k (second row) places}
end

/-- (8 / 3) n (m + 1 / 2) ^ 3 / ρ, where ρ = (k - 1) / n, η = agreement / n - √ρ and m = max ⌈√ρ / (2 η)⌉ 3. -/
noncomputable def challengeBound (n k agreement : ℕ) : ℝ :=
  let ρ : ℝ := (k - 1) / n
  let η : ℝ := agreement / n - √ρ
  let m : ℕ := max ⌈√ρ / (2 * η)⌉₊ 3
  8 / 3 * n * (m + 1 / 2) ^ 3 / ρ

/-- Johnson's bound n (a - (k - 1)) / (a ^ 2 - n (k - 1)), rounded down. -/
def johnsonListBound (n k agreement : ℕ) : ℕ := n * (agreement - (k - 1)) / (agreement ^ 2 - n * (k - 1))

/-- (2 m + 1) ^ 3 n ^ 2 / (3 (k - 1)), rounded down, with m = max ⌈slack / 2⌉ 3. -/
def closedChallengeBound (n k slack : ℕ) : ℕ := (2 * max ((slack + 1) / 2) 3 + 1) ^ 3 * n ^ 2 / (3 * (k - 1))

end FlashProve.Regime
