-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How the list of a binary root shrinks as its rows are folded (spec/SECURITY.md, 4.1). This only prices the tosses. -/
import KL.FoldMath
namespace Readable
open KL List

/-- The code whose list the outside points test, and the lines of the two folding tosses, each with its gap (KL.Halvings). -/
structure FoldPlan where
  (code : KL.Code) (first second : List Halving × ℕ)
instance : Inhabited FoldPlan := ⟨⟨⟨0, 0, 0, 0, 0⟩, default, default⟩⟩
/-- From Johnson's bound, the square root of n x length, the agreement rises in seven equal steps to what the positions test. -/
def foldPlan (n length opened : ℕ) : FoldPlan :=
  let johnson := (range 32).foldl (fun x _ => (x + n * length / x) / 2) n + 1; let step := johnson / (20 * opened)
  let errors (j : ℕ) := n - (johnson + step * j); let slack (j : ℕ) := johnson / (step * j) + 1
  let line (j : ℕ) : Halving := ⟨errors j, slack j, strayTop (errors (j - 1)) (errors j) * 5 / 4 + 2⟩
  ⟨{ n, len := length, e := errors 1, slack := slack 1 }, ([2, 3, 4].map line, 118), ([5, 6, 7].map line, 160)⟩
namespace FoldPlan
variable (x : FoldPlan)
def fits : Bool := x.code.johnson ∧ x.code.n ≤ 2 ^ 32 ∧ Halvings.fit x.code x.code.e [x.first, x.second]
def pointsRisk (m : ℕ) : ℚ≥0 :=
  (x.code.list ^ 2 + Halvings.need x.code x.code.e [x.first, x.second]) * x.code.len ^ m / (2 ^ coinBits) ^ m
def foldRisk (round : ℕ) : ℚ≥0 :=
  let t := if round = 0 then x.first else x.second; linesMiss x.code t.1 / 2 ^ coinBits + 1 / 2 ^ t.2
def positionsRisk (opened : ℕ) : ℚ≥0 := errSpots x.code.n (leftBy (leftBy x.code.e x.first.1) x.second.1) opened
end FoldPlan
end Readable
