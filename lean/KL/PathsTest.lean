-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsTest.lean: what a seal asks of the steps under a key. -/
import KL.PathsForm
import KL.Act
namespace KL
/-- A bound on the hash queries of the steps. -/
def Ops.asks : Ops → ℕ
  | .reject | .check _ => 0
  | .draw _ counts _ o => counts.sum + 5 + o.asks
  | .commit _ _ _ o => 2 + o.asks
  | .query _ _ _ s _ _ o => 46 * (s + 1) + 1 + o.asks
  | .send _ _ o | .define _ _ _ o | .ghost _ _ o | .routine _ _ o => o.asks
def Ops.narrow : Ops → Bool
  | .reject | .check _ => true
  | .commit _ n _ o => n ≤ 2 ^ 35 && o.narrow
  | .draw _ _ _ o | .query _ _ _ _ _ _ o | .send _ _ o | .define _ _ _ o | .ghost _ _ o | .routine _ _ o => o.narrow
/-- The steps have a form under keys, which asks few hashes, and in which neither a step that counts nor one of these checks reads the errors. -/
def Public.deaf (n rows : ℕ) (checks : List Claim) (o : Ops) : Bool :=
  (keyed n rows 0 o).any fun o => o.narrow ∧ o.asks ≤ 2 ^ 47 ∧ indexErrors ∉ (Act.trim (Act.Need.all {} (Act.bodies checks)) o).2.ids
/-- **The test** of both attempts, their own checks, the batch's data leaves, and those that places fill. -/
def Public.fit (first second : Ops) (checks checks' : List Claim) (base lists : List ℕ) : Bool := let D := front first
  (sizes D).any fun q => front second = D ∧ (∀ i ∈ reads D, i ∉ [givenAns, givenZ, guardAns, guardZ, indexZ, indexErrors] ++ lists) ∧ (indexZ ∈ base ∧ indexErrors ∈ base) ∧
    deaf q.1 q.2.2 checks first ∧ ((second, checks') = (first, checks) ∨ deaf q.1 q.2.2 checks' second)
/-- The same for a one-time program, which ends in these leaves. -/
def Public.deafTo (n rows : ℕ) (ends : List ℕ) (o : Ops) : Bool :=
  (keyed n rows 0 o).any fun o => o.narrow ∧ o.asks ≤ 2 ^ 45 ∧ indexErrors ∉ (Act.trim (Act.Need.add {} ends []) o).2.ids
/-- **The test** of a one-time program's attempts, the leaves in which they end, its data leaves, and its index's rows and code. -/
def Public.fitOnce (first second : Ops) (ends ends' base : List ℕ) (near : Option (ℕ × Code)) : Bool := let D := front first
  near.any fun x => sizes D = some (x.2.n, x.2.len, x.1) ∧ front second = D ∧ (∀ i ∈ reads D, i ∈ base ∧ i ∉ [dom, givenAns, givenZ, indexZ, indexErrors]) ∧ (indexZ ∉ base ∧ indexErrors ∉ base) ∧
    (x.2.johnson ∧ x.2.skip = 0 ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140) ∧ deafTo x.2.n x.1 ends first ∧ ((second, ends') = (first, ends) ∨ deafTo x.2.n x.1 ends' second)
end KL
