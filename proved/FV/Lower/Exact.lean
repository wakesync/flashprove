-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Ghost.digits. The exact sum is computed modulo p, so bounds on its leaves have to keep it under p / 2. -/
import FV.Lower.Terms
namespace FV.Low
open KL (Var Term Head)

namespace Exact
/-- p / 2 -/
def half : ℕ := 170141183460469231731687303696556752896

/-- No entry's integer is larger in size. -/
def leafBound : Leaf → ℕ
  | .ints _ a => a.foldr (fun x m => max x.natAbs m) 0
  | .picks .. | .marks .. => 1
  | _ => half
def headBound (k : Known) : Head → ℕ
  | .leaf i => k.leaves[i / 8]?.elim half leafBound
  | _ => 1
def termBound (k : Known) (t : Term) : ℕ := t.coef.natAbs * (vol t.bound * (t.fs.map (headBound k ·.1)).prod)
/-- A tie, or a leaf's integer. -/
def whole : Head → Bool | .leaf i => i % 8 = 0 | .tie _ => true | _ => false
/-- The sum is one entry of a leaf, read as a modulus. -/
def isModulus : List Term → Bool | [⟨c, [], [(.leaf i, _)]⟩] => c = 1 ∧ i % 8 = 1 | _ => false
end Exact

open Exact in
def exactDigits (k : Known) (params : List Var) (body : List Term) (shift width count : ℕ) (signed : Bool) : M Leaf := do
  need (shift = 0 ∧ 0 < count) "digits of a sum that has halves"
  need (isModulus body ∨ (∀ t ∈ body, ∀ f ∈ t.fs, whole f.1) ∧ (body.map (termBound k)).sum ≤ half) "digits of a sum that may not fit in an element"
  let sums ← define .F k params (body.map (Term.reid (· / 8))) >>= dense
  need (sums.1 = KL.tops params) "digits: the sum has another shape"
  .table (KL.tops params ++ [count - 1]) <$> emit .view 5 [sums.2] [vol params, width, count, signed.toNat, (isModulus body).toNat]
end FV.Low
