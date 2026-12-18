-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The points at drawn places. A sum over all places v of [v is place s] g (point v) is g (point (place s)). -/
import FV.Lower.Job
namespace FV.Low
open KL (Var)

namespace Places
def points (R : Base) (r : Reg) (count n : ℕ) : M Reg :=
  if R matches .late _ | .G | .L then throw "this ring has no points" else emit .table 0 [r] [if R = .F then 0 else 1, count, n]

/-- The points at the places plus c. -/
def shifted (R : Base) (r : Reg) (count n c : ℕ) : M Reg :=
  if c = 0 then points R r count n else emit .far 42 [r] [count, n, c] >>= (points R · count (c + n))

/-- A factor at the point of place c + v, as one at entry s of the points p. -/
def moved (p : Reg) (count c : ℕ) (s : Lin) (v : Var) (f : Fac) : M Fac := do
  let x := f.args.headD ⟨0, []⟩
  need (f.args = [x, ⟨c, [(1, v)]⟩] ∧ v ∉ x.vars) s!"places: {f} isn't read at the place {v}"
  match f.kind with
  | .pointPower => pure (if x = ⟨1, []⟩ then .table p s else ⟨.power p count, [x, s]⟩)
  | .pointBasis => pure ⟨.basis p count 0 32, [x, s]⟩
  | _ => throw s!"places: {f} is read at a drawn place"

/-- Sums out v, in a job whose factors are [v is place s of r] and these others. -/
def one (R : Base) (j : Job) (r : Reg) (count n : ℕ) (s : Lin) (v : Var) (others : List Fac) : M Job := do
  need (0 < n ∧ n ≤ v.top + 1 ∧ s.hi.toNat < count ∧ v ∉ s.vars) s!"places: not a sum over all places: {j}"
  let c := (others.find? (v ∈ ·.vars)).elim 0 fun f => (f.args.getD 1 ⟨0, []⟩).c.toNat
  let p ← shifted R r count n c
  let new ← (others.filter (v ∈ ·.vars)).mapM (moved p count c s v)
  j.summed [v] new (others.filter (v ∉ ·.vars))

def all (R : Base) : (fuel : ℕ) → Pass
  | 0, j => throw s!"places: too many in {j}"
  | fuel + 1, j => match j.fs.partition (·.kind matches .place ..) with
    | ([], _) => do
      need (j.fs.all (!·.kind matches .pointPower | .pointBasis)) s!"places: a point at no drawn place in {j}"
      pure [j]
    | (⟨.place r count n, [s, ⟨0, [(1, v)]⟩]⟩ :: more, rest) => one R j r count n s v (more ++ rest) >>= all R fuel
    | _ => throw s!"places: the place isn't a variable in {j}"
end Places

/-- Leaves no factor of the kinds place, pointPower and pointBasis. -/
def places (R : Base) : Pass := Places.all R 16
end FV.Low
