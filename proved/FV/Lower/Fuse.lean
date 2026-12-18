-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A tie between two mixed radices can solve into thousands of jobs. Then neighbouring digits are first fused into one variable. -/
import FV.Lower.Tables
import FV.Lower.Contract
namespace FV.Low
open KL (Var)

namespace Fuse
/-- a reads u and v only through (v.top + 1) u + v. -/
def inStep (u v : Var) (a : Lin) : Bool := (a.without v).weight u = (v.top + 1 : ℕ) * a.weight v
def onto (u v x : Var) (a : Lin) : Lin := ((a.without v).without u).add ⟨0, [(1, x)]⟩ (a.weight v)
def fused (u v : Var) (j : Job) : M Job := do
  need (u ∈ j.vars ∧ v ∈ j.vars.erase u ∧ (∀ a ∈ j.out, inStep u v a) ∧ ∀ f ∈ j.fs, ∀ a ∈ f.args, inStep u v a) "fused: the digits are read apart"
  let x : Var := ⟨u.top * (v.top + 1) + v.top, j.fresh⟩
  pure ⟨j.coef, (j.vars.erase u).erase v ++ [x], j.out.map (onto u v x), j.fs.map fun f => ⟨f.kind, f.args.map (onto u v x)⟩⟩
def apart (u v : Var) (f : Fac) : Bool := !f.args.all (inStep u v)
/-- The factors that read u and v apart become one table, which doesn't. -/
def joined (R : Base) (u v : Var) (j : Job) : M Job :=
  let on := j.fs.filter (apart u v); let kept := (Contract.variablesOf on).filter (· ∉ [u, v]) ++ [u, v]
  if on.isEmpty then pure j else do j.summed [] [.table (← tabled R on [] kept) (.radix kept)] (j.fs.filter (!apart u v ·))

/-- Only a choice: cuts off the values of a tie's heaviest variable at which it can't hold. -/
def trimming (a : Lin) : Option Solve.Rule := do
  let (m, v) ← Solve.best (fun (x y : ℤ × Var) => y.1.natAbs < x.1.natAbs) a.ms
  let r := a.without v
  let (m, l, h) := if m < 0 then (-m, -r.hi, -r.lo) else (m, r.lo, r.hi)
  let points := [(-(h / m)).toNat, (-l / m + 1).toNat].eraseDups.filter fun x => 0 < x ∧ x ≤ v.top
  if points.isEmpty then none else some (.cut v points)
/-- A tie that gives a variable, always within its range. -/
def clean (j : Job) : Option (ℕ × Solve.Rule) := j.fs.zipIdx.findSome? fun
  | (⟨.within 1, [a]⟩, i) => (a.ms.find? fun m => let b := Lin.add ⟨0, []⟩ (a.without m.2) (-m.1); m.1.natAbs = 1 ∧ 0 ≤ b.lo ∧ b.hi ≤ m.2.top).map (i, .isolate ·.2)
  | _ => none
/-- Solves until only ties of three or more variables are left. -/
def easy : (fuel : ℕ) → Pass
  | 0, j => pure [j]
  | fuel + 1, j => match clean j <|> Solve.choose j with
    | none => pure [j]
    | some (i, rule) => match j.fs[i]? with
      | some ⟨.within n, [a]⟩ =>
        match if (clean j).isNone ∧ n = 1 ∧ 2 < a.ms.length ∧ 0 ≤ a.hi ∧ a.lo ≤ 0 then (trimming a).filter (fun | .cut v _ => j.fs.all fun f => v ∉ f.vars || !(f.kind matches .eq _) | _ => true) else some rule with
        | none => pure [j]
        | some rule => rule.use { j with fs := j.fs.eraseIdx i } n a >>= Pass.all (easy fuel)
      | _ => pure [j]

/-- solve, which gives up after so many steps in all. -/
def bounded : (fuel : ℕ) → List Job → M (List Job)
  | _, [] => pure []
  | 0, _ :: _ => throw "too many jobs"
  | fuel + 1, j :: js => match Solve.choose j with
    | none => (j :: ·) <$> bounded fuel js
    | some (i, rule) => match j.fs[i]? with
      | some ⟨.within n, [a]⟩ => rule.use { j with fs := j.fs.eraseIdx i } n a >>= fun ks => bounded fuel (ks ++ js)
      | _ => throw "not a condition"

/-! ## The choices, on which no proof depends -/

/-- Neighbouring digits of a condition, with the upper one's weight and the size of the table that fusing them takes. -/
def pairs (j : Job) : List (ℤ × ℕ × Var × Var) :=
  (j.fs.filter (·.kind matches .within _)).flatMap fun f => f.args.flatMap fun a => a.ms.flatMap fun (m, u) => a.ms.filterMap fun (n, v) =>
    if u ≠ v ∧ m = (v.top + 1 : ℕ) * n ∧ j.out.all (inStep u v) then
      let on := j.fs.filter (apart u v); let size := if on.isEmpty then 0 else vol (u :: v :: Contract.variablesOf on).eraseDups
      let read (w : Var) := j.fs.any fun f => !(f.kind matches .within _) && w ∈ f.vars
      if size = 0 ∨ size ≤ 8192 ∧ read u ∧ read v ∧ on.all (·.kind matches .table ..) then some (m, size, u, v) else none
    else none
/-- A pair that takes no table, or else the lowest pair of one side. -/
def cheapest (j : Job) : Option (ℕ × Var × Var) :=
  let all := pairs j; let sides := all.partition (0 < ·.1)
  let lowest := [sides.1, sides.2].filterMap (Solve.best fun a b => a.1.natAbs < b.1.natAbs)
  Solve.best (fun a b => a.1 < b.1) ((all.filter (·.2.1 = 0) ++ lowest).map (·.2))
/-- A base at which the tie parts with few carries, though with more than solve allows itself. -/
def base (a : Lin) : Option ℕ :=
  let bases := (a.ms.map (·.1.natAbs)).filter fun (B : ℕ) => 1 < B && Solve.bothSigns (Solve.high a B).ms && Solve.bothSigns (Solve.low a B).ms
  let count (B : ℕ) := (Solve.carries (Solve.low a B) B).2
  (Solve.best (count · < count ·) bases).filter fun B => 2 < count B ∧ count B ≤ 40
/-- In half products. Whoever reads an unlaid job goes through its tables. -/
def cost (j : Job) : ℕ :=
  let vs := j.vars; let mask (us : List Var) := vs.foldr (fun v m => 2 * m + if v ∈ us then 1 else 0) 0
  let stays := vs.filter fun v => j.out.any (v ∈ ·.vars)
  let p := Contract.Plan.contract
    { sizes := (vs.map (·.top + 1)).toArray, gone := mask vs ^^^ mask stays, items := j.fs.zipIdx.map fun (f, i) => ⟨i, mask f.vars, false⟩, next := j.fs.length }
  let p := (p.together p.items 2).1
  p.cost + 40 * p.steps.size + 2 * vol stays + 40 + 4 * ((j.fs.filter (·.kind matches .table ..)).map fun f => vol (f.vars.filter (· ∈ stays))).sum

def written : M ℕ := fun s => .ok s.code.size s fun _ h => h
/-- The job that joined gave has its new table first. A table that was there before is likely to serve many jobs. -/
def price (before after : ℕ) (j : Job) : ℕ := if before = after then 0 else 4 * vol (j.fs.headD default).vars

/-! ## The search -/

/-- Jobs, and the price of the tables that were made for them. -/
abbrev Way := List Job × ℕ
def cheaper (a b : Way) : Way := if (b.1.map cost).sum + b.2 < (a.1.map cost).sum + a.2 then b else a
def carried (j : Job) : M Way := do
  let i := j.fs.findIdx (·.kind matches .within _)
  match j.fs[i]? with
  | some ⟨.within n, [a]⟩ =>
    let B ← found (base a) "no base"
    let js ← (Solve.Rule.digits B).use { j with fs := j.fs.eraseIdx i } n a
    (·, 0) <$> bounded 1500 js
  | _ => throw "no tie"
def better (first other : M Way) : M Way := tryCatch (do
    let way ← first
    if way.1.length ≤ 3 then pure way else tryCatch (cheaper way <$> other) fun _ => pure way)
  fun e => tryCatch other fun _ => throw e
/-- Fuses two digits, and goes on with next. -/
def step (R : Base) (next : Job → M Way) (j : Job) : M Way := do
  let (_, u, v) ← found (cheapest j) "no digits to fuse"
  let before ← written
  let j ← joined R u v j
  let after ← written
  let way ← next (← fused u v j)
  pure (way.1, way.2 + price before after j)
def steps (R : Base) (next : Job → M Way) (j : Job) : M Way := do
  let ways ← (← tables R j).mapM (step R next)
  pure (ways.flatMap (·.1), (ways.map (·.2)).sum)
def search (R : Base) : (fuel : ℕ) → (fusing : Bool) → Job → M Way
  | 0, _, j => (·, 0) <$> solve j
  | fuel + 1, fusing, j =>
    if fusing && (cheapest j).any (·.1 = 0) then step R (search R fuel true) j
    else better (better ((·, 0) <$> bounded 1500 [j]) (carried j)) (steps R (search R fuel true) j)
def searched (R : Base) : Pass := (easy 100).andThen fun j => tryCatch ((·.1) <$> search R 12 false j) fun _ => solve j
end Fuse

/-- solve, with fewer jobs if that pays. Modulo p the long variables are under eq and powers, which cost overrates, so the search comes second. -/
def solveFused (R : Base) : Pass := fun j => if R = .F then tryCatch (solve j) fun _ => Fuse.searched R j else Fuse.searched R j
end FV.Low
