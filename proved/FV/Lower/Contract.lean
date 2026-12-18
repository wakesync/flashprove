-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Jobs of tables and gathers, multiplied out two factors at a time. ContractPlan.lean chooses the order. -/
import FV.Lower.Sum
import FV.Lower.Solve
import FV.Lower.ContractPlan
namespace FV.Low
open KL (Var)

namespace Contract
/-- The job of the table [others, x < n], whose entry is the product of fs, summed over the values of gone at which place is x. -/
def tableJob (fs : List Fac) (gone others : List Var) (place : Lin) (n : ℕ) : M Job := do
  let j : Job := ⟨1, others ++ gone, [place.add (.radix others) n], fs⟩
  need (j.vars.Nodup ∧ (∀ v ∈ place.vars ++ fs.flatMap Fac.vars, v ∈ j.vars) ∧ 0 ≤ place.lo ∧ place.hi < n)
    s!"a table's variables are repeated or missing, or its place isn't under {n}: {j}"
  pure j

/-- The product of one or two factors, summed over gone, as a new table. -/
def temp (R : Base) (fs : List Fac) (gone : List Var) : M Fac := do
  let fs := fs.mergeSort larger
  let kept := ((variablesOf fs).filter (· ∉ gone)).mergeSort (slower fs)
  let j ← tableJob fs (gone.mergeSort (slower fs)) kept ⟨0, []⟩ 1
  let r ← nests R (vol kept) [j]
  pure (.table r (.radix kept))

def occurs (fs : List Fac) (v : Var) : Bool := fs.any fun f => f.args.any fun a => a.ms.any (·.2 = v)

/-- Follows a plan on numbered factors. It gives the factors that are left, and the variables that are still to be summed. -/
def follow (R : Base) : List (List ℕ) → ℕ → List (Fac × ℕ) → List Var → M (List Fac × List Var)
  | [], _, fs, gone => pure (fs.map (·.1), gone)
  | picked :: steps, next, fs, gone => do
    let off := fs.filter (!picked.contains ·.2)
    let f ← temp R ((fs.filter (picked.contains ·.2)).map (·.1)) (gone.filter (!occurs (off.map (·.1)) ·))
    follow R steps (next + 1) ((f, next) :: off) (gone.filter (occurs (off.map (·.1))))
def reduce (R : Base) (fs : List Fac) (gone : List Var) (n : ℕ) : M (List Fac × List Var) := follow R (plan (R = .E) fs gone n) fs.length fs.zipIdx gone

/-- The word of an integer. Modulo a late prime, only those of 0 and 1 are known. -/
def word : Base → ℤ → ℕ
  | .F, c => (c % 340282366920938463463374607393113505793).toNat | .E, c | .G, c => (c % 2).toNat
  | .late _, c => if 0 ≤ c then c.toNat else 2
  | .L, c => (c % 170141183460469231731687303715884105727).toNat
/-- A table whose first entry is c. -/
def constant (c : ℤ) : Base → M Reg
  | .late q => do
    let words := (Nat.digits (2 ^ 64) c.natAbs).map fun n : ℕ => word .F (c.sign * n)
    need (∑ j ∈ Finset.range words.length, (words.getD j 0 : Z).valMinAbs * 2 ^ (64 * j) = c) "a constant's limbs"
    limbs q (← const .F words) 1 0 words.length
  | R => const R [word R c]
/-- At least one factor, with c times the product of fs. -/
def scaled (R : Base) (c : ℤ) (fs : List Fac) : M (List Fac) :=
  if word R c = 1 ∧ !fs.isEmpty then pure fs else (fun r => .table r ⟨0, []⟩ :: fs) <$> constant c R

/-- Makes a job ready to be a nest, or drops it if its coefficient is 0. -/
def ready (R : Base) : Pass := fun j =>
  let stays v := j.out.any (v ∈ ·.vars)
  let gone := j.vars.filter (!stays ·)
  let c := j.coef * vol (gone.filter (!occurs j.fs ·))
  if word R c = 0 then pure [] else do
    let fs ← scaled R c j.fs
    -- A nest would repeat its sum for each value of an output's variable that no factor has.
    let q ← reduce R fs (gone.filter (occurs j.fs)) (if gone.any (occurs j.fs) && j.vars.any fun v => stays v && !occurs j.fs v then 1 else 2)
    need (∀ v ∈ q.2, v ∈ gone) "a new variable"
    pure [⟨1, j.vars.filter stays ++ q.2, j.out, q.1⟩]

/-- Does a job's sums ahead, so that the single entries which they give can be gathered. -/
def sumsFirst (R : Base) : Pass := fun j => do
  let stays v := j.out.any (v ∈ ·.vars) || !occurs j.fs v
  if j.vars.all stays then pure [j] else
    let q ← reduce R j.fs (j.vars.filter (!stays ·)) 0
    pure (if q.2 = [] then [⟨j.coef, j.vars.filter stays, j.out, q.1⟩] else [j])

/-- The register of which these jobs only make a copy. -/
def copied (size : ℕ) : List Job → Option Reg
  | [⟨1, [], [⟨0, []⟩], [⟨.table r _, [⟨0, []⟩]⟩]⟩] => if size ≤ 1 then r else none
  | [⟨1, [v], [out], [⟨.table r _, [x]⟩]⟩] => if out = ⟨0, [(1, v)]⟩ ∧ x = out ∧ size ≤ v.top + 1 then r else none
  | _ => none
end Contract

/-- Any coefficients, and any number of tables and gathers. The register may be longer than size. -/
def layPlain (R : Base) (size : ℕ) (js : List Job) : M Reg := do
  let js ← (Contract.ready R).all js
  match Contract.copied size js with | some r => pure r | none => nests R size js
/-- One table for a product of tables. -/
def merged (R : Base) (fs : List Fac) : M Fac := do
  let fs ← Contract.scaled R 1 fs
  match ← Contract.reduce R fs [] 1 with
  | ([f], []) => pure f
  | _ => throw s!"merged: {fs}"
/-- The table [others, x < n] of the product of fs, summed over the values of gone at which place is x. -/
def scattered (R : Base) (fs : List Fac) (gone others : List Var) (place : Lin) (n : ℕ) : M Reg := do
  let j ← Contract.tableJob fs gone others place n
  layPlain R (n * vol others) [j]
/-- The table [kept] of the product of fs, summed over gone. -/
def tabled (R : Base) (fs : List Fac) (gone kept : List Var) : M Reg := scattered R fs gone kept ⟨0, []⟩ 1

namespace Contract
/-- The job's factors are m [x, y], on and off. The first two, summed over gone, become the product of m and a vector. -/
def timesVector (j : Job) (m : Implicit) (x y : Lin) (on off : List Fac) (gone : List Var) : M Job := do
  need (x.hi.toNat < m.rows ∧ 0 ≤ y.lo ∧ y.hi < m.columns ∧ ∀ v ∈ x.vars, v ∉ gone) s!"a matrix is read outside its shape: {j}"
  let w ← scattered .F on gone [] y m.columns
  let r ← m.times x.lo.toNat x.hi.toNat w
  j.summed gone [.table r x] off

def isMatrix (f : Fac) : Bool := f.kind matches .matrix _
def unmatrix : ℕ → Pass
  | 0, j => throw s!"too many matrices: {j}"
  | fuel + 1, j => match j.fs.filter isMatrix with
    | ⟨.matrix m, [x, y]⟩ :: more =>
      let rest := more ++ j.fs.filter (!isMatrix ·)
      let barred := x.vars ++ j.out.flatMap Lin.vars ++ variablesOf more
      let test := inVector m rest barred y.vars
      let on := rest.filter test; let off := rest.filter (!test ·)
      let gone := (y.vars ++ variablesOf on).eraseDups
      -- The vector may depend on a few further variables, and then there is a product for each of their values.
      match gone.filter fun v => v ∈ barred || occurs off v with
      | [] => timesVector j m x y on off gone >>= unmatrix fuel
      | v :: vs => if vol (v :: vs) ≤ 16 then (cutAt v (List.range' 1 v.top)).andThen (unmatrix fuel) j else throw s!"a matrix times too many vectors: {j}"
    | _ => pure [j]
end Contract

/-- Leaves no factor of the kind matrix. -/
def matrices : Base → Pass | .F => Contract.unmatrix 16 | _ => fun j => pure [j]
end FV.Low
