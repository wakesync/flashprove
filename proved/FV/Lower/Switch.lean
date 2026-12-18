-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The switch from G to E. A sum in E reads the bits of a product of tables in G, which has billions of entries.

   Summing over the bits gives an additive map of the product. Summing over the index of one table gives another map, of the product of the
   others. Only the tables whose indices stay are multiplied out. -/
import FV.Lower.Bits
namespace FV.Low
open KL (Var)
namespace Switch
open Bits (divide meets varsOf isTable)

/-- Tables in G, with their indices. -/
abbrev Tables := List (Reg × Lin)
def facs (ts : Tables) : List Fac := ts.map fun t => .table t.1 t.2
def imageOf (map : Reg) (ts : Tables) : Fac := ⟨.image map (ts.map (·.1)), ts.map (·.2)⟩

def tableOf : Fac → M (Reg × Lin)
  | ⟨.table r _, [a]⟩ => pure (r, a)
  | f => throw s!"switch: the factor {f} isn't a table"

/-- The bits of a job in G, as a job in E whose index is as in Ghost.bits. -/
def bitsJob (j : Job) : M Job := do
  let ts ← j.fs.mapM tableOf
  let b : Var := ⟨63, j.fresh⟩; let w : Var := ⟨1, j.fresh + 1⟩
  need (j.coef % 2 = 1 ∧ ∀ a ∈ j.out ++ ts.map (·.2), b ∉ a.vars ∧ w ∉ a.vars) s!"switch: {j}"
  pure ⟨1, j.vars ++ [b, w], .var b :: (j.out ++ [.var w]), [⟨.productBit (ts.map (·.1)), (Lin.var b).add (.var w) 64 :: ts.map (·.2)⟩]⟩

/-! ## The rules. In each, the job's factors are the one in question, then on and off. -/

def overBits (j : Job) (bit : Lin) (ts : Tables) (gone : List Var) (on off : List Fac) : M Job := do
  need (0 ≤ bit.lo ∧ bit.hi < 128 ∧ ∀ t ∈ ts, ∀ v ∈ t.2.vars, v ∉ gone) s!"switch: the bits aren't summed by themselves in {j}"
  let map ← scattered .E on gone [] bit 128
  j.summed gone [imageOf map ts] off

def overTable (j : Job) (map r : Reg) (a : Lin) (ts : Tables) (gone : List Var) (on off : List Fac) : M Job := do
  need (0 ≤ a.lo ∧ ∀ t ∈ ts, ∀ v ∈ t.2.vars, v ∉ gone) s!"switch: {j}"
  let weights ← scattered .E on gone [] a (a.hi.toNat + 1)
  let next ← emit .far 44 [map, r, weights] [a.hi.toNat + 1]
  j.summed gone [imageOf next ts] off

def laid (j : Job) (map : Reg) (ts : Tables) (kept : List Var) (off : List Fac) : M Job := do
  need (vol kept ≤ 2 ^ 26) s!"switch: too many products in {j}"
  let products ← tabled .G (facs ts) [] kept
  let r ← emit .far 43 [map, products] [vol kept]
  j.summed [] [.table r (.radix kept)] off

/-! ## The pass -/

/-- The variables that the factors join to these. -/
def joined (fs : List Fac) (vs : List Var) : List Var := fs.foldl (fun vs _ => (vs ++ varsOf (fs.filter (meets vs))).eraseDups) vs.eraseDups
/-- A choice: the shortest table whose index is summed by itself. -/
def summable (j : Job) (ts : Tables) (rest : List Fac) : List Bool :=
  let alone (q : (Reg × Lin) × ℕ) := !q.1.2.vars.isEmpty && q.1.2.hi < 4096 && (q.1.2.hi < 128 || 128 < vol (varsOf (facs (ts.eraseIdx q.2)))) &&
    (joined rest q.1.2.vars).all (· ∉ (j.out ++ (ts.eraseIdx q.2).map (·.2)).flatMap Lin.vars)
  (Solve.best (·.1.2.hi < ·.1.2.hi) (ts.zipIdx.filter alone)).elim [] fun q => List.replicate q.2 false ++ [true]
def isOurs (f : Fac) : Bool := f.kind matches .productBit _ | .image ..

def all : (fuel : ℕ) → Job → M Job
  | 0, j => pure j
  | fuel + 1, j => match divide (j.fs.map isOurs) j.fs with
    | ([⟨.productBit rs, bit :: args⟩], rest) => let gone := joined rest bit.vars; let parts := divide (rest.map (meets gone)) rest
      overBits j bit (rs.zip args) gone parts.1 parts.2 >>= all fuel
    | ([⟨.image map rs, args⟩], rest) => match divide (summable j (rs.zip args) rest) (rs.zip args) with
      | ([t], others) => let gone := joined rest t.2.vars; let parts := divide (rest.map (meets gone)) rest
        overTable j map t.1 t.2 others gone parts.1 parts.2 >>= all fuel
      | _ => let place := j.out.headD default
        laid j map (rs.zip args) ((args.flatMap Lin.vars).eraseDups.mergeSort fun u v => place.weight u ≥ place.weight v) rest
    | _ => pure j
end Switch

/-- Leaves no factor of the kind productBit, if there was one at most. -/
def switched (R : Base) : Pass := fun j => if R = .E ∧ j.fs.any Switch.isOurs then ([·]) <$> Switch.all 16 j else pure [j]
end FV.Low
