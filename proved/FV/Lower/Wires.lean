-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The wires of a net: a one-hot of a long list of places. The factors on its value are laid as a table, which is then read at the places. -/
import FV.Lower.Bits
namespace FV.Low
open KL (Var)
namespace Wires
open Bits (divide meets varsOf)

/-- The job's factors are the one-hot, on and off. -/
def one (R : Base) (j : Job) (places size : ℕ) (row value : Lin) (gone : List Var) (on off : List Fac) : M Job := do
  need ((R = .F ∨ R = .G) ∧ 0 < size ∧ 0 ≤ value.lo ∧ 0 ≤ row.lo ∧ ∀ v ∈ row.vars, v ∉ gone) s!"wires: {j}"
  let table ← scattered R on gone [] value size
  let r ← emit .far (if R = .F then 40 else 41) [table, places] [(row.hi - row.lo).toNat + 1, row.lo.toNat, size]
  j.summed gone [.table r (row.add ⟨row.lo, []⟩ (-1))] off

def all (R : Base) : (fuel : ℕ) → Pass
  | 0, j => throw s!"wires: too many in {j}"
  | fuel + 1, j => match divide (j.fs.map (·.kind matches .wire ..)) j.fs with
    | ([⟨.wire places size, [row, value]⟩], rest) =>
      let parts := divide (rest.map (meets value.vars)) rest
      let gone := (value.vars ++ varsOf parts.1).eraseDups
      match gone.filter (· ∈ j.out.flatMap Lin.vars ++ row.vars ++ varsOf parts.2) with
      | [] => ([·]) <$> one R j places size row value gone parts.1 parts.2
      | v :: vs =>
        let inner := ⟨.wire places size, [row, value]⟩ :: parts.1
        let (kept, own) := (varsOf inner).partition (· ∈ j.out.flatMap Lin.vars ++ varsOf parts.2)
        let kept := kept.mergeSort fun a b => row.weight a ≥ row.weight b
        let u := kept.headD v
        -- The layers are added up before they are multiplied, some rows at a time.
        if v ∈ own ∧ !parts.2.isEmpty then if 2 ^ 16 < vol kept ∧ u.top < 1024 then (cutAt u (List.range' 16 (u.top / 16) 16)).andThen (all R fuel) j else do
          let r ← Contract.tableJob inner own kept ⟨0, []⟩ 1 >>= fun k => (all R fuel).all [k] >>= layPlain R (vol kept)
          ([·]) <$> j.summed own [.table r (.radix kept)] parts.2
        else if vol (v :: vs) ≤ 256 then (cutAt v (List.range' 1 v.top)).andThen (all R fuel) j else throw s!"wires: too many tables for {j}"
    | _ => pure [j]
end Wires

/-- Leaves no factor of the kind wire, if there was one at most. -/
def wires (R : Base) : Pass := fun j => if j.fs.any (·.kind matches .wire ..) then Wires.all R 8 j else pure [j]
end FV.Low
