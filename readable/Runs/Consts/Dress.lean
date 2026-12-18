-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.TenBare
/- The widths of tables, which the function doesn't read, as lists of numbers. -/
open KL.Ten
namespace Consts
def Norm.widths (N : Norm) : List ℤ := [N.root, N.m, N.spill]
def widths (L : Block) : List ℤ := let A := L.soft
  [A.bound, A.ceiling, A.top, A.far, A.mask, A.m, A.rest, (A.cells.any (·.direct)).toNat, L.plain.left] ++ Norm.widths L.inner ++ Norm.widths L.outer ++ L.router.elim [] fun R => [(R.half.left : ℤ), R.far, R.under, R.gap]
def dressNorm (N : Norm) (w : List ℤ) : Norm := { N with root := (w.getD 0 0).toNat, m := (w.getD 1 0).toNat, spill := (w.getD 2 0).toNat }
def dressBlock (L : Block) (w : List ℤ) : Block := let n i := (w.getD i 0).toNat
  { L with soft := { L.soft with bound := w.getD 0 0, ceiling := w.getD 1 0, top := n 2, far := n 3, mask := n 4, m := n 5, rest := n 6, cells := L.soft.cells.map ({ · with direct := n 7 = 1 }) }
           plain.left := n 8, inner := dressNorm L.inner (w.drop 9), outer := dressNorm L.outer (w.drop 12)
           router := L.router.map ({ · with half.left := n 15, far := n 16, under := n 17, gap := n 18 }) }
/-- The first line is the first norm's. -/
@[reducible] def dress (S : Settings) (w : List (List ℤ)) : Settings := { S with start := dressNorm S.start (w.headD []), layers := ⟨S.layers.toList.zipWith dressBlock w.tail⟩ }
end Consts
