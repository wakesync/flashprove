-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover of vacancies. -/
import Prover.CommitProof
import Protocol.Mixed.Format
noncomputable section
namespace Readable.Direct
open Finset
variable [Setting]
abbrev Fold := ArrV × ArrV × ArrV
/-- Entries on (card, row, column), by their numbers, under the weights of a fold. -/
def Fold.of (y : Fold) (x : ℕ → F) : F := let rows := Arr.size.V y.2.1; let columns := Arr.size.V y.2.2
  ∑ card ∈ range cardCount, ∑ i ∈ range rows, ∑ j ∈ range columns, y.1 [card] * y.2.1 [i] * y.2.2 [j] * x (columns * (rows * card + i) + j)
def limbsUnder (onLimb : ArrV) (x : ℕ → F) : F := ∑ l ∈ range 4, onLimb [l] * x l
/-- 1 if the kind isn't there. -/
def vacantAt (bits : Atom.V) (θ : Tabs F) (bit side : ℕ) : F := let b := inUnitsOf 0 (bits.limb θ bit); if side = 0 then 1 - b else b
abbrev Vacancy := Atom.V × ℕ × ℕ
/-- The folded tensors, and whether their kinds are there. -/
def vacancyOperands (own : List Vacancy) (bits : Atom.V) (onLimb : ArrV) (folds : List Fold) : Operands := fun i θ l => let q := own[l[0]!]!
  if i = 0 then folds[l[0]!]!.of fun n => limbsUnder onLimb (q.1.limb θ n) else vacantAt bits θ q.2.1 q.2.2
@[den] theorem den_vacancies {ω} {a : List (Atom × ℕ × ℕ) × Atom × Arr × List (Arr × Arr × Arr)} {b} : den ω a b →
    den ω (hint "vacancies" a) (V.operands fun _ => vacancyOperands b.1 b.2.1 b.2.2.1 b.2.2.2) := fun _ => den_hint
twin Format.vacancies Format.drawFolds Format.joinVacancies
end Readable.Direct
