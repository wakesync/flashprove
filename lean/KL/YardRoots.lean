-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardRoots.lean: roots at the start, and bonds that tie first copies of the weights to them as sites join. Definitions. -/
import KL.Yard
import KL.Joint
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report Tail : Type}
/-- Roots, and bonds that each tie the first copy of the weights with a given number to a root. The list is fixed ahead, though the sites aren't. -/
structure Roots (Y : Yard V Report Tail) where
  (m k : ℕ)
  stock : Fin m → Stock
  bond : Fin k → Bond
  slot : Fin k → ℕ
  stockOf : Fin k → Fin m
  early : ∀ e, slot e < Y.firsts none
  /-- The copy stands first, and the root second. -/
  behind : ∀ e, (bond e).front = false
namespace Roots
variable {Y : Yard V Report Tail} (R : Y.Roots)
structure Secrets where
  y : ∀ j, (R.stock j).Root
  data : ∀ e, Y.model.Drawn × Salts → (R.stock (R.stockOf e)).Drawn → (R.bond e).Data
abbrev Made : Type := ∀ j, (R.stock j).Drawn × Posted × Side
/-- The roots are shown at the start, and the bonds on a copy with the first files of the site that takes it. -/
abbrev face : Interface := { Y.face with Published := Fin R.m → Posted, BatchFile := Y.face.BatchFile × (Fin R.k → Option (List Bytes)) }
variable {R} (s : R.Secrets)
def roots : RA R.Made := each fun j => (R.stock j).make (s.y j)
/-- What a bond reads of a copy of the weights. -/
def side (a : (Y.model.store false).Made) : DA Side := sideOf { a.2 with statement k := statementOf (Y.model.part false).indexLength a.2.commitment a.2.weightsFile (a.2.namesFile k) }
/-- A bond reads no string. -/
def tie (made : R.Made) (a : (Y.model.store false).Made) (e : Fin R.k) : RA (List Bytes) := let B := R.bond e; let b := made (R.stockOf e)
  B.own.bind fun o => (side a).asExperimentStep.bind fun u => (B.make (s.data e a.1 b.1) o [] (B.order b.2.2 fun _ => u)).asExperimentStep
def ties (made : R.Made) (number : ℕ) (a : (Y.model.store false).Made) : RA (Fin R.k → Option (List Bytes)) := each fun e => if R.slot e = number then (tie s made a e).bind fun f => .done (some f) else .done none
/-- The bonds of a turn: those on the copy of the site that has just joined. -/
def after {Own : Y.Site → Type} (made : R.Made) (old new : Y.Ground Own) : RA (Fin R.k → Option (List Bytes)) :=
  (new.joined[old.joined.length]?.bind fun i => (new.site i).map (·.2.1.2.1)).elim (.done fun _ => none) (ties s made old.joined.length)
variable [Fintype Tail] [Nonempty Tail]
/-- **The service.** -/
def service (x : Y.Secrets) : Service R.face where
  State := (Y.service x).State × R.Made
  start := (Y.service x).start.bind fun a => (roots s).bind fun made => .done (a.1, fun j => (made j).2.1, a.2.2, made)
  batch σ move requests := ((Y.service x).batch σ.1 move requests).bind fun z => (after s σ.2 σ.1 z.2.2).bind fun f => .done ((z.1, f), z.2.1, z.2.2, σ.2)
  part σ t a := ((Y.service x).part σ.1 t a).bind fun z => .done (z.1, z.2, σ.2)
/-- **The simulator's program** does the same at its own secrets. -/
def program (z : Y.Secrets) : Program R.face (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := (Y.program z).State × R.Made
  laid σ := (Y.program z).laid σ.1
  start := (Y.program z).start.bind fun a => (roots s).bind fun made => .done (a.1, fun j => (made j).2.1, a.2.2, made)
  batch σ move requests told := ((Y.program z).batch σ.1 move requests told).bind fun u => (after s σ.2 σ.1.1 u.2.2.1).bind fun f => .done ((u.1, f), u.2.1, u.2.2, σ.2)
  part σ t a told := ((Y.program z).part σ.1 t a told).bind fun u => .done (u.1, u.2, σ.2)
end Roots
end FlashProve.Compiler.Yard
