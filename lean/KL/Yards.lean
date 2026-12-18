-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Yards.lean: yards side by side, and bonds that tie first copies of their weights to common roots as sites join. Definitions. After KL/YardRoots. -/
import KL.YardSide
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yards
open VerifiableInference Ride Counted Star Kits Keys Function Yard
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {Report : Type} {n : ℕ} {V Tail : Fin n → Type} [∀ j, Fintype (Tail j)] [∀ j, Nonempty (Tail j)]
abbrev lane (Report : Type) : Interface := { Ride.Linked Unit Report with Published := Unit, BatchFile := (Ride.Linked Unit Report).BatchFile ⊕ Option (Commitment × List ProofFiles) }
/-- Roots, and bonds that each tie the first copy with a given number in one yard to a root. -/
structure Roots (Y : ∀ j, Yard (V j) Report (Tail j)) where
  (m k : ℕ)
  stock : Fin m → Stock
  bond : Fin k → Bond
  yardOf : Fin k → Fin n
  slot : Fin k → ℕ
  stockOf : Fin k → Fin m
  early : ∀ e, slot e < (Y (yardOf e)).firsts none
  behind : ∀ e, (bond e).front = false
variable {Y : ∀ j, Yard (V j) Report (Tail j)}
variable (Y) in
/-- A turn names a yard and a turn there. -/
abbrev all (I : Interface) : Interface := I.all fun j => (Y j).face.Mode
namespace Roots
variable (R : Roots Y)
structure Secrets where
  y : ∀ j, (R.stock j).Root
  data : ∀ e, (Y (R.yardOf e)).model.Drawn × Salts → (R.stock (R.stockOf e)).Drawn → (R.bond e).Data
abbrev Made : Type := ∀ j, (R.stock j).Drawn × Posted × Side
abbrev face : Interface := { all Y (lane Report) with Published := Fin R.m → Posted, BatchFile := (lane Report).BatchFile × (Fin R.k → Option (List Bytes)) }
variable {R} (s : R.Secrets)
def roots : RA R.Made := each fun j => (R.stock j).make (s.y j)
def tie (made : R.Made) (e : Fin R.k) (a : (Y (R.yardOf e)).Print) : RA (List Bytes) := let B := R.bond e; let b := made (R.stockOf e)
  B.own.bind fun o => ((Y _).model.side a).asExperimentStep.bind fun u => (B.make (s.data e a.1 b.1) o [] (B.order b.2.2 fun _ => u)).asExperimentStep
/-- The bonds of a turn: those on the copy of the site that has just joined. -/
def after {Own : ∀ j, (Y j).Site → Type} (made : R.Made) (old new : ∀ j, (Y j).Ground (Own j)) : RA (Fin R.k → Option (List Bytes)) := each fun e => let σ := new (R.yardOf e)
  (if (old (R.yardOf e)).joined.length = R.slot e then σ.joined[R.slot e]?.bind fun i => (σ.site i).map (·.2.1.2.1) else none).elim (.done none) fun a => (tie s made e a).bind fun f => .done (some f)
def tied {Own : ∀ j, (Y j).Site → Type} (c : ∀ j, Service (Y j).face) (ground : ∀ j, (c j).State → (Y j).Ground (Own j)) : Service R.face := let A := Service.all (I := lane Report) c
  { State := A.State × R.Made
    start := A.start.bind fun a => (roots s).bind fun made => .done (default, fun j => (made j).2.1, a.2.2, made)
    batch σ move requests := (A.batch σ.1 move requests).bind fun z => (after s σ.2 (fun j => ground j (σ.1.1 j)) fun j => ground j (z.2.2.1 j)).bind fun f => .done ((z.1, f), z.2.1, z.2.2, σ.2)
    part σ t a := (A.part σ.1 t a).bind fun z => .done (z.1, z.2, σ.2) }
/-- **The service.** -/
def service (x : ∀ j, (Y j).Secrets) : Service R.face := tied s (fun j => (Y j).service (x j)) fun _ => id
def due (F : Fin R.k → List Bytes) (count : Fin n → ℕ) (j : Fin n) (f : (lane Report).BatchFile) (e : Fin R.k) : Option (List Bytes) := if Yard.Roots.joins f ∧ R.yardOf e = j ∧ R.slot e = count j then some (F e) else none
/-- **The simulator's program** makes all copies of blank weights, roots and bonds at the start, and shows a bond when its copy is taken. -/
def program (any : ∀ j, (Y j).Print) : Program R.face (Option (List Bool × List ℕ)) (Option (List Report)) := let A := Program.all (I := lane Report) fun j => earlyProgram (Y j).blank (any j)
  { State := ((Fin R.k → List Bytes) × (Fin n → ℕ)) × A.State
    laid σ := A.laid σ.2
    start := A.start.bind fun a => (roots s).bind fun made => (each fun e => tie s made e (wide (any _) (a.2.2.1 _).2 (R.slot e))).bind fun F => .done (default, fun j => (made j).2.1, (F, fun _ => 0), a.2.2)
    batch σ move requests told := (A.batch σ.2 move requests told).bind fun z => .done ((z.1, due σ.1.1 σ.1.2 move.1 z.1), z.2.1, (σ.1.1, update σ.1.2 move.1 (σ.1.2 move.1 + (Yard.Roots.joins z.1).toNat)), z.2.2)
    part σ t a told := (A.part σ.2 t a told).bind fun z => .done (z.1, σ.1, z.2) }
variable (R) in
def lists (τ : Fin R.k → Tosses) (j : Fin n) (number : ℕ) : List (List ℕ) := (List.finRange R.k).flatMap fun e => if R.yardOf e = j ∧ R.slot e = number then (R.bond e).lists (τ e) false else []
variable (R) in
/-- **What hiding asks of roots and bonds**; the bonds open a copy at so many places at most. -/
structure Good (places : Fin n → ℕ) (room : Fin R.m → ℕ) (abort guess : ℝ≥0∞) (once : ProverSizes) (moves asks : ℕ) where
  stock : ∀ j, (R.stock j).Good (room j) abort once
  bond : ∀ e, (R.bond e).Good guess moves asks
  shapes : ∀ e, ((R.bond e).copy false).2 = ((Y (R.yardOf e)).model.part false).copy.2 ∧ ((R.bond e).copy true).2 = (R.stock (R.stockOf e)).part.copy.2
  few : ∀ τ : Fin R.k → Tosses, (∀ j number, (R.lists τ j number).flatten.toFinset.card ≤ places j) ∧ ∀ j, ((List.finRange R.k).flatMap fun e => if R.stockOf e = j then (R.bond e).lists (τ e) true else []).flatten.toFinset.card ≤ room j
  named : ∀ e, (R.bond e).label = "batch" ∧ ∀ j i m, KL.Unrelated (R.bond e).configuration (((Y j).desk i).Q m).configuration
  labels : ∀ j, ∀ l ∈ [(R.stock j).part.label, (R.stock j).part.sampleLabel], Ride.Fit l ∧ l ≠ "batch"
/-- At these weights the data fit copy and root, and first attempts are seldom dropped. -/
def Ready (z : ∀ j, (Y j).model.Root) (abort : ℝ≥0∞) : Prop := ∀ e h μ, let A := Y (R.yardOf e); ∀ a ∈ ((A.model.make A.trees A.leaves false (z _) μ).run h).support, ∀ b ∈ (((R.stock (R.stockOf e)).make (s.y _)).run h).support,
  let B := R.bond e; let both := B.order b.2.2 fun _ => (A.model.side a).evaluate h; let D := s.data e a.1 b.1
  (∀ τ, B.Fits τ [] both D) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts D t [] (both false).data (both true).data false).2.dropped ≤ abort
end Roots
end FlashProve.Compiler.Yards
