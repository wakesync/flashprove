-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardEarly.lean: a deck with all copies of the weights made at the start, and more files made from them. Definitions. -/
import KL.YardAhead
import KL.Joint
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard.Deck
open VerifiableInference Ride Counted Star Kits Keys
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} (D : Deck Y) (x : ∀ g, (Y.guard g).Root) (any : Y.Print)
def table (X : Type) : Star.Layer (Y.face.also X) := ⟨D.S × (Fin Y.size → Y.Print), fun s => D.laid s.1, fun s b => ((D.eager x (wide any s.2)).batch s.1 b).bind fun y => .done (y.1, y.2, s.2), fun s t a => (D.part s.1 t a).bind fun y => .done (y.1, y.2, s.2)⟩
def opening (z : Y.model.Root) (more : (Fin Y.size → Y.Print) → RA X) : RA (Commitment × (Y.face.also X).Published × (D.table x any X).State) :=
  (master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => (each (gen z μ)).bind fun U => (more U).bind fun f => .done (default, ((), f), D.begin μ, U)
abbrev early (z : Y.model.Root) (more : (Fin Y.size → Y.Print) → RA X) : World RA (Y.face.also X) := (D.table x any X).world (D.opening x any z more)
end FlashProve.Compiler.Yard.Deck
