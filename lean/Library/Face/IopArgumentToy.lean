-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopArgumentToy.lean: auxiliary definitions for the small protocol of Face/CodeToy as a family of interactive oracle proofs.
-/
import Face.IopStrip
import FaceProof.CodeToyQueries
import Face.Final.FurtherRounds
import FaceProof.RoundSplice
import FaceProof.SimulatorComposed
import Face.Numbering
import FaceProof.ProverBitCheckFits
import FaceProof.LookAlike
import Quick.RunNoise8
import FaceProof.ScoredVerdicts
import Face.NamedSimulator
import FaceProof.GradingLift
import FaceProof.ScoreSoundKit
import HashCoreProof.Sh.PrintedSound
import Face.IopCompileHides
import Face.CompileOneRequest

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace FlashProve.Compiler.CodeToy.Argument
open VerifiableInference FlashProve.Iop

attribute [local irreducible] withSalts

/-- The table itself if its salts have their lengths, as every drawn table does. -/
def fill (first : ℕ) (table : Salts) : FullSalts first := if full : table.Full first then ⟨table, full⟩ else ⟨zeroSalts first, fun _ => rfl⟩

theorem asksNothing {α : Type} {allowed} : ∀ {x : RandomizedOracleAlgorithm α}, x.QueryBound 0 → x.AsksOnly allowed
  | .done _, _ => trivial
  | .query _ _, h => h.elim
  | .sample _ _, h => fun d => asksNothing (h d)

def noFiles : ProofFiles := ⟨[], [], [], [], fun _ => false, [], []⟩

end FlashProve.Compiler.CodeToy.Argument
