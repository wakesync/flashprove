-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FilesOnce.lean: a bound on the number of unlike files that a prover hands over. Definitions only.
-/
import FaceProof.RoundSplice
import FaceProof.RoundFinal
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
import FaceProof.NamedLast
import Face.ServiceBudget
import FaceProof.SchedulerCoins
import FaceProof.AdaptiveEachMove

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference

/-- On every path the files that the prover hands over, with those in `handed`, are at most `most` unlike ones. `file` reads the prompt as sent and the proof, and names one file or none. A file counts whatever the answer to the proof. -/
def AdaptiveProverEach.HandsAtMost {Proof File : Type} [DecidableEq File] (file : List Token → Proof → Option File) (most : ℕ) : AdaptiveProverEach Proof → (handed : Finset File) → Prop
  | .stop, _ => True
  | .query _ next, handed => ∀ answer, (next answer).HandsAtMost file most handed
  | .sample _ next, handed => ∀ draw, (next draw).HandsAtMost file most handed
  | .send prompt _ proof next, handed => (handed ∪ (file prompt proof).toFinset).card ≤ most ∧
      ∀ decisions, (next decisions).HandsAtMost file most (handed ∪ (file prompt proof).toFinset)

end VerifiableInference
