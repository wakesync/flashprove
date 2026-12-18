-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FurtherScored.lean: soundness moves to a check that accepts only where the system accepts at another prompt.
-/
import Face.Seed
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

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace FlashProve.Final

/-! ## A check that reads another prompt -/

section Relabel
open ManyProofsKit

/-- **Soundness moves to a check that accepts only where the system accepts at another prompt.** If the new check accepts a
file at prompt p only when the system's check accepts the same file at relabel p, soundness for a claim at relabel p holds for the
new check, with the same extractor and error: the prover for the system relabels its prompt, which asks nothing of the hash. -/
theorem soundForWith_relabel {system : ArgumentSystem}
    {verify : Commitment → List Token → List Token → system.Proof → DeterministicOracleAlgorithm Bool}
    (relabel : List Token → List Token)
    (imp : ∀ h c p o π, (verify c p o π).evaluate h = true → (system.verify c (relabel p) o π).evaluate h = true)
    {extractor : Commitment → QueryLog → Option system.Weights} {claim : system.Weights → List Token → List Token → Prop}
    {ε : ℕ → ℝ≥0∞} (sound : SoundForWith system extractor claim ε) :
    SoundForWith (system.withVerifier verify) extractor (fun w p o => claim w (relabel p) o) ε := by
  intro cq pq State committer hc prover hp
  have hp' : ∀ s, ((prover s).bind fun y => RandomizedOracleAlgorithm.done (relabel y.1, y.2.1, y.2.2)).QueryBound pq :=
    fun s => by
      have key := qb_bind (f := fun y : List Token × List Token × system.Proof =>
        RandomizedOracleAlgorithm.done (relabel y.1, y.2.1, y.2.2)) (n := 0) (hp s) (fun _ => trivial)
      simpa using key
  have h2 := sound cq pq State committer hc _ hp'
  have step2 : Prob (committer.withQueryLog.bind fun x => (prover x.1.2).bind fun y =>
        (system.verify x.1.1 (relabel y.1) y.2.1 y.2.2).asExperimentStep.bind fun a =>
          RandomizedOracleAlgorithm.done (extractor x.1.1 x.2, relabel y.1, y.2.1, a))
        {r | r.2.2.2 = true ∧ ¬ ∃ w, r.1 = some w ∧ claim w r.2.1 r.2.2.1} =
      Prob (committer.withQueryLog.bind fun x => ((prover x.1.2).bind fun y =>
          RandomizedOracleAlgorithm.done (relabel y.1, y.2.1, y.2.2)).bind fun y =>
        (system.verify x.1.1 y.1 y.2.1 y.2.2).asExperimentStep.bind fun a =>
          RandomizedOracleAlgorithm.done (extractor x.1.1 x.2, y.1, y.2.1, a))
        {r | r.2.2.2 = true ∧ ¬ ∃ w, r.1 = some w ∧ claim w r.2.1 r.2.2.1} :=
    congrArg (fun e => Prob e _) (congrArg committer.withQueryLog.bind (funext fun x => by rw [ManyProofsKit.bind_assoc]; rfl))
  refine le_trans ?_ (le_trans (le_of_eq step2) h2)
  exact prob_mono_two committer.withQueryLog (fun x => prover x.1.2)
    (fun x y => (system.verify x.1.1 (relabel y.1) y.2.1 y.2.2).asExperimentStep.bind fun a =>
      .done (extractor x.1.1 x.2, relabel y.1, y.2.1, a))
    (fun x y => (verify x.1.1 y.1 y.2.1 y.2.2).asExperimentStep.bind fun a => .done (extractor x.1.1 x.2, y.1, y.2.1, a))
    (fun h x y => (extractor x.1.1 x.2, relabel y.1, y.2.1, (system.verify x.1.1 (relabel y.1) y.2.1 y.2.2).evaluate h))
    (fun h x y => (extractor x.1.1 x.2, y.1, y.2.1, (verify x.1.1 y.1 y.2.1 y.2.2).evaluate h))
    (fun h x y => by rw [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done])
    (fun h x y => by rw [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]) _ _
    fun h x y e => ⟨imp _ _ _ _ _ e.1, e.2⟩

end Relabel

end FlashProve.Final
