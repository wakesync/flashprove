-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ProofServiceArgument.lean: the proofs of Face/ProofServiceArgument.lean.
-/
import FaceProof.ProofServiceSteps
import FaceProof.OneTheoremBinding
import FaceProof.RepeatingSimulator

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.ArgumentSystem
open AtEveryRequest
variable (system : ArgumentSystem)

/-- As strongIndexPrivacyWith_of_zeroKnowledgeWhereBy (FaceProof/OneTheoremPrivacy), for zero knowledge that is given only for
choosers that pick requests in the claim at the weights at hand. -/
theorem strongIndexPrivacyWith_of_inClaim {Told : Type} (claim : system.Weights → List Token → List Token → Prop)
    (simulator : SimulatorWithLeakage system.PublicParameters Told system.Proof) (told : system.Weights → Request → Told) (same : Told)
    (toldSame : ∀ weights prompt output, claim weights prompt output → told weights (prompt, output) = same)
    (error : ℕ → ℕ → ℝ≥0∞)
    (zeroKnowledge : ∀ (weights : system.Weights) (chooser : View system.Proof → Option Request),
      (∀ view request, chooser view = some request → claim weights request.1 request.2) →
      ∀ (queries : ℕ) (verifier : Commitment → MaliciousVerifier system.Proof) (proofCount : ℕ),
        (∀ commitment, (verifier commitment).QueryBound queries) →
        let simulated := eventProbability (AtEveryRequest.simulatedExperiment system simulator told verifier chooser weights proofCount)
        statisticalDistance (Prob (realExperiment system verifier chooser weights proofCount)) simulated ≤ error queries proofCount ∧
          simulated {view | ¬ view.queryLog.Consistent} = 0) :
    CommitAndProve.HasStrongIndexPrivacyWith (system.asRelation claim) system.asArgument
      (system.uploadSimulator simulator same) error := by
  intro weights Z valid queries verifier proofCount bounded
  have picks : ∀ view request, chooserOfCommitAndProve Z view = some request →
      claim weights request.1 request.2 := by
    intro view request chosen
    have chosen' : (Z view.toCommitAndProve).map Prod.fst = some request := chosen
    cases value : Z view.toCommitAndProve with
    | none => rw [value] at chosen'; cases chosen'
    | some xw =>
        rw [value] at chosen'
        have first : xw.1 = request := Option.some.inj chosen'
        have inRelation := valid view.toCommitAndProve xw.1 xw.2 value
        rw [first] at inRelation
        exact inRelation
  have toldIsSame : ∀ view request, chooserOfCommitAndProve Z view = some request →
      told weights request = same :=
    fun view request chosen => toldSame weights request.1 request.2 (picks view request chosen)
  obtain ⟨distance, consistent⟩ := zeroKnowledge weights (chooserOfCommitAndProve Z) picks
    queries (fun commitment => MaliciousVerifier.ofCommitAndProve (verifier commitment)) proofCount
    (fun commitment => (MaliciousVerifier.queryBound_toCommitAndProve _ queries).mp
      (by rw [MaliciousVerifier.toCommitAndProve_ofCommitAndProve]; exact bounded commitment))
  have real : Prob (realExperiment system (fun commitment => MaliciousVerifier.ofCommitAndProve (verifier commitment))
        (chooserOfCommitAndProve Z) weights proofCount)
      = fun event => CommitAndProve.Pr (CommitAndProve.realExp system.asArgument verifier Z weights
          proofCount) (fun _ => View.ofCommitAndProve ⁻¹' event) := by
    funext event
    rw [Prob_realExperiment]
    simp only [MaliciousVerifier.toCommitAndProve_ofCommitAndProve, chooserToCommitAndProve_ofCommitAndProve]
  have simulated : eventProbability (AtEveryRequest.simulatedExperiment system simulator told
        (fun commitment => MaliciousVerifier.ofCommitAndProve (verifier commitment))
        (chooserOfCommitAndProve Z) weights proofCount)
      = fun event => CommitAndProve.prob (CommitAndProve.idealExp (system.asRelation claim)
          (system.uploadSimulator simulator same) verifier Z weights proofCount)
          (View.ofCommitAndProve ⁻¹' event) := by
    funext event
    rw [simulatedExperiment_uploadSimulator system claim simulator told same _ _ weights proofCount toldIsSame,
      eventProbability_eq, prob_bind_pure_map']
    simp only [MaliciousVerifier.toCommitAndProve_ofCommitAndProve, chooserToCommitAndProve_ofCommitAndProve]
  refine ⟨?_, ?_⟩
  · rw [real, simulated] at distance
    rw [← statisticalDistance_views
      (fun event => CommitAndProve.Pr (CommitAndProve.realExp system.asArgument verifier Z weights
        proofCount) (fun _ => event))
      (fun event => CommitAndProve.prob (CommitAndProve.idealExp (system.asRelation claim)
        (system.uploadSimulator simulator same) verifier Z weights proofCount) event)]
    exact distance
  · rw [simulated] at consistent
    exact consistent

end VerifiableInference.ArgumentSystem

namespace VerifiableInference.ProofService
open AtEveryRequest
variable {S : ProofService} {provider : S.Provider} {mode : S.Mode}
  {key : (weights : S.Weights) → (S.service provider weights).State → S.Randomness} {leaked : List Token × List Token → S.ClientLeak}

theorem statisticalDistance_le_one {α : Type} (experiment : RandomizedOracleAlgorithm α) (distribution : PMF α) :
    statisticalDistance (Prob experiment) (eventProbability distribution) ≤ 1 := by
  rw [statisticalDistance_eq]
  refine iSup_le fun event => max_le (tsub_le_self.trans ?_) (tsub_le_self.trans ?_)
  · rw [Prob_eq_Pr]; exact CommitAndProve.Pr_le_one _ _
  · rw [eventProbability_eq]; exact CommitAndProve.prob_le_one _ _
end VerifiableInference.ProofService
