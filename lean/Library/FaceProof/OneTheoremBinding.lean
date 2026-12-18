-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/OneTheoremBinding.lean: completeness and index binding of a system's argument (Face/Final/FurtherZKCPArgument.lean), from the
system's own statements. Ported from FlashProve 0.16.0's published Lean: lean/VerifiableInference/Agreement.lean (complete_iff,
indexBinding_of_sound) and lean/VerifiableInference/AgreementWith.lean, made general in the claim and the named extractor.
-/
import Face.Final.FurtherZKCPArgument
import VerifiableInference.SoundnessBindingAndZeroKnowledgeVariants

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace VerifiableInference.ArgumentSystem

/-- Helper. The bind of do-notation is `RandomizedOracleAlgorithm.bind`. -/
private theorem randomized_bind_eq {α β : Type} (first : RandomizedOracleAlgorithm α)
    (rest : α → RandomizedOracleAlgorithm β) : (first >>= rest) = first.bind rest := rfl

/-- Helper. The pure of do-notation is `RandomizedOracleAlgorithm.done`. -/
private theorem randomized_pure_eq {α : Type} (result : α) :
    (Pure.pure result : RandomizedOracleAlgorithm α) = .done result := rfl

variable (system : ArgumentSystem)

/-- Completeness error 0 at a claim on which every honest proof is accepted under every hash function and all random choices. -/
-- As the direction to the library of 0.16.0's `complete_iff` (lean/VerifiableInference/Agreement.lean), at a claim.
theorem completeness_of (claim : system.Weights → List Token → List Token → Prop)
    (complete : ∀ weights prompt output, claim weights prompt output → ∀ hash : Hash,
      ∀ randomness ∈ (system.sampleCommitmentRandomness.run hash).support,
        ∀ proof ∈ ((system.prove weights randomness prompt output).run hash).support,
          system.accepts hash ((system.commit weights randomness).evaluate hash) prompt output proof = true) :
    CommitAndProve.HasCompletenessError (system.asRelation claim) system.asArgument 0 := by
  intro weights request w hclaim
  cases w
  have hzero : ∀ H : CommitAndProve.Oracle 256,
      CommitAndProve.prob ((CommitAndProve.completenessExp system.asArgument weights request ()).run H) {b | b = false} = 0 := by
    intro H
    simp only [CommitAndProve.completenessExp, CommitAndProve.sessionExp, ArgumentSystem.asArgument,
      CommitAndProve.bind_eq, CommitAndProve.run_bind, RandomizedOracleAlgorithm.run_toCommitAndProve,
      randomized_bind_eq, randomized_pure_eq, run_bind, run_done, DeterministicOracleAlgorithm.run_asExperimentStep,
      PMF.bind_bind, PMF.pure_bind]
    unfold CommitAndProve.prob
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro b hb hfalse
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hb
    obtain ⟨randomness, hrandomness, proof, hproof, rfl⟩ := hb
    have haccepts := complete weights request.1 request.2 hclaim H randomness hrandomness proof hproof
    rw [Set.mem_setOf_eq] at hfalse
    unfold ArgumentSystem.accepts at haccepts
    rw [haccepts] at hfalse
    exact Bool.noConfusion hfalse
  unfold CommitAndProve.Pr CommitAndProve.PrCoins
  exact le_of_eq ((MeasureTheory.lintegral_congr fun H => hzero H).trans MeasureTheory.lintegral_zero)

/-- Soundness for a claim with a named extractor is index binding for the relation at that claim, with the error at tC + tP. -/
-- As 0.16.0's `indexBinding_of_sound` (lean/VerifiableInference/Agreement.lean), with the claim and the extractor named.
theorem indexBindingWith_of_soundForWith (extractor : Commitment → QueryLog → Option system.Weights)
    (claim : system.Weights → List Token → List Token → Prop) (ε : ℕ → ℝ≥0∞)
    (sound : SoundForWith system extractor claim ε) :
    CommitAndProve.HasIndexBindingWith (system.asRelation claim) system.asArgument (system.asExtractor extractor)
      (fun tC tP => ε (tC + tP)) := by
  classical
  intro tC tP St Ct Pt hC hP
  have b1 := sound tC tP St (RandomizedOracleAlgorithm.ofCommitAndProve Ct)
    ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve Ct tC).mpr hC)
    (fun state => (RandomizedOracleAlgorithm.ofCommitAndProve (Pt state)).bind fun xp => .done (xp.1.1, xp.1.2, xp.2))
    (fun state => queryBound_map _ (RandomizedOracleAlgorithm.ofCommitAndProve (Pt state)) tP
        ((RandomizedOracleAlgorithm.queryBound_ofCommitAndProve (Pt state) tP).mpr (hP state)))
  refine le_trans ?_ b1
  unfold Prob CommitAndProve.Pr CommitAndProve.PrCoins
  refine MeasureTheory.lintegral_mono fun H => ?_
  simp only [CommitAndProve.bindingExp, ArgumentSystem.asArgument, asExtractor,
      CommitAndProve.bind_eq, CommitAndProve.pure_eq, CommitAndProve.run_bind, RandomizedOracleAlgorithm.run_toCommitAndProve,
      randomized_bind_eq, randomized_pure_eq, run_bind, run_done, DeterministicOracleAlgorithm.run_asExperimentStep,
      PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog,
      CommitAndProve.OracleAlgorithm.run, eventProbability_eq]
  rw [CommitAndProve.prob_bind, CommitAndProve.prob_bind]
  refine CommitAndProve.expect_mono _ fun c => ?_
  have hlog := run_withQueryLog_bind_fst H (RandomizedOracleAlgorithm.ofCommitAndProve (Pt c.1.2))
    (fun xp => PMF.pure (⟨DeterministicOracleAlgorithm.evaluate H (system.verify c.1.1 xp.1.1 xp.1.2 xp.2),
      extractor c.1.1 c.2, xp.1, ()⟩ : CommitAndProve.BindingOutcome system.Weights (List Token × List Token) Unit))
  rw [RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog] at hlog
  rw [hlog, CommitAndProve.prob_bind, CommitAndProve.prob_bind]
  refine CommitAndProve.expect_mono _ fun p => ?_
  rw [CommitAndProve.prob_pure, CommitAndProve.prob_pure]
  refine ind_le ?_
  rintro ⟨hAccepted, hBad⟩
  refine ⟨hAccepted, ?_⟩
  rintro ⟨weights, hWeights, hClaim⟩
  change p.1 ∉ (system.asRelation claim).L (extractor c.1.1 c.2) ∨
      ¬ (system.asRelation claim).rel' (extractor c.1.1 c.2) p.1 () at hBad
  change extractor c.1.1 c.2 = some weights at hWeights
  change claim weights p.1.1 p.1.2 at hClaim
  rw [hWeights] at hBad
  rcases hBad with hb | hb
  · exact hb ⟨(), hClaim⟩
  · exact hb hClaim

end VerifiableInference.ArgumentSystem
