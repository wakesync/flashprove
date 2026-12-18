-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsListed.lean: card 17, card 2 for texts that are picked after the public string is known. -/
import KL.CardsThin
import KL.Listed
namespace KL
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference MeasureTheory
open scoped ENNReal NNRat
/-- What is known ahead: the hash values at all inputs of public strings. -/
abbrev Published := BitString → Option Digest
/-- SoundForWith, where system, extractor, claim and adversary are picked knowing these values, at no cost. The extractor reads the other queries. -/
def SoundPicked (A : Published → ArgumentSystem) (extractor : ∀ v, Commitment → QueryLog → Option (A v).Weights) (claim : ∀ v, (A v).Weights → List Token → List Token → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Published → Type) (committer : ∀ v, RandomizedOracleAlgorithm (Commitment × State v)), (∀ v, (committer v).QueryBound committerQueries) →
    ∀ prover : ∀ v, State v → RandomizedOracleAlgorithm (List Token × List Token × (A v).Proof), (∀ v state, (prover v state).QueryBound proverQueries) →
      ∫⁻ hash, (let v := shown hash; eventProbability (RandomizedOracleAlgorithm.run hash do
          let ((commitment, state), queryLog) ← (committer v).withQueryLog
          let (prompt, output, proof) ← prover v state
          let accepted ← ((A v).verify commitment prompt output proof).asExperimentStep
          pure (extractor v commitment (withoutValues v queryLog), prompt, output, accepted))
        {(extracted, prompt, output, accepted) | accepted = true ∧ ¬ ∃ weights, extracted = some weights ∧ claim v weights prompt output}) ∂uniformRandomOracle ≤ ε (committerQueries + proverQueries)
/-- VerdictsSound in the same way. -/
def VerdictsPicked {W S : Published → Type} (A : Published → BitCheck) (extractor : ∀ v, Commitment → QueryLog → Option (W v)) (extractor' : ∀ v, Commitment → QueryLog → Option (S v))
    (IsRight : ∀ v, W v → S v → List Token → List Token → (A v).Reading → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Published → Type) (committer : ∀ v, RandomizedOracleAlgorithm ((Commitment × Commitment) × State v)), (∀ v, (committer v).QueryBound committerQueries) →
    ∀ prover : ∀ v, State v → RandomizedOracleAlgorithm (List Token × List Token × (A v).ClientFiles × (A v).Evidence), (∀ v state, (prover v state).QueryBound proverQueries) →
      ∫⁻ hash, (let v := shown hash; eventProbability (RandomizedOracleAlgorithm.run hash do
          let ((commitments, state), queryLog) ← (committer v).withQueryLog
          let (prompt, output, files, evidence) ← prover v state
          let accepted ← ((A v).check commitments prompt output files).asExperimentStep
          let readings ← ((A v).read commitments ((A v).shared files) evidence).asExperimentStep
          pure (extractor v commitments.1 (withoutValues v queryLog), extractor' v commitments.2 (withoutValues v queryLog), prompt, output, accepted, readings ((A v).slot files)))
        {(extracted, extracted', prompt, output, accepted, reading) |
          accepted = true ∧ ∃ r ∈ reading, ¬ ∃ weights ∈ extracted, ∃ safeguard ∈ extracted', IsRight v weights safeguard prompt output r}) ∂uniformRandomOracle ≤ ε (committerQueries + proverQueries)
theorem averaged {G : Published → Hash → ℝ≥0∞} {ε} (one : ∀ v h, G v h ≤ 1) (good : ∀ fixed, Listed.Good fixed → ∫⁻ h, G (shown fixed) (hashWithValues (shown fixed) h) ∂uniformRandomOracle ≤ ε) :
    ∫⁻ h, G (shown h) h ∂uniformRandomOracle ≤ ε + setupError := by
  have : IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  have same (a h) : shown (hashWithValues (shown a) h) = shown a := funext fun x => by
    unfold shown; split
    exacts [congrArg some (shown_on a h ‹_›), rfl]
  let B := toMeasurable uniformRandomOracle {h | ¬ Listed.Good h}
  conv_lhs => rw [← splice]
  refine (lintegral_map_le _ _).trans ((lintegral_prod_le _).trans ((lintegral_mono (g := fun a => ε + B.indicator 1 a) fun a => ?_).trans ?_))
  · simp only [same]
    by_cases g : Listed.Good a
    · exact (good a g).trans le_self_add
    · rw [Set.indicator_of_mem (subset_toMeasurable _ _ g)]
      exact ((lintegral_mono fun h => one _ _).trans (by simp)).trans le_add_self
  · rw [lintegral_add_left measurable_const, lintegral_indicator_one (measurableSet_toMeasurable ..), measure_toMeasurable, lintegral_const, measure_univ, mul_one]
    exact add_le_add le_rfl Listed.rare
theorem chance_one {α : Type} (d : PMF α) (E) : eventProbability d E ≤ 1 := (d.toOuterMeasure.mono (Set.subset_univ _)).trans (le_of_eq (by simp [PMF.toOuterMeasure_apply]))
theorem never {α β γ : Type} (h : Hash) (x : RandomizedOracleAlgorithm α) (y : α → RandomizedOracleAlgorithm β) (k : α → β → RandomizedOracleAlgorithm γ) {E : Set γ} {f : α → β → γ}
    (e : ∀ a b, (k a b).run h = PMF.pure (f a b)) (no : ∀ a b, f a b ∉ E) : eventProbability ((x.bind fun a => (y a).bind (k a)).run h) E = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun c m => ?_)
  simp only [through_run_bind, e, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨a, -, b, -, rfl⟩ := m
  exact no a b
theorem soundPicked {ok : Published → Bool} {A : Published → ArgumentSystem} {e claim ε} (s : ∀ f, Listed.Good f → ok (shown f) → SoundForWithValues (shown f) (A (shown f)) (e _) (claim _) ε) :
    SoundPicked (fun v => gate (ok v) (A v)) e claim (ε · + setupError) := fun a b St com hc pr hp => by
  refine averaged (G := fun v h => eventProbability (RandomizedOracleAlgorithm.run h ((com v).withQueryLog.bind fun x => (pr v x.1.2).bind fun y =>
    (if ok v then (A v).verify x.1.1 y.1 y.2.1 y.2.2 else pure false).asExperimentStep.bind fun b => .done (e v x.1.1 (withoutValues v x.2), y.1, y.2.1, b))) {z | z.2.2.2 = true ∧ ¬ ∃ w, z.1 = some w ∧ claim v w z.2.1 z.2.2.1})
    (fun _ _ => chance_one ..) fun f good => ?_
  cases k : ok (shown f)
  · exact le_of_eq_of_le ((lintegral_congr fun h => never _ _ _ _ (fun _ _ => rfl) fun _ _ m => nomatch m.1).trans lintegral_zero) zero_le
  · exact s f good k a b _ _ (hc _) _ (hp _)
theorem verdictsPicked {ok : Published → Bool} {W S : Published → Type} {A : Published → BitCheck} {e : ∀ v, _ → _ → Option (W v)} {e' : ∀ v, _ → _ → Option (S v)} {right ε}
    (s : ∀ f, Listed.Good f → ok (shown f) → VerdictsSoundWithValues (shown f) (A (shown f)) (e _) (e' _) (right _) ε) :
    VerdictsPicked (fun v => gateBitCheck (ok v) (A v)) e e' right (ε · + setupError) := fun a b St com hc pr hp => by
  refine averaged (G := fun v h => eventProbability (RandomizedOracleAlgorithm.run h ((com v).withQueryLog.bind fun x => (pr v x.1.2).bind fun y =>
    (if ok v then (A v).check x.1.1 y.1 y.2.1 y.2.2.1 else pure false).asExperimentStep.bind fun b => ((gateBitCheck (ok v) (A v)).read x.1.1 ((A v).shared y.2.2.1) y.2.2.2).asExperimentStep.bind fun r =>
      .done (e v x.1.1.1 (withoutValues v x.2), e' v x.1.1.2 (withoutValues v x.2), y.1, y.2.1, b, r ((A v).slot y.2.2.1))))
    {z | z.2.2.2.2.1 = true ∧ ∃ r ∈ z.2.2.2.2.2, ¬ ∃ w ∈ z.1, ∃ g ∈ z.2.1, right v w g z.2.2.1 z.2.2.2.1 r}) (fun _ _ => chance_one ..) fun f good => ?_
  cases k : ok (shown f)
  · exact le_of_eq_of_le ((lintegral_congr fun h => never _ _ _ _ (fun _ _ => rfl) fun _ _ m => nomatch m.1).trans lintegral_zero) zero_le
  · exact s f good k a b _ _ (hc _) _ (hp _)
end KL
