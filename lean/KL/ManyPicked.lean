-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ManyPicked.lean: the games for many proofs and answers. -/
import KL.CardsListed
import KL.StringFamily
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference MeasureTheory
open scoped ENNReal
variable (variants : List Token → List (List Token))
/-- SoundAdaptiveAtEachWith, where system, committer and prover are picked knowing the public strings. -/
def ManyPicked (A : Published → ArgumentSystem) (extractor : ∀ v, Commitment → QueryLog → Option (A v).Weights) (claim : ∀ v, (A v).Weights → List Token → List Token → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries proofs : ℕ) (State : Published → Type) (committer : ∀ v, RandomizedOracleAlgorithm (Commitment × State v)), (∀ v, (committer v).QueryBound committerQueries) →
    ∀ prover : ∀ v, State v → AdaptiveProverEach (A v).Proof, (∀ v state, (prover v state).Bound proverQueries proofs) →
      ∫⁻ hash, (let v := shown hash; eventProbability (RandomizedOracleAlgorithm.run hash do
          let ((commitment, state), queryLog) ← (committer v).withQueryLog
          let checked ← (A v).interactEach variants commitment (prover v state)
          pure (extractor v commitment (withoutValues v queryLog), checked))
        {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧ ¬ ∃ weights, extracted = some weights ∧ claim v weights prompt output}) ∂uniformRandomOracle ≤ ε (committerQueries + proverQueries) proofs
/-- VerdictsSoundAdaptiveAtEach in the same way. -/
def ManyVerdictsPicked {W S : Published → Type} (A : Published → BitCheck) (extractor : ∀ v, Commitment → QueryLog → Option (W v)) (extractor' : ∀ v, Commitment → QueryLog → Option (S v))
    (IsRight : ∀ v, W v → S v → List Token → List Token → (A v).Reading → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries providerQueries answers : ℕ) (State : Published → Type) (committer : ∀ v, RandomizedOracleAlgorithm ((Commitment × Commitment) × State v)), (∀ v, (committer v).QueryBound committerQueries) →
    ∀ provider : ∀ v, State v → AdaptiveParty (List Token × List Token × (A v).ClientFiles × (A v).Evidence) (List (List Token × Bool) × (ℕ → Option (A v).Reading)), (∀ v state, (provider v state).Bound providerQueries answers) →
      ∫⁻ hash, (let v := shown hash; eventProbability (RandomizedOracleAlgorithm.run hash do
          let ((commitments, state), queryLog) ← (committer v).withQueryLog
          let checked ← (provider v state).interact ((A v).answer variants commitments)
          pure (extractor v commitments.1 (withoutValues v queryLog), extractor' v commitments.2 (withoutValues v queryLog), checked))
        {(extracted, extracted', checked) | ∃ prompt output files evidence each readings variant, ((prompt, output, files, evidence), each, readings) ∈ checked ∧ (variant, true) ∈ each ∧
          ∃ r ∈ readings ((A v).slot files), ¬ ∃ weights ∈ extracted, ∃ safeguard ∈ extracted', IsRight v weights safeguard variant output r}) ∂uniformRandomOracle ≤ ε (committerQueries + providerQueries) answers
variable {variants} {X R : Type} (v : Published)
def givenTo' : AdaptiveParty X R → AdaptiveParty X R
  | .stop => .stop | .sample b k => .sample b fun d => givenTo' (k d) | .send x k => .send x fun d => givenTo' (k d)
  | .query i k => (v i).elim (.query i fun d => givenTo' (k d)) fun a => givenTo' (k a)
theorem givenTo_bound' : ∀ {x : AdaptiveParty X R} {q q' n}, x.Bound q n → q ≤ q' → (givenTo' v x).Bound q' n
  | .stop, _, _, _, _, _ => by simp [givenTo', AdaptiveParty.Bound]
  | .sample _ k, _, _, _, b, l => by simp only [givenTo', AdaptiveParty.Bound] at b ⊢; exact fun d => givenTo_bound' (b d) l
  | .send _ k, _, _, 0, b, _ => by simp [AdaptiveParty.Bound] at b
  | .send _ k, _, _, _ + 1, b, l => by simp only [givenTo', AdaptiveParty.Bound] at b ⊢; exact fun d => givenTo_bound' (b d) l
  | .query i k, _ + 1, _ + 1, _, b, l => by
    rw [givenTo']; cases v i
    exacts [fun d => givenTo_bound' (b d) (by omega), givenTo_bound' (b _) (by omega)]
omit v
theorem verdictsAtString {W S : Type} {A : BitCheck} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right : W → S → List Token → List Token → A.Reading → Prop} {ε} (f : Hash) {check read} (same : ∀ h, (∀ c p o π, (A.check c p o π).evaluate (hashWithValues (shown f) h) = DeterministicOracleAlgorithm.evaluate h (check c p o π)) ∧
      ∀ c x y, (A.read c x y).evaluate (hashWithValues (shown f) h) = DeterministicOracleAlgorithm.evaluate h (read c x y)) (s : VerdictsSoundAdaptiveAtEach { A with check, read } variants e e' right ε)
    (a b n) (St : Type) (com : RandomizedOracleAlgorithm ((Commitment × Commitment) × St)) (hc : com.QueryBound a) (pr : St → AdaptiveParty _ _) (hp : ∀ x, (pr x).Bound b n) :
    ∫⁻ h, eventProbability (RandomizedOracleAlgorithm.run (hashWithValues (shown f) h) (com.withQueryLog.bind fun x => ((pr x.1.2).interact ((A.underRule endRule).answer variants x.1.1)).bind fun y =>
      .done (e x.1.1.1 (withoutValues (shown f) x.2), e' x.1.1.2 (withoutValues (shown f) x.2), y)))
    {z | ∃ p o files evidence each readings u, ((p, o, files, evidence), each, readings) ∈ z.2.2 ∧ (u, true) ∈ each ∧ ∃ r ∈ readings (A.slot files), ¬ ∃ w ∈ z.1, ∃ g ∈ z.2.1, right w g u o r} ∂uniformRandomOracle ≤ ε (a + b) n + 1 / 2 ^ 250 := by
  refine le_of_eq_of_le (lintegral_congr fun h => congrArg (eventProbability · _) (run_log_withValues _ h _ fun r log => run_bind_congr _ _ ?_ fun _ => by rfl))
    (readings_ruled endRule_rare s a b n _ _ (queryBound_withValues _ hc) (fun x => givenTo' (shown f) (pr x)) fun x => givenTo_bound' _ (hp x) le_rfl)
  have one x : ((A.underRule endRule).answer variants r.1 x).evaluate (hashWithValues (shown f) h) = (((BitCheck.trying { A with check, read } ([·])).underRule endRule).answer variants r.1 x).evaluate h := by
    rw [evaluate_answer, evaluate_answer]
    simp only [BitCheck.underRule, BitCheck.trying, evaluate_underRule, rule_shown, same, List.map, anyAccepts, through_evaluate_bind]
    refine Prod.ext (List.map_congr_left fun u _ => congrArg _ ?_) rfl
    cases (check r.1 u x.2.1 x.2.2.1).evaluate _ <;> rfl
  generalize pr r.2 = P
  induction P with
  | «stop» => rfl
  | query i k ih => refine .trans (ih (hashWithValues _ h i)) (.trans ?_ (congrArg (RandomizedOracleAlgorithm.run h <| AdaptiveParty.interact _ ·) (givenTo'.eq_4 ..).symm)); rw [hashWithValues]; cases shown f i <;> rfl
  | sample b n ih => exact congrArg (PMF.bind _) (funext ih)
  | send x n ih => exact (run_step_bind ..).trans (.trans (by rw [one]; exact run_bind_congr _ _ (ih _) fun _ => by rfl) (run_step_bind ..).symm)
theorem manyVerdictsPicked {W S : Published → Type} {A : Published → BitCheck} {e : ∀ v, _ → _ → Option (W v)} {e' : ∀ v, _ → _ → Option (S v)} {right ε}
    (s : ∀ f, Listed.Good f → ∃ check read, (∀ h, (∀ c p o π, ((A (shown f)).check c p o π).evaluate (hashWithValues (shown f) h) = (check c p o π).evaluate h) ∧
      ∀ c x y, ((A (shown f)).read c x y).evaluate (hashWithValues (shown f) h) = (read c x y).evaluate h) ∧ VerdictsSoundAdaptiveAtEach { A (shown f) with check, read } variants (e _) (e' _) (right _) ε) :
    ManyVerdictsPicked variants (fun v => (A v).underRule endRule) e e' right fun q n => ε q n + 1 / 2 ^ 250 + setupError := fun a b n St com hc pr hp => by
  refine averaged (G := fun v h => eventProbability (RandomizedOracleAlgorithm.run h ((com v).withQueryLog.bind fun x => ((pr v x.1.2).interact (((A v).underRule endRule).answer variants x.1.1)).bind fun y =>
      .done (e v x.1.1.1 (withoutValues v x.2), e' v x.1.1.2 (withoutValues v x.2), y)))
    {z | ∃ p o files evidence each readings u, ((p, o, files, evidence), each, readings) ∈ z.2.2 ∧ (u, true) ∈ each ∧ ∃ r ∈ readings ((A v).slot files), ¬ ∃ w ∈ z.1, ∃ g ∈ z.2.1, right v w g u o r}) (fun _ _ => chance_one ..) fun f good => ?_
  obtain ⟨check, read, same, s⟩ := s f good
  exact verdictsAtString f same s a b n _ _ (hc _) _ (hp _)
end KL
