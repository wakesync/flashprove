-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ManyPicked

/-! The game on texts for systems that are picked knowing the public strings, beside the implementation's game on bits. -/

noncomputable section
namespace Proofs.Attacks
open KL FlashProve FlashProve.Compiler FlashProve.Compiler.Proof VerifiableInference MeasureTheory
open scoped ENNReal
variable (variants : List Token → List (List Token))
/-- SoundAdaptiveAtEachWith, where system, committer and prover are picked knowing the public strings. -/
def ManyPicked (A : Published → ArgumentSystem) (extractor : ∀ v, Commitment → QueryLog → Option (A v).Weights) (claim : ∀ v, (A v).Weights → List Token → List Token → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries proofs : ℕ) (State : Published → Type) (committer : ∀ v, RandomizedOracleAlgorithm (Commitment × State v)), (∀ v, (committer v).QueryBound committerQueries) →
    ∀ prover : ∀ v, State v → AdaptiveProverEach (A v).Proof, (∀ v state, (prover v state).Bound proverQueries proofs) →
      ∫⁻ hash, (let v := shown hash; eventProbability (RandomizedOracleAlgorithm.run hash do
          let ((commitment, state), trace) ← (committer v).withQueryLog
          let checked ← (A v).interactEach variants commitment (prover v state)
          pure (extractor v commitment (withoutValues v trace), checked))
        {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧ ¬ ∃ weights, extracted = some weights ∧ claim v weights prompt output}) ∂uniformRandomOracle ≤ ε (committerQueries + proverQueries) proofs
variable {variants} {X : Type} (v : Published)
def givenTo : AdaptiveProverEach X → AdaptiveProverEach X
  | .stop => .stop | .sample b k => .sample b fun d => givenTo (k d) | .send p o π k => .send p o π fun d => givenTo (k d)
  | .query i k => (v i).elim (.query i fun d => givenTo (k d)) fun a => givenTo (k a)
theorem givenTo_bound : ∀ {x : AdaptiveProverEach X} {q q' n}, x.Bound q n → q ≤ q' → (givenTo v x).Bound q' n
  | .stop, _, _, _, _, _ => by simp [givenTo, AdaptiveProverEach.Bound]
  | .sample _ k, _, _, _, b, l => by simp only [givenTo, AdaptiveProverEach.Bound] at b ⊢; exact fun d => givenTo_bound (b d) l
  | .send _ _ _ k, _, _, 0, b, _ => by simp [AdaptiveProverEach.Bound] at b
  | .send _ _ _ k, _, _, _ + 1, b, l => by simp only [givenTo, AdaptiveProverEach.Bound] at b ⊢; exact fun d => givenTo_bound (b d) l
  | .query i k, _ + 1, _ + 1, _, b, l => by
    rw [givenTo]; cases v i
    exacts [fun d => givenTo_bound (b d) (by omega), givenTo_bound (b _) (by omega)]
omit v
theorem manyPicked {A : Published → ArgumentSystem} {e claim ε} (s : ∀ f, Listed.Good f → SoundAdaptiveAtEachWith ((A (shown f)).withValues (shown f)) (e _) (claim _) variants ε) :
    ManyPicked variants (fun v => (A v).underRule endRule) e claim fun q n => ε q n + 1 / 2 ^ 250 + setupError := fun a b n St com hc pr hp => by
  refine averaged (G := fun v h => eventProbability (RandomizedOracleAlgorithm.run h ((com v).withQueryLog.bind fun x => (((A v).underRule endRule).interactEach variants x.1.1 (pr v x.1.2)).bind fun y => .done (e v x.1.1 (withoutValues v x.2), y)))
    {z | ∃ p o, (p, o, true) ∈ z.2 ∧ ¬ ∃ w, z.1 = some w ∧ claim v w p o}) (fun _ _ => chance_one ..) fun f good => ?_
  refine le_of_eq_of_le (lintegral_congr fun h => congrArg (eventProbability · _) (run_log_withValues _ h _ fun r log => run_bind_congr _ _ ?_ fun _ => by rfl))
    (many_ruled endRule_rare (s f good) a b n _ _ (queryBound_withValues _ (hc _)) (fun x => givenTo (shown f) (pr _ x)) fun x => givenTo_bound _ (hp _ x) le_rfl)
  have ve l : (((A (shown f)).underRule endRule).verifyEach r.1 l).run (hashWithValues (shown f) h) = ((((A (shown f)).withValues (shown f)).underRule endRule).verifyEach r.1 l).run h := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [ArgumentSystem.verifyEach, bind, through_run_bind, through_run_step, ih]
      rw [← evaluate_withValues]; exact congrArg (PMF.bind · _) (congrArg _ (ruled_shown f h true _ false))
  generalize pr _ r.2 = P
  induction P with
  | «stop» => rfl
  | query i k ih => refine .trans (ih (hashWithValues _ h i)) (.trans ?_ (congrArg (RandomizedOracleAlgorithm.run h <| ArgumentSystem.interactEach _ variants r.1 ·) (givenTo.eq_4 ..).symm)); rw [hashWithValues]; cases shown f i <;> rfl
  | sample b n ih => exact congrArg (PMF.bind _) (funext ih)
  | send p o π n ih => exact run_bind_congr _ _ (ve _) fun _ => run_bind_congr _ _ (ih _) fun _ => by rfl
end Proofs.Attacks
