-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveErrorCount
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.fixedParametersBindAndAreSound [KL.Final.Intake] : Prop :=
    let c (j : ℝ≥0∞) (m : ℕ) := j * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250
    ∃ Good : Set Hash, Measure.infinitePi (fun _ : BitString =>
      (PMF.uniformOfFintype Digest).toMeasure) Goodᶜ ≤ setupError ∧
    ∀ pp : SeparatedParameters flashProveChecker flashProveTranslator,
      let I := pp.published.translated
      let P := I.iop
      (pp.published.argument.index.toRandomized.QueryBound (2 ^ 54) ∧
        ∀ data secrets, ∀ provider ∈ pp.published.providers data secrets,
          provider.Complete) ∧
      let Right W G r := tensorRelation.Holds pp.onTensors W G r ∧
        ∃ i < pp.shapes.variants,
          pp.onTensors.WellFormed r (pp.shapes.longest i)
      ∃ (E : Commitment → Trace → Option P.Weights)
        (E' : Commitment → Trace → Option P.Safeguard),
      (let X (_ : Unit) : pp.published.argument.Extractor :=
        ⟨fun (C, _) Q => (E C Q).map I.weights,
          fun (C', _) Q => (E' C' Q).map I.safeguard⟩
      let δ (n : ℕ) : ℝ≥0∞ :=
        n / 2 ^ 128 + 47 / 2 ^ 125 + c 24 (n + 2 ^ 55) + setupError
      PreprocessingArgument.Binding X δ ∧ PreprocessingArgument.Sound X δ ∧
      PreprocessingArgument.RarelyFooled X δ
        (fun _ _ (C, _) _ => P.weights.passes (ofSafeguard := false)
          P.drawString C)
        (fun _ model _ _ => model = none) ∧
      PreprocessingArgument.RarelyFooled X δ
        (fun _ _ _ (C', _) =>
          P.safeguard.passes (ofSafeguard := true) P.drawString C')
        (fun _ _ constraints _ => constraints = none) ∧
      PreprocessingArgument.RarelyFooled X δ
        (fun _ _ (C, _) (C', _) (r, proof, opening) =>
          decides (P.checkAll C C' r proof opening))
        fun _ model constraints (r, _) =>
          ¬ ∃ W ∈ model, ∃ G ∈ constraints, Right W G r) ∧
      (let δ := fixedBindingError
      BindsWith P.commit E δ ∧ BindsWith P.commitSafeguard E' δ ∧
        IsStable (fun C Q => (E C Q, E' C Q)) δ) ∧
      let ε (y : ℝ≥0∞) (n k : ℕ) :=
        n / 2 ^ 128 + k * y + c 16 (n + 2 ^ 49 * k)
      let Message := ProofRequest × P.Proof × Bytes
      let check := fun (C, C') ((r, proof, opening) : Message) =>
        decides (P.checkAll C C' r proof opening)
      let Wrong := fun (C, C') Q ((r, _) : Message) (passes : Bool) =>
        passes ∧ ¬ ∃ w ∈ E C Q, ∃ g ∈ E' C' Q,
          Right (I.weights w) (I.safeguard g) r
      RarelyFooledRepeatedly check Wrong (ε (47 / 2 ^ 125) · · + setupError) ∧
      (∀ s ∈ Good, RarelyFooledRepeatedly
        (check · · |>.underOverride (givenStrings s)) Wrong
            (ε (47 / 2 ^ 125))) ∧
      ∀ τ ρ τ' : ℚ≥0, (∀ i < pp.shapes.variants,
          ∃ e ∈ countErrors pp.description i, e.withWork ≤ τ ∧
            e.roundWithoutWork ≤ ρ ∧ e.withoutWork ≤ τ') →
        RarelyFooledRepeatedly check Wrong (ε (.ofReal τ) · · + setupError) ∧
        ∀ (n n' k a b : ℕ) (committer : Bounded n ((Commitment × Commitment) ×
            {A : AdaptiveAdversary Message Bool //
              A.Bound n' k ∧ A.ExtensionBound b})),
          committer.val.ExtensionBound a →
          Prob (do
              let ((C, adversary), Q) ← committer.val.withTrace
              let run ← adversary.val.run (check C)
              pure (∃ x ∈ run, let (sent, reply) := x; Wrong C Q sent reply))
            {won | won} ≤ (a + b) * .ofReal ρ + k * .ofReal τ' +
              c 16 (n + n' + 2 ^ 49 * k) + 1 / 2 ^ 124

def Goal.digestsInStages : Prop :=
  ∀ {R} {Parameters Found : Type}
    {A : Parameters → PreprocessingArgument R} (i : ℕ)
    (small : ∀ pp, (A pp).index.toRandomized.QueryBound i)
    (digest : ∀ pp, (A pp).Commitment → Commitment)
    (ℰ : Commitment → Trace → Found) (δ ε : ℕ → ℝ≥0∞)
    (stable : IsStable ℰ δ)
    (model : Parameters → Found → Option R.Model)
    (constraints : Parameters → Found → Option R.Constraints)
    {Answer : Parameters → Type} (check Wrong)
    (rarely : PreprocessingArgument.RarelyFooled (Answer := Answer)
      (fun pp => (⟨fun C Q => model pp (ℰ (digest pp C) Q),
        fun C Q => constraints pp (ℰ (digest pp C) Q)⟩ : (A pp).Extractor))
      ε check Wrong)
    (n₀ n₁ : ℕ) (chooser : ParameterAdversary (A · |>.Keys) (fun pp =>
      (A pp).Commitment × (A pp).Commitment × Answer pp) n₀ n₁),
    Prob (do
        let (some ⟨pp, keys, C, C', answer⟩, all) ←
          chooser.run (A · |>.index) | pure False
        let passes ← (check pp keys C C' answer).toRandomized
        let After D (Q : Trace) := Q <+: all ∧
          List.ofFn (digest pp D) ∈ Q.queries
        pure (passes = true ∧ ¬ ∃ w g,
          (∀ Q, After C Q → model pp (ℰ (digest pp C) Q) = w) ∧
          (∀ Q, After C' Q → constraints pp (ℰ (digest pp C') Q) = g) ∧
          ¬ Wrong pp w g answer))
      {won | won} ≤ ε (n₀ + n₁) + δ (n₀ + i + n₁)

def Goal.acceptedRequestsAreWellFormedAndBound [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    (∀ hash C C' r proof opening,
      (decides (pp.iop.checkAll C C' r proof opening)).evaluate hash = true →
      let B := pp.shapes.shape (pp.iop.indexOf proof.layout)
      pp.onTensors.WellFormed r (B.longestIn B.positions)) ∧
    let P := pp.published.iop
    ∀ (n : ℕ) (adversary : Bounded n ((Commitment × Commitment) ×
        P.Proof × (Bool → ProofRequest × Bytes × Bytes))),
      Prob (do
          let ((C, C'), (p, key, strings), sent) ← adversary.val
          let passes second := let (r, slotString, opening) := sent second
            (decides (P.checkAll C C' r
              (p, key, { strings with slotString }) opening)).toRandomized
          let slot second := let (_, slotString, _) := sent second; slotNumber slotString
          let rest second := let (r, _) := sent second; { r with score := 0 }
          pure ((← passes (second := false)) ∧ (← passes (second := true)) ∧
            slot (second := false) = slot (second := true) ∧
            rest (second := false) ≠ rest (second := true)))
        {won | won} ≤ fixedBindingError n

def Goal.batchProversHideAtAnyQueries [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
    (∀ description, countQueries description ≤ 2 ^ 51) ∧
    let ζ (b r n k : ℕ) := generalZeroKnowledgeError b r k (n + k + 2 ^ 54) +
      k * (3 * n + 21 * 2 ^ 46 * k + 2 ^ 56) / 2 ^ 231
    (∃ simulator : ∀ pp : BatchProverParameters K T,
        StatefulSimulator pp.iop.Keys
        Publication (DisclosedStep pp.iop) StepAnswer,
      ∀ (ι : Type) (pp : ι → BatchProverParameters K T) (Z : ∀ _, _)
          (b r N : ℕ),
      (∀ i, countQueries (pp i).description ≤ b ∧ (pp i).chosen.links ≤ r ∧
        ∃ secrets, Z i ∈ (pp i).batchProvers secrets) →
      StatefulProver.ZeroKnowledge (pp · |>.iop.generateKeys) Z
        (simulator <| pp ·) (fun _ => N) (ζ b r)) ∧
    ζ (2 ^ 48) 0 (2 ^ 64) (2 ^ 15) ≤ 1 / 2 ^ 147

end Statements
