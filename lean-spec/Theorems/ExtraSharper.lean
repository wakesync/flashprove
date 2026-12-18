-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Extra.SharpFixed
import Proofs.Extra.SharpHides
import Proofs.Extra.SharpStages
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **At fixed parameters, FlashProve binds and is sound with smaller errors.** Let $\sigma$ be the error of the setup (`setupError`), and let
$$c(j, m) = \frac{j\, (m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}}.$$
There is a set $\mathcal G$ of functions from bit strings to digests, which a uniform function misses with probability at most $\sigma$, such that the following holds for all separated parameters (`SeparatedParameters`). Take FlashProve on tensors (`SeparatedParameters.argument`) and the IOP $\Pi$, both under the published separators (`SeparatedParameters.published`).
The indexer makes at most $2^{54}$ hash queries. For any prover description and set of secrets, the specified providers (`SeparatedParameters.providers`) are complete (`PreprocessingArgument.Provider.Complete`).
Call a request _satisfied and well formed_ for two families of tensors if it is satisfied for them (`IndexedRelation.Holds`) and well formed up to the length bound of some length variant (`SpecOnTensors.WellFormed`). There are functions $E$ and $E'$ of a digest and a query log such that the rest holds. The first returns weights of $\Pi$ or nothing, and the second a safeguard or nothing.
Let the extractor $X$ return the tensors of what $E$ and $E'$ give. With $X$, FlashProve is binding and sound (`PreprocessingArgument.Binding`, `PreprocessingArgument.Sound`), with error
$$\delta(n) = \frac{n}{2^{128}} + \frac{47}{2^{125}} + c(24, n + 2^{55}) + \sigma.$$
The extractor $X$ is rarely fooled with error $\delta$ (`PreprocessingArgument.RarelyFooled`) in three more ways. The checks read the digests alone, and take keys from the cheating prover's candidate forgery.

- A commit string passes for the digest for the weights (`Encoding.passes`), and nothing is extracted from it.
- A commit string passes for the digest for the safeguard, and nothing is extracted from it.
- A request passes the full request check with a proof and an opening (`HolographicProtocol.checkAll`), and no tensors are extracted for which it is satisfied and well formed.
The commitments to weights and to a safeguard are binding with $E$ and $E'$ (`BindsWith`), and the pair of $E$ and $E'$ is stable (`IsStable`), all with the binding error (`fixedBindingError`).
Under two digests, let a submission be a request with a proof and an opening, and let the response say whether the full request check passes. A submission is wrong if it passes, and no secrets are extracted for whose tensors the request is satisfied and well formed. Let
$$\varepsilon_y(n, k) = \frac{n}{2^{128}} + k y + c(16, n + 2^{49} k), \qquad y_0 = \frac{47}{2^{125}}.$$
This check is rarely fooled over many submissions (`RarelyFooledRepeatedly`), with error $\varepsilon_{y_0} + \sigma$.
For each function in $\mathcal G$, the check that takes its random string from this function (`givenStrings`) is rarely fooled over many submissions, with error $\varepsilon_{y_0}$.
For the rest, let the security-bits calculator return counted errors for each length variant (`countErrors`, `CountedErrors`), which are at most $\tau$, $\rho$ and $\tau'$, in this order. Then the check with its own random string is rarely fooled over many submissions, with error $\varepsilon_\tau + \sigma$.
In the experiment with this check and many submissions, let the committer make at most $n$ queries, at most $a$ of them state-extending (`RandomizedAlgorithm.ExtensionBound`). Let the adversary make at most $n'$ queries, at most $b$ of them state-extending, and send at most $k$ submissions. Some submission is wrong with probability at most
$$(a + b) \rho + k \tau' + c(16, n + n' + 2^{49} k) + \frac{1}{2^{124}}.$$ -/
theorem fixedParametersBindAndAreSound :
    let c (j : ℝ≥0∞) (m : ℕ) := j * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250
    ∃ Good : Set Hash, Measure.infinitePi (fun _ : BitString =>
      (PMF.uniformOfFintype Digest).toMeasure) Goodᶜ ≤ setupError ∧
    ∀ pp : SeparatedParameters validityChecker.core translator.core,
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
          ∃ e ∈ validityChecker.countErrors pp.description i, e.withWork ≤ τ ∧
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
              c 16 (n + n' + 2 ^ 49 * k) + 1 / 2 ^ 124 := by
  set_option smartUnfolding false in exact @Proved.fixedParametersBindAndAreSound _

/-! **Stable extractors stay rarely fooled when digests are announced at different times.** Take a family of preprocessing arguments whose indexers make at most $i$ hash queries, and assign a digest to each of their commitments. Let $\mathcal E$ be a stable extractor with error $\delta$ (`IsStable`). Take extractors for the family whose results are functions of the parameters and of what $\mathcal E$ gives for the digest of the commitment. Let them be rarely fooled with error $\varepsilon$, for some check and condition on wrong candidate forgeries (`PreprocessingArgument.RarelyFooled`).
Take a parameter-choosing adversary (`ParameterAdversary`) with $n_0$ and $n_1$ queries, whose second choice consists of commitments $C$, $C'$ and a candidate forgery. The adversary runs, and then the check.
Let $w$ range over models and nothing, $g$ over constraints and nothing, and $Q$ over the prefixes of the query log of the adversary's execution (`ParameterAdversary.run`). With probability at most $\varepsilon(n_0 + n_1) + \delta(n_0 + i + n_1)$, the check passes and no $w$ and $g$ have the following properties.

- From $C$ and every $Q$ in which the digest of $C$ is announced, $w$ is extracted.
- From $C'$ and every $Q$ in which the digest of $C'$ is announced, $g$ is extracted.
- The candidate forgery isn't wrong for $w$ and $g$. -/
theorem digestsInStages {R} {Parameters Found : Type}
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
      (A pp).Commitment × (A pp).Commitment × Answer pp) n₀ n₁) :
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
      {won | won} ≤ ε (n₀ + n₁) + δ (n₀ + i + n₁) := by
  with_reducible_and_instances exact @Proved.digestsInStages R Parameters Found A i small digest ℰ δ ε stable model constraints Answer check Wrong rarely n₀ n₁ chooser

/-! **An accepted request is well formed, and its slot fixes it up to the score.** Take separated parameters (`SeparatedParameters`). At any hash function, let a request pass the full request check with a proof (`HolographicProtocol.checkAll`). Then it is well formed (`SpecOnTensors.WellFormed`) up to the maximum sequence length (`BatchShape.longestIn`) for the positions of a slot track of the proof's length variant.
Under the published separators (`SeparatedParameters.published`), let an adversary make at most $n$ hash queries and return two digests, a proof and two requests to prove (`ProofRequest`), each with a client string and an opening. With probability at most the binding error at $n$ (`fixedBindingError`), all of the following holds.

- Each request passes the full request check under the two digests, with its opening, and with its client string in place of the proof's.
- The two client strings give the same slot (`slotNumber`).
- The requests differ in prompt, output or safeguard bits. -/
theorem acceptedRequestsAreWellFormedAndBound
    (pp : SeparatedParameters validityChecker.core translator.core) :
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
        {won | won} ≤ fixedBindingError n := by
  with_reducible_and_instances exact @Proved.acceptedRequestsAreWellFormedAndBound _ pp

/-! **Zero knowledge for batches at any number of queries.** All parameters are for FlashProve's validity checker and translator.
The query count that the security-bits calculator returns (`countQueries`) is at most $2^{51}$ for every verifier description.
With the general zero-knowledge error $\zeta_b$ (`generalZeroKnowledgeError`), let, for $n$ hash queries and $k$ proving steps,
$$\zeta'_{b, r}(n, k) = \zeta_b(r, k, n + k + 2^{54}) + \frac{k\, (3 n + 21 \cdot 2^{46} k + 2^{56})}{2^{231}}.$$
There is a simulator for each value of the parameters of a batch prover (`BatchProverParameters`), such that the following holds for all $b$ and $r$. Take any family of specified batch provers (`BatchProverParameters.batchProvers`), whose verifier descriptions have a query count of at most $b$, and whose chosen proof bounds have at most $r$ link proofs. Under the indexer's keys (`HolographicProtocol.generateKeys`), it has zero knowledge by these simulators for any number of proving steps, with error $\zeta'_{b, r}$ (`StatefulProver.ZeroKnowledge`).
We have $\zeta'_{2^{48},\, 0}(2^{64}, 2^{15}) \le 2^{-147}$. -/
theorem batchProversHideAtAnyQueries :
    let K := validityChecker.core
    let T := translator.core
    (∀ description, validityChecker.countQueries description ≤ 2 ^ 51) ∧
    let ζ (b r n k : ℕ) := generalZeroKnowledgeError b r k (n + k + 2 ^ 54) +
      k * (3 * n + 21 * 2 ^ 46 * k + 2 ^ 56) / 2 ^ 231
    (∃ simulator : ∀ pp : BatchProverParameters K T,
        StatefulSimulator pp.iop.Keys
        Publication (DisclosedStep pp.iop) StepAnswer,
      ∀ (ι : Type) (pp : ι → BatchProverParameters K T) (Z : ∀ _, _)
          (b r N : ℕ),
      (∀ i, validityChecker.countQueries (pp i).description ≤ b ∧
        (pp i).chosen.links ≤ r ∧
        ∃ secrets, Z i ∈ (pp i).batchProvers secrets) →
      StatefulProver.ZeroKnowledge (pp · |>.iop.generateKeys) Z
        (simulator <| pp ·) (fun _ => N) (ζ b r)) ∧
    ζ (2 ^ 48) 0 (2 ^ 64) (2 ^ 15) ≤ 1 / 2 ^ 147 := by
  with_reducible_and_instances exact @Proved.batchProversHideAtAnyQueries _

end Statements
