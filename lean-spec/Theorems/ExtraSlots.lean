-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Slots
import Proofs.Extra.Slots
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Soundness survives access to the check without prompt and output.** There are tensor extractors $\mathcal E$ and $\mathcal E'$ with which FlashProve binds and is sound on tensors (`BindsAndIsSound`), such that for each $l$ the following check is rarely fooled over many submissions (`RarelyFooledRepeatedly`) with the error for $l$ commitments to constraints (`errorForManyCommitments`).

- The commitments are a digest $C$ for the model and $l$ digests for constraints.
- A submission is a proof under any parameters (`AnyProof`). The response says whether it is accepted under $C$ (`AnyProof.accepted`), and whether its safeguard bits pass (`AnyProof.bitsPass`).
- A submission is wrong if it is accepted and fails at least one of two conditions. The first is that, if it names one of the $l$ digests, its request is satisfied for the relation on tensors, $C$ and the set of the $l$ digests (`AnyProof.RequestHolds`, `tensorRelation`). The second is that it meets its score for $C$ (`AnyProof.MeetsScore`). -/
theorem soundBesideBitsCheck :
    let T : Translator validityChecker.core := translator.core
    ∃ E E' : TensorExtractor, BindsAndIsSound T E E' ∧
      ∀ l, RarelyFooledRepeatedly
        (fun (C, (_ : Fin l → Commitment)) (π : AnyProof T) => do
          pure (← π.accepted C, ← π.bitsPass C))
        (fun (C, named) Q π (accepted, _) => accepted ∧
          ¬ (π.RequestHolds tensorRelation.Holds E E' C (.range named) Q ∧
            π.MeetsScore E C Q))
        (errorForManyCommitments l) := by
  with_reducible_and_instances exact @Proved.soundBesideBitsCheck

/-! **The executable verifier also runs the check without prompt and output.** Both of the following hold for all separated parameters (`SeparatedParameters`).

- Take a length variant, and the executable verifier with requests by slot (`runVerifierWithSlots`) at any build number, with or without logging. On all further inputs it returns the results of the checks of requests and of requests by slot (`KeyedIOP.answerWithSlots`) under the published separators.
- The check without prompt and output (`HolographicProtocol.checkWithoutMessages`), executed without the proof-of-work fallback (`workFallback`), makes at most $2^{49}$ hash queries on any input. -/
theorem executableChecksSlots
    (pp : SeparatedParameters validityChecker.core translator.core) :
    (∀ (build : ℕ) (logging : Bool) (i : Fin pp.shapes.variants)
        batchLayout C proof requests bySlot,
      descriptionVerifier.verifyWithSlots pp.description build logging i
          batchLayout C proof requests bySlot =
        pp.published.translated.answerWithSlots i batchLayout C proof
          requests bySlot) ∧
    ∀ C C' x proof, (pp.iop.checkWithoutMessages C C' x
      proof).run.toRandomized.QueryBound (2 ^ 49) := by
  with_reducible_and_instances exact @Proved.executableChecksSlots pp

/-! **Batch provers with opened slots are complete and zero knowledge.** Keys are made by the indexer of the IOP (`HolographicProtocol.generateKeys`). Let specified batch provers (`BatchProverParameters.batchProvers`) open slots (`StatefulProver.openingSlots`), with proving steps extended as in `DisclosedStep.disclosing`.
At every hash function, with the indexer's keys, the proving steps of every real execution of a session pass (`HolographicProtocol.OpenedPass`), for these keys and the secrets of the session.
There is a simulator for each value of the parameters, such that any family of these batch provers has zero knowledge (`StatefulProver.ZeroKnowledge`) for up to $2^{64}$ hash queries, with the numbers of proving steps and the errors of `batchProversHideOthers`. -/
theorem batchProversOpenSlots :
    let K := validityChecker.core
    let T := translator.core
    let index (pp : BatchProverParameters K T) := pp.iop.generateKeys
    let Specified (pp : BatchProverParameters K T) H secrets := ∃ join,
      ⟨H, join⟩ ∈ pp.translated.provers pp.proverDescription secrets
    let Z (pp : BatchProverParameters K T) H secrets :=
      (pp.translated.batchProver pp.onTensors.IsValid H pp.chosen
        secrets).openingSlots id DisclosedStep.disclosing
    (∀ pp H secrets, Specified pp H secrets →
      ∀ hash, ∀ keys ∈ (index pp).evaluate hash,
      ∀ n k (session : (Z pp H secrets).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
        pp.iop.OpenedPass session.secrets.val hash keys
          view.key view.proofs) ∧
    ∃ simulator : ∀ pp : BatchProverParameters K T, StatefulSimulator
        pp.iop.Keys Publication
        (DisclosedStep pp.iop × List (ℕ × ℕ)) (StepAnswer × List Bytes),
      ∀ (ι : Type) (pp : ι → BatchProverParameters K T) (H secrets : ∀ _, _),
      (∀ i, Specified (pp i) (H i) (secrets i)) →
      let Hides (steps : ℕ) (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge
        (index <| pp ·) (fun i => Z (pp i) (H i) (secrets i))
        (simulator <| pp ·) (fun _ => steps)
        fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Proved.batchProversOpenSlots _

/-! **Co-committed batch provers with opened slots are complete and zero knowledge.** Keys are made by the joint indexer (`SharedParameters.index`). Let the joint batch provers (`SharedParameters.batchProver`) of specified joint provers (`SharedParameters.provers`) open slots (`StatefulProver.openingSlots`), with proving steps extended as in `DisclosedStep.disclosing`.
At every hash function, with the indexer's keys, and in every real execution of a session, all co-committed batch provers publish the same commitment to weights, and the proving steps of each pass (`HolographicProtocol.OpenedPass`), for its keys and secrets.
There is a simulator for each value of the parameters, such that the following holds. Take any family of these joint batch provers. In each, let the chosen numbers of link proofs, each plus $1$, sum to at most $N$. Then the family has zero knowledge (`StatefulProver.ZeroKnowledge`) within $t$ proving steps (`StepCount`) and $2^{64}$ hash queries, with error $9 (N + 1) t / 2^{160}$. -/
theorem sharedBatchProversOpenSlots :
    let K := validityChecker.core
    let T := translator.core
    let Z (z : SharedParameters K T) J secrets :=
      (z.batchProver J secrets).openingSlots id
        fun ⟨i, step⟩ more => ⟨i, step.disclosing more⟩
    (∀ (z : SharedParameters K T) secrets, ∀ J ∈ z.provers secrets,
      ∀ hash, ∀ keys ∈ z.index.evaluate hash,
      ∀ n k (session : (Z z J secrets).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (z.member i).iop.OpenedPass (session.secrets.val i) hash (keys i)
          (view.key i) (view.proofs.filterMap
            fun ((⟨j, step⟩, opened), answer) => if h : j = i
              then some ((h ▸ step, opened), answer) else none)) ∧
    ∃ simulator : ∀ z : SharedParameters K T, StatefulSimulator
        (∀ i, (z.member i).iop.Keys)
        (Fin (z.last + 1) → Commitment × ProofStrings)
        ((Σ i, DisclosedStep (z.member i).iop) × List (ℕ × ℕ))
        (StepAnswer × List Bytes),
      ∀ (ι : Type) (z : ι → SharedParameters K T) (J secrets : ∀ _, _) (N : ℕ),
      (∀ a, J a ∈ (z a).provers (secrets a) ∧
        ∑ i, (((z a).member i).chosen.links + 1) ≤ N) →
      ∀ t : StepCount, StatefulProver.ZeroKnowledge
        (z · |>.index)
        (fun a => Z (z a) (J a) (secrets a)) (simulator <| z ·)
        (fun _ => t) fun n _ =>
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1 := by
  with_reducible_and_instances exact @Proved.sharedBatchProversOpenSlots _

end Statements
