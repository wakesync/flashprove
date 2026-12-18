-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Fixing
import Statements.Code.FlashProveInterpreter
import Statements.Code.Slots
import Statements.Code.VerifierCallWithSlots
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.soundBesideBitsCheck : Prop :=
    let T : Translator flashProveChecker := flashProveTranslator
    ∃ E E' : TensorExtractor, BindsAndIsSound T E E' ∧
      ∀ l, RarelyFooledRepeatedly
        (fun (C, (_ : Fin l → Commitment)) (π : AnyProof T) => do
          pure (← π.accepted C, ← π.bitsPass C))
        (fun (C, named) Q π (accepted, _) => accepted ∧
          ¬ (π.RequestHolds tensorRelation.Holds E E' C (.range named) Q ∧
            π.MeetsScore E C Q))
        (errorForManyCommitments l)

def Goal.executableChecksSlots : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    (∀ (build : ℕ) (logging : Bool) (i : Fin pp.shapes.variants)
        batchLayout C proof requests bySlot,
      runVerifierWithSlots pp.description build logging i batchLayout C
          proof requests bySlot =
        pp.published.translated.answerWithSlots i batchLayout C proof
          requests bySlot) ∧
    ∀ C C' x proof, (pp.iop.checkWithoutMessages C C' x
      proof).run.toRandomized.QueryBound (2 ^ 49)

def Goal.batchProversOpenSlots [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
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
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146))

def Goal.sharedBatchProversOpenSlots [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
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
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

end Statements
