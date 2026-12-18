-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Fixing
import Statements.Code.JudgePrograms
import Statements.Code.Slots
import Statements.Code.Earlier.PlainSlots
import Proofs.Earlier.HeldProofs
import Proofs.Earlier.Published

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open Statements
namespace Proofs.Family.Slots
open KL
open KL.Eval (Scored)

/-! The statements on slots, for one explicit protocol. -/
def CommitProofsRejectNonSecrets {claim : ProtocolClaim} (P₀ : ExplicitProtocol claim) (E : Commitment → Trace → Option KL.Eval.LanguageModel) (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) : Prop :=
    let P := P₀
    let S := P.iop.weights
    let S' := P.iop.safeguard
    let X := P.extractor E E'
      ∃ size size' : MatrixSize,
      (∀ string, (∀ w ρ, ∃ M, S.HasMatrix size w ρ M string) ∧
        ∀ g ρ, ∃ M, S'.HasMatrix size' g ρ M string) ∧
      let ε n := 2 * soundnessErrorForOne n
      X.RarelyFooled ε
        (fun _ (C, _) _ => S.passesOnMatrix size (ofSafeguard := false)
          P.iop.drawString C)
        (fun model _ (_, M, _) => ¬ ∃ w ρ, P.model w ∈ model ∧
          ∀ string, S.HasMatrix size w ρ M string) ∧
      X.RarelyFooled ε
        (fun _ _ (C', _) => S'.passesOnMatrix size' (ofSafeguard := true)
          P.iop.drawString C')
        (fun _ constraints (_, M, _) => ¬ ∃ g ρ,
          P.constraints g ∈ constraints ∧
          ∀ string, S'.HasMatrix size' g ρ M string) ∧
      let Excludes {Secret} (S : Encoding Secret) size :=
        let Encodes M := ∃ x ρ, ∀ string, S.HasMatrix size x ρ M string
        ∃ M M', ∃ a : Scalar, Encodes M ∧ Encodes M' ∧
          ¬ Encodes (a • M + (1 - a) • M')
      Excludes S size ∧ Excludes S' size'
def OutputsAreOneOfFew {claim : ProtocolClaim} (P₀ : ExplicitProtocol claim) (E : Commitment → Trace → Option KL.Eval.LanguageModel) : Prop :=
    let P := P₀
    let spec := claim.spec
    ∀ (L s : ℕ)
      (n n' k : ℕ) (committer : Bounded n (Commitment × List ℕ ×
        ((seed : ℕ) → {a : AdaptiveAdversary
          (ProofRequest × P.iop.Proof × Bytes) Bool // a.Bound n' k}))),
    Prob (do
        let ((C, prompt, adversary), Q) ← committer.val.withTrace
        let seed ← RandomizedAlgorithm.sample (2 ^ 256 - 1)
          fun draw => .done draw.val
        let run ← (adversary seed).val.run fun (r, proof, opening) =>
          decides (P.iop.checkAll C proof.strings.safeguardCommitment r proof
            opening)
        pure (∃ request rest, ((request, rest), true) ∈ run ∧
          ∃ r, request.Carries r ∧
          (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧
            r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧
            ¬ ∃ M ∈ E C Q, Eval.IsMember spec M ∧ let m := r.reply.length
              let close := closeReplies (Eval.eval spec M)
                (Eval.noiseNumber seed) prompt m a
              r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      {won | won} ≤ errorForAnyProtocol (n + n') k + permissiveShare
        (.range fun w => Eval.eval spec (P.model w)) L s
        Eval.noiseNumber
def WeightsAreFew {claim : ProtocolClaim} (P₀ : ExplicitProtocol claim) : Prop :=
    let P := (P₀).iop
    Finite P.Weights ∧ (Nat.card P.Weights).size ≤ 2 ^ 133
def RequestsAreWellFormedAndBound {claim : ProtocolClaim} (P₀ : ExplicitProtocol claim) : Prop :=
    let P := P₀.iop
    (∃ shapes, P₀.FormsBatches shapes ∧ ∀ hash C C' r proof opening,
      (decides (P.checkAll C C' r proof opening)).evaluate hash = true →
      let B := shapes.shape (P.indexOf proof.layout)
      r.WellFormed claim.spec (B.longestIn B.positions)) ∧
    ∀ (n : ℕ) (adversary : Bounded n ((Commitment × Commitment) ×
        P.Proof × (Bool → ProofRequest × Bytes × Bytes))),
      Prob (do
          let ((C, C'), (p, key, strings), sent) ← adversary.val
          let passes second := let (r, client, opening) := sent second
            (decides (P.checkAll C C' r
              (p, key, { strings with slotString := client }) opening)).toRandomized
          let slot second :=
            let (_, client, _) := sent second; slotNumber client
          let rest second := let (r, _) := sent second; { r with score := 0 }
          pure ((← passes (second := false)) ∧ (← passes (second := true)) ∧
            slot (second := false) = slot (second := true) ∧
            rest (second := false) ≠ rest (second := true)))
        {won | won} ≤ fixedBindingError n
def ChecksJoinByBatchDigest {claim : ProtocolClaim} (P₀ : ExplicitProtocol claim) (E : Commitment → Trace → Option KL.Eval.LanguageModel) (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) : Prop :=
    let P := P₀.iop
      let Message := P.Proof × Bytes × (ProofRequest ⊕ SlotRequest)
      ∀ (n n' k : ℕ) (committer : Bounded n ((Commitment × Commitment) ×
          {a : AdaptiveAdversary Message Bool // a.Bound n' k})),
        Prob (do
            let (((C, C'), adversary), Q) ← committer.val.withTrace
            let run ← adversary.val.run fun
              | (π, digest, .inl r) => do
                let found ← P.batchDigest (C, π.strings.safeguardCommitment) π
                pure (found = some digest &&
                  (← P.verify C (r.score :: r.prompt) r.output π))
              | (π, digest, .inr x) => do
                let found ← P.batchDigest (C, C') π
                pure (found = some digest &&
                  (← decides (P.checkWithoutMessages C C' x π)))
            pure (∃ digest π r π' x,
              P.Allows π.layout (r.score :: r.prompt) ∧
              ((π, digest, .inl r), true) ∈ run ∧
              ((π', digest, .inr x), true) ∈ run ∧
              x.slot = slotNumber π.strings.slotString ∧
              ¬ ∃ w g, P₀.model w ∈ E C Q ∧
                P₀.constraints g ∈ E' C' Q ∧
                P₀.IsValid (w, g) { r with bits := x.bits }))
          {won | won} ≤ soundnessErrorForMany (n + n') k
def VerifiersCheckSlots {claim : ProtocolClaim} (P₀ : ExplicitProtocol claim) (V₀ : SlotVerifier) : Prop :=
    let P := (P₀).iop
    (∃ read : (variant : ℕ) → Option Bytes → Option P.BatchLayout,
      (∀ p, ∃ i bytes, read i bytes = some p) ∧
      ∀ logging i bytes key C strings requests bySlot,
        let C' := strings.safeguardCommitment
        let passes client (check : P.Proof → Check Unit) :=
          (read i bytes).any fun p => (decides
            (check (p, key, { strings with slotString := client }))).evaluate blake2bHash
        V₀ logging i bytes key C strings requests
            bySlot =
          (requests.map fun (r, client, opening) =>
              passes client (P.checkAll C C' r · opening),
            bySlot.map fun x => passes [] (P.checkWithoutMessages C C' x))) ∧
    ∀ C C' x proof, (P.checkWithoutMessages C C' x
      proof).run.toRandomized.QueryBound (2 ^ 49)
def BatchProversOpenSlots {claim : ProtocolClaim} (P₀ : ExplicitProtocol claim) : Prop :=
    let P := P₀
    ∀ chosen, claim.bound.Covers chosen → ∃ simulator, ∀ x ∈ P.provers,
      let Z := (P.iop.batchProver P.IsValid x.provers chosen
        .univ).openingSlots id DisclosedStep.disclosing
      (∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash,
        ∀ n k (session : Z.Session n k),
        ∀ view ∈ ((session.real keys).run hash).support,
          P.iop.OpenedPass session.secrets.val hash keys view.key
            view.proofs) ∧
      let Hides (steps : ℕ) (ε : ℝ≥0∞) := Z.Hides P.iop.generateKeys simulator
        steps fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      (chosen.links = 0 → Hides (2 ^ 15) (1 / 2 ^ 146))
def BoundEnforcingProversOpenSlots {claim : ProtocolClaim} (P₀ : ExplicitProtocol claim) : Prop :=
  ∀ (chosen) (covered : claim.bound.Covers chosen),
    let P := P₀.iop
    let Z (x : JoiningProvers P) t := P.slotOpeningProver
      P₀.IsCorrectlyScored x.provers chosen .univ t
    (∀ p w g messages slot, P.bitsAt p w g messages slot <
      2 ^ ((claim.spec.blocks.map (·.reveal.length)).sum + 1)) ∧
    (∀ x ∈ P₀.provers, ∀ t,
      (Z x t).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash,
      ∀ held named C first proofs, ((C, first), proofs) ∈
          (Z x t).possibleRuns hash keys (held, named) →
        let instructions := proofs.filterMap fun (y, answer) =>
          y.getLeft?.map (·, answer)
        ((C, first), instructions) ∈ (P.boundEnforcingProver
          P₀.IsCorrectlyScored x.provers chosen .univ t).possibleRuns
            hash keys (held, named) ∧
        let steps := instructions.filterMap fun (instruction, answer) =>
          instruction.getLeft?.map (·, answer.map fun (a, _) => a.strings)
        ∀ i p slot bits answer,
          (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ number,
          steps[i]? =
            some (some (p, number), answer.map fun (a, _) => a.strings) ∧
          ∀ a ∈ answer, let ((strings, pairs), _) := a
            ∃ opening read, pairs = [([], opening)] ∧
            (decides (P.checkWithoutMessages C
              first.safeguardCommitment ⟨slot, read, opening⟩
              (p, keys.indexKey p, strings))).evaluate hash ∧
            (∀ r ∈ (named number)[slot]?,
              P.WellFormed (0 :: r.prompt) r.output →
                read = bits ∧ bits = r.bits) ∧
            ∀ r disclosed, (.inr (i, p, slot, r), some disclosed) ∈
                instructions → let ((_, pairs), _) := disclosed
              ∃ client, pairs = [(client, opening)] ∧
                slotNumber client = slot) ∧
    ∃ simulator : StatefulSimulator ..,
      (∀ state p number number',
        let S number := simulator.simulateProof state
          (.inl (.inl (some (p, number))))
        S number = S number') ∧
      ∀ x ∈ P₀.provers,
      let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ instances, (Z x t).Hides
        P.generateKeys simulator instances
        fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      (chosen.links = 0 → Hides (2 ^ 15) (1 / 2 ^ 146))
def Joint {last : ℕ} {claim : Fin (last + 1) → ProtocolClaim} (X : ∀ i, ExplicitProtocol (claim i)) (joint : Set (∀ i, (X i).iop.Secrets) → Set (JointProvers fun i => (X i).iop))
    (chosen : Fin (last + 1) → ChosenProofBound) : Prop :=
    let protocol i := X i
    let P i := (protocol i).iop
    ∃ simulator, ∀ secrets, ∀ J ∈ joint secrets,
      let index := allIndexers fun i => (P i).generateKeys
      let Z := (jointProver P (protocol · |>.IsValid) chosen J
        secrets).openingSlots id
          fun ⟨i, step⟩ more => ⟨i, step.disclosing more⟩
      (∀ hash, ∀ keys ∈ index.evaluate hash, ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i,
        (view.key i).commitment = (view.key 0).commitment ∧
        (P i).OpenedPass (session.secrets.val i) hash (keys i) (view.key i)
          (view.proofs.filterMap fun ((⟨j, step⟩, opened), answer) =>
            if h : j = i then some ((h ▸ step, opened), answer) else none)) ∧
      let N : ℕ := ∑ i, ((chosen i).links + 1)
      ∀ t : StepCount, Z.Hides index simulator t fun n _ =>
        if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

end Proofs.Family.Slots
