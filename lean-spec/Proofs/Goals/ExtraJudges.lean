-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Fixing
import Statements.Code.FlashProveJudges
import Statements.Code.FlashProveSpecTools
import Statements.Code.JudgeRelation
import Statements.Running
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
import Proofs.Earlier.TextPieces
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.judgedRequestsAreSound : Prop :=
    let T : Translator flashProveChecker := flashProveTranslator
    let J : Translator judgeModelChecker := judgeModelTranslator
    (∃ E E' F F' : TensorExtractor,
      (let ε := bindingErrorForAnyProtocol
      BindsAndIsSound T E E' ∧
      BindsOpenings J F (·.iop.weights) (ofSafeguard := false)
        (·.translated.weights) ε ∧
      BindsOpenings J F' (·.iop.safeguard) (ofSafeguard := true)
        (·.translated.safeguard) ε) ∧
      let OfSecrets (σ : AnyProof J) U H := let I := σ.parameters.translated
        U ∈ Set.range I.weights ∧ H ∈ Set.range I.safeguard
      RarelyFooledRepeatedly
        (fun (D, D') ((σ : AnyProof J), text, bit) =>
          σ.showsBit D D' text bit)
        (fun (D, D') Q (σ, x) accepted => let s := σ.parameters.onTensors
          accepted ∧ ¬ ∃ U ∈ F D Q, ∃ H ∈ F' D' Q,
            OfSecrets σ U H ∧ judgeModelRelation.Holds s U H x)
        (errorForManyCommitments 8) ∧
      RarelyFooledRepeatedly
        (fun ((C, C'), D, D')
            ((π : AnyProof T), (σ : AnyProof J), (request : Request), bit) =>
          let ⟨pp, r, (_, _, strings), _⟩ := π
          let s := pp.spec
          do pure (strings.safeguardCommitment = C' && (← π.accepted C),
            ← σ.parameters.spec.judging.elim (pure false) fun (name, judge) =>
              do
              pure (s.IsJudgedBy σ.parameters.spec (name, judge) &&
                r = encode s.resolvedText request &&
                (← σ.showsBit D D' (judgeText s judge request.toRequest) bit))))
        (fun ((C, C'), D, D') Q (π, σ, request, bit) replies =>
          let (s, t) := (π.parameters.spec, σ.parameters.spec)
          replies = (true, true) ∧ ¬ ∃ name judge, (name, judge) ∈ t.judging ∧
            ∃ W ∈ E C Q, ∃ G ∈ E' C' Q, ∃ U ∈ F D Q, ∃ H ∈ F' D' Q,
              OfSecrets σ U H ∧ specRelation.Holds s
                (T.read.model s.resolvedText W)
                { set := T.read.constraints s.resolvedText G
                  judges := [(J.read.model t.resolvedText U,
                    J.read.judge t.toSpec H)] }
                { request with bits := (KL.Eval.inOrder s.toSpec
                  (KL.Eval.withOuterFlag s.toSpec ⊥
                    (request.bits ++ [(name, bit)]))) })
        (fun n k => errorForManyCommitments 8 n (2 * k))) ∧
    ∀ pp : SeparatedParameters judgeModelChecker J,
      let (s, I) := (pp.onTensors, pp.published.translated)
      ∃ (E : Commitment → Trace → Option I.iop.Weights)
        (E' : Commitment → Trace → Option I.iop.Safeguard),
      BindsWith I.iop.commit E fixedBindingError ∧
      BindsWith I.iop.commitSafeguard E' fixedBindingError ∧
      RarelyFooledRepeatedly
        (fun (D, D') (text, bits, proof, opening) => decides
          (I.iop.checkAll D D' (s.judgeRequest text bits) proof opening))
        (fun (D, D') Q (text, bits, _) (passes : Bool) =>
          passes ∧ 2 ≤ text.length ∧ s.Takes text ∧
          ¬ ∃ w ∈ E D Q, ∃ g ∈ E' D' Q, judgeModelRelation.Holds s
            (I.weights w) (I.safeguard g) (text, bits.testBit 0))
        soundnessErrorForMany

def Goal.judgesAreCompleteAndHide : Prop :=
    let Parameters := BatchProverParameters judgeModelChecker
        judgeModelTranslator
    let index (pp : Parameters) := pp.iop.generateKeys
    let Z (pp : Parameters) H :=
      pp.translated.batchProver pp.onTensors.IsJudged H pp.chosen
    let Specified (pp : Parameters) H secrets := ∃ join,
      ⟨H, join⟩ ∈ pp.translated.provers pp.proverDescription secrets
    (∀ pp H secrets, Specified pp H secrets → H.DrawWithoutQueries ∧
      (index pp).toRandomized.QueryBound (2 ^ 54) ∧
      (Z pp H secrets).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ (index pp).evaluate hash,
      ∀ n k (session : (Z pp H secrets).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
        pp.iop.DisclosedPass session.secrets.val hash keys.commitKeys
          keys.indexKey view ∧
        (pp.iop.checkPublished
          (view.key.commitment, view.key.strings.safeguardCommitment)
          view.key.strings).evaluate hash = true) ∧
    ∃ simulator : ∀ pp : Parameters, StatefulSimulator pp.iop.Keys
        Publication (DisclosedStep pp.iop) StepAnswer,
      ∀ (ι : Type) (pp : ι → Parameters) (H secrets : ∀ _, _),
      (∀ i, Specified (pp i) (H i) (secrets i)) →
      let Hides (steps : ℕ) (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge
        (index <| pp ·) (fun i => Z (pp i) (H i) (secrets i))
        (simulator <| pp ·) (fun _ => steps)
        fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146))

def Goal.executableJudgeCallsAreRight : Prop :=
    (∀ (judge : SeparatedParameters judgeModelChecker judgeModelTranslator)
      (s : Spec) name build logging D published batches requests,
      ∀ answers ∈ runJudge s.toSpec judge.description build logging
        name D published batches requests,
      ∃ J, judge.spec.judging = some (name, J) ∧ (name, J) ∈ s.judges ∧
      let D' := published.safeguardCommitment
      let textOf := judgeText s J
      let I := judge.published.translated
      (∀ number r bit, ((number, r), some bit) ∈ requests.zip answers →
        ∃ batch bits slotString opening,
          (¬ judge.onTensors.Takes (textOf r) ∨ ∃ lines,
              (batch, lines) ∈ batches ∧
            (number, bits, slotString, opening) ∈ lines) ∧
          ∀ p, (AnyProof.showsBit ⟨judge.published,
            judge.onTensors.judgeRequest (textOf r) bits,
            (p, I.key p, { published with
              batch, slotString
              weights.key := I.commitKey p (ofSafeguard := false)
              safeguard.key := I.commitKey p (ofSafeguard := true) }), opening⟩
            D D' (textOf r) bit).evaluate blake2bHash = true) ∧
      ∀ batches requests, runJudge s.toSpec judge.description build
          logging name D published batches requests =
        some (requests.map fun (number, r) =>
          if (textOf r).length < 2 then none else
          if ¬ judge.onTensors.Takes (textOf r) then some true else do
            let (batch, bits, slotString, opening) ← batches.findSome?
              fun (batch, lines) => (lines.lookup number).map (batch, ·)
            guard (I.passes 0 none { published with batch, slotString }
              (I.iop.checkAll D D' (judge.onTensors.judgeRequest (textOf r)
                  bits) ·
                opening))
            pure (bits.testBit 0))) ∧
    ∀ (pp : SeparatedParameters flashProveChecker flashProveTranslator)
      t name judge, let s := pp.spec; s.IsJudgedBy t (name, judge) →
      ∀ W G r bit, specRelation.IsValid s.served (pp.onTensors.model W)
        (pp.onTensors.values G) r →
      let all := r.bits ++ [(name, bit)]
      KL.Eval.withOuterFlag s.toSpec ⊥ all = all ++ (runFlag s.toSpec
        (encode s.resolvedText r).bits bit).toList.map ("flag", ·)

end Statements
