-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Running
import Proofs.Extra.JudgeCalls
import Proofs.Extra.JudgeServes
import Proofs.Extra.JudgeSound
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Binding and soundness for judge models, alone and beside a served model.** There are tensor extractors $\mathcal E$, $\mathcal E'$, $\mathcal F$ and $\mathcal F'$ (`TensorExtractor`) for which the following holds, apart from the last row.

- FlashProve binds and is sound on tensors with $\mathcal E$ and $\mathcal E'$ (`BindsAndIsSound`).
- For parameters of a judge model, $\mathcal F$ binds openings (`BindsOpenings`) for the commitment scheme of the model, and $\mathcal F'$ for that of the constraints, both with the binding error (`bindingErrorForAnyProtocol`).
Let $\varepsilon_8(n, k)$ be the error for several commitments (`errorForManyCommitments`) at $8$ commitments to constraints, $n$ hash queries and $k$ proofs. The following check is rarely fooled over many submissions (`RarelyFooledRepeatedly`) with error $\varepsilon_8(n, k)$.

- The commitments are two digests $D$ and $D'$.
- A submission consists of a proof $\sigma$ under any parameters of a judge model (`AnyProof`), with model class on tensors $s_\sigma$, a token sequence and a bit. The response says whether $\sigma$ certifies the bit for the token sequence under $D$ and $D'$ (`AnyProof.showsBit`).
- For a query log $Q$, a submission is wrong if the response is yes and the following fails. Some secrets of the IOP of $\sigma$ have the tensors $U = \mathcal F(D, Q)$ and $H = \mathcal F'(D', Q)$, and the token sequence with the bit is satisfied for $s_\sigma$, $U$ and $H$ in the relation of judge models (`judgeModelRelation`, `IndexedRelation.Holds`).
A second check is defined as follows.

- The commitments are four digests $C$, $C'$, $D$ and $D'$.
- A submission consists of a proof $\pi$ under any parameters of a served model, with model class $s$ and request to prove $r$, a proof $\sigma$ as above, with model class $t$, a request $q$ with a list $l$ of named safeguard bits, and a bit $\beta$.
- The first of two responses says whether $\pi$ names $C'$ and is accepted under $C$ (`AnyProof.accepted`).
- The second response says whether the following holds. The model class $s$ is judged by $t$ (`Spec.IsJudgedBy`), and $r$ is the encoding (`encode`) of $q$ with $l$. Under $D$ and $D'$, the proof $\sigma$ certifies $\beta$ for the input of the judge model on $q$ (`judgeText`).
- For a query log $Q$, a submission is wrong if both responses are yes and the following fails. The four extractors give tensors, those of the judge model from secrets as above. For what is read off them, $q$ is satisfied for $s$ in the relation of model classes (`specRelation`), with these safeguard bits: append $\beta$ to $l$, take the flag extension (`KL.Eval.JudgeModels.bits`) under the map that gives all names the bit $0$, and put it in reveal order.

This check is rarely fooled over many submissions with error $\varepsilon_8(n, 2k)$.
Fix parameters of a judge model, with model class on tensors $s$, and take their IOP $\Pi$ under the published separators (`SeparatedParameters.published`). There are functions $E$ and $E'$ of a digest and a query log, which return weights and a safeguard of $\Pi$ or nothing. They may depend on the parameters, and aren't related to $\mathcal F$ and $\mathcal F'$. The commitments to weights and to a safeguard are binding with $E$ and $E'$ (`BindsWith`, `fixedBindingError`), and a third check is rarely fooled over many submissions with the soundness error for many proofs (`soundnessErrorForMany`).

- The commitments are two digests $D$ and $D'$.
- A submission consists of a token sequence, safeguard bits, a proof for $\Pi$ and an opening. The response says whether the full request check passes (`HolographicProtocol.checkAll`) under $D$ and $D'$, for the judge request for the token sequence with these safeguard bits (`SpecOnTensors.judgeRequest`).
- For a query log $Q$, a submission is wrong if the response is yes, the token sequence has at least two tokens, the judge model can read it (`SpecOnTensors.Takes`), and the following fails. Both $E(D, Q)$ and $E'(D', Q)$ are secrets, and the token sequence with the lowest of the safeguard bits is satisfied for $s$ and their tensors in the relation of judge models. -/
theorem judgedRequestsAreSound :
    let T : Translator validityChecker.core := translator.core
    let J : Translator validityChecker.judge := translator.judge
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
    ∀ pp : SeparatedParameters validityChecker.judge J,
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
        soundnessErrorForMany := by
  with_reducible_and_instances exact @Proved.judgedRequestsAreSound

/-! **Completeness and zero knowledge for judge models.** Take the parameters of a batch prover of a judge model (`BatchProverParameters`), a set of secrets, and honest provers that the prover description specifies for this set (`KeyedIOP`). Their batch prover (`KeyedIOP.batchProver`), with the chosen proof bound and with the judged requests as the valid ones (`SpecOnTensors.IsJudged`), is a _specified batch prover of a judge model_. Keys are made by the indexer of the IOP (`HolographicProtocol.generateKeys`).
The following holds for all parameters and each specified batch prover.

- The provers have query-free sampling (`HonestProvers.DrawWithoutQueries`).
- The indexer makes at most $2^{54}$ hash queries, and the batch prover has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`).
- Take a hash function, the indexer's keys, and the view of any real execution of a session under these keys (`StatefulProver.Session.real`). For the secrets of the session and these keys, the disclosed proofs pass in it (`HolographicProtocol.DisclosedPass`). The proof strings that are published at the start pass their check under the two published commitments (`HolographicProtocol.checkPublished`).
There is a simulator for each choice of the parameters, such that any family of specified batch provers has zero knowledge (`StatefulProver.ZeroKnowledge`) for up to $2^{64}$ hash queries, with the following errors.

- Within $t$ proving steps (`StepCount`), the error is that with renewals (`renewalError`) plus $5 t^2 / 2^{183}$.
- If no chosen proof bound in the family has a link proof, the error is $2^{-146}$ within $2^{15}$ proving steps. -/
theorem judgesAreCompleteAndHide :
    let Parameters := BatchProverParameters validityChecker.judge
        translator.judge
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
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Proved.judgesAreCompleteAndHide

/-! **The executable verifier returns judge bits that proofs certify, and the flag bit.** Take separated parameters of a judge model (`SeparatedParameters`), a model class $s$ and a name. The entry point for judge bits (`runJudge`) takes $s$, the verifier description, a build number, whether to log, the name, and the following inputs.

- A digest $D$, and a proof-string tuple (`ProofStrings`), the _published proof strings_. Let $D'$ be its commitment to the safeguard.
- A list of batches. Each is a batch string with a list of _judge response lines_, and such a line consists of a number, safeguard bits, a client string and an opening.
- A list of requests, each with a number.

It refuses, or returns a list of _bit results_, each a bit or nothing, in the order of the requests. If it doesn't refuse, then the constraints of the model class of the separated parameters consist of a judge model with this name (`KL.Dsl.Spec.judging`), which is one of $s$. Below, the token sequence of a request means the input of this judge model on it (`judgeText`).
Let the bit result for a request be a bit. Then there are a batch string, safeguard bits, a client string and an opening with both of the following properties.

- If the judge model can read the token sequence (`SpecOnTensors.Takes`), they are those of a given batch and of one of its judge response lines with the number of the request.
- For each batch layout $p$, the following proof certifies the bit for the token sequence under $D$ and $D'$, with BLAKE2b (`AnyProof.showsBit`). It has the judge model's parameters under the published separators (`SeparatedParameters.published`), the judge request for the token sequence with these safeguard bits (`SpecOnTensors.judgeRequest`), $p$ with its published index key, and the opening. Its proof-string tuple consists of the published proof strings, in which the batch string, the client string and the two published commit keys for $p$ of the verifier description replace the given ones.
With any lists of batches and of requests in place of the given ones, the entry point doesn't refuse either. The bit result for each request is given by the first case that applies.

1. The token sequence has fewer than two tokens. The bit result is nothing.
2. The judge model can't read the token sequence. The bit result is $1$.
3. Some batch has a judge response line with the number of the request. Take the first such line, and replace the batch string and the client string in the published proof strings by those of this batch and line. Consider the full request check (`HolographicProtocol.checkAll`) under the published separators, for $D$, $D'$, the judge request for the token sequence with the line's safeguard bits, and the line's opening. If it passes on length variant $0$, no layout bytes and this proof-string tuple (`KeyedIOP.passes`), the bit result is the lowest of the line's safeguard bits.
4. The bit result is nothing.
Take separated parameters of a served model whose model class is judged (`Spec.IsJudgedBy`), a request with a list $l$ of safeguard bits that is valid for the served part and what is read off any tensors, and a bit $\beta$. Give the entry point for the flag bit (`runFlag`) the model class, the number that holds the safeguard bits in the encoding of the request (`encode`), and $\beta$. It returns what the flag extension of $l$ followed by $\beta$ appends (`KL.Eval.JudgeModels.bits`), under the map that gives all names the bit $0$. -/
theorem executableJudgeCallsAreRight :
    (∀ (judge : SeparatedParameters validityChecker.judge translator.judge)
      (s : Spec) name build logging D published batches requests,
      ∀ answers ∈ descriptionVerifier.verifyJudge s.toSpec judge.description
        build logging name D published batches requests,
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
      ∀ batches requests, descriptionVerifier.verifyJudge s.toSpec
          judge.description build logging name D published batches requests =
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
    ∀ (pp : SeparatedParameters validityChecker.core translator.core)
      t name judge, let s := pp.spec; s.IsJudgedBy t (name, judge) →
      ∀ W G r bit, specRelation.IsValid s.served (pp.onTensors.model W)
        (pp.onTensors.values G) r →
      let all := r.bits ++ [(name, bit)]
      KL.Eval.withOuterFlag s.toSpec ⊥ all = all ++
        (descriptionVerifier.combineBits s.toSpec
          (encode s.resolvedText r).bits bit).toList.map ("flag", ·) := by
  with_reducible_and_instances exact @Proved.executableJudgeCallsAreRight

end Statements
