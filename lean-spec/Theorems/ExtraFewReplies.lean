-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.DecodingRules
import Proofs.Further.FewReplies
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL

/-! **At temperature 256 and sum levels 4 to 64, an accepted output is one of few, apart from permissive seeds.** There are tensor extractors $\mathcal E$ and $\mathcal E'$ with which FlashProve binds and is sound on tensors (`BindsAndIsSound`), and for which the following is true of each set $\Lambda$ of model behaviors (`KL.Eval.Run`) and all numbers $L$ and $s$.
Let a committer make at most $n$ hash queries, and return a digest $C$ for the model, a model class, a prompt, and an adaptive adversary for each seed. Each adversary makes at most $n'$ queries and sends at most $k$ proofs under any parameters (`AnyProof`). First the committer is executed, with query log $Q$. Then a seed below $2^{256}$ is drawn uniformly. Then the adversary for this seed is executed, and learns which proofs are accepted under $C$ (`AnyProof.accepted`).
Call a proof _in scope_ if the following holds.

- Its parameters have the committer's model class.
- If $\mathcal E(C, Q)$ are the tensors of weights of their IOP, then the model behavior that is read off them (`SpecOnTensors.text`) lies in $\Lambda$.
- It has an underlying request (`ProofRequest.Carries`) with the committer's prompt, the drawn seed, temperature $256$, at most $L$ tokens in prompt and output together, and a sum level $a \in \{4, 8, 16, 32, 64\}$.
The event is that some proof in scope is accepted for which at least one of the following fails.

- The tensors $\mathcal E(C, Q)$ exist and are a member of the served part of the model class (`SpecOnTensors.IsValid`).
- For their model behavior and the prompt, the output, of $m$ tokens, is low-gap at score level $a$ under the seed's noise numbers (`closeReplies`, `KL.Eval.noiseNumber`).
- Fewer than $2^s B(m, a)$ outputs of $m$ tokens are low-gap in this sense (`replyBound`).
The event has probability at most the error for any verifier description (`errorForAnyProtocol`) at $n + n'$ queries and $k$ proofs, plus the worst-case fraction of permissive seeds for $\Lambda$, $L$, $s$ and the noise numbers (`permissiveShare`). -/
theorem acceptedOutputIsOneOfFew :
    let T : Translator validityChecker.core := translator.core
    ∃ E E' : TensorExtractor, BindsAndIsSound T E E' ∧
    ∀ (Λ : Set Eval.Run) (L s : ℕ)
      (n n' k : ℕ) (committer : Bounded n (Commitment × Spec × List ℕ ×
        ((seed : ℕ) →
          {a : AdaptiveAdversary (AnyProof T) Bool // a.Bound n' k}))),
    Prob (do
        let ((C, spec, prompt, adversary), Q) ← committer.val.withTrace
        let seed ← RandomizedAlgorithm.sample (2 ^ 256 - 1)
          fun draw => .done draw.val
        let run ← (adversary seed).val.run (·.accepted C)
        let S := spec.onTensors T.read
        pure (∃ π, (π, true) ∈ run ∧ let pp := π.parameters
          (pp.spec = spec ∧ ∀ w, let W := pp.translated.weights w
            W ∈ E C Q → S.run W ∈ Λ) ∧
          ∃ r, π.request.Carries r ∧
          (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧
            r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧
            ¬ ∃ W ∈ E C Q, S.IsModel W ∧ let m := r.reply.length
              let close :=
                closeReplies (S.run W) (Eval.noiseNumber seed) prompt m a
              r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      {won | won} ≤ errorForAnyProtocol (n + n') k +
        permissiveShare Λ L s Eval.noiseNumber := by
  with_reducible_and_instances exact @Proved.acceptedOutputIsOneOfFew

/-! **A check that is rarely fooled on scores accepts one of few outputs, apart from permissive seeds.** Take the following.

- A check of submissions under commitments, and a request for each submission.
- A set $\Lambda$ of model behaviors (`KL.Eval.Run`) and a standard decoding rule (`IsStandard`).
- A map that extracts at most one model behavior from commitments and a query log.

Call an accepted submission wrong unless a model behavior in $\Lambda$ is extracted, for which its request is well formed without start token and added tokens (`KL.Eval.Request.WellFormed`) and meets its score (`KL.Eval.Scored.IsMet`). Let the check be rarely fooled over many submissions with error $\varepsilon$ (`RarelyFooledRepeatedly`), and fix numbers $L$ and $s$.
Let a committer make at most $n$ hash queries, and return commitments, a prompt, and an adaptive adversary for each seed. Each adversary makes at most $n'$ queries and sends at most $k$ submissions. First the committer is executed. Then a seed below $2^{256}$ is drawn uniformly. Then the adversary for this seed is executed, and learns which submissions are accepted.
Call a request _in scope_ if it has the committer's prompt, the drawn seed, temperature $256$, at most $L$ tokens in prompt and output together, and a sum level $a \in \{4, 8, 16, 32, 64\}$. The event is that a submission with a request in scope is accepted, and no model behavior is extracted with both of the following properties.

- The output, of $m$ tokens, is low-gap at score level $a$ under the seed's noise numbers (`closeReplies`, `KL.Eval.noiseNumber`).
- Fewer than $2^s B(m, a)$ outputs of $m$ tokens are low-gap in this sense (`replyBound`).
The event has probability at most $\varepsilon(n + n', k)$ plus the worst-case fraction of permissive seeds for $\Lambda$, $L$, $s$ and the noise numbers (`permissiveShare`). -/
theorem soundChecksAcceptOneOfFew {Commitments Submission : Type}
    (check : Commitments → Submission → DeterministicAlgorithm Bool)
    (request : Submission → Eval.Request) (Λ : Set Eval.Run)
    (D : Eval.Scored) (standard : IsStandard D)
    (extract : Commitments → Trace → Option Eval.Run) (ε)
    (sound : RarelyFooledRepeatedly check (fun C Q x accepted =>
      accepted ∧ ¬ ∃ R ∈ extract C Q, R ∈ Λ ∧
        (request x).WellFormed R none 0 ∧ D.IsMet R (request x)) ε) (L s : ℕ)
    (n n' k : ℕ) (committer : Bounded n (Commitments × List ℕ ×
      ((seed : ℕ) →
        {a : AdaptiveAdversary Submission Bool // a.Bound n' k}))) :
    Prob (do
        let ((C, prompt, adversary), Q) ← committer.val.withTrace
        let seed ← RandomizedAlgorithm.sample (2 ^ 256 - 1)
          fun draw => .done draw.val
        let run ← (adversary seed).val.run (check C)
        pure (∃ x, (x, true) ∈ run ∧ let r := request x
          (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧
            r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧
            ¬ ∃ R ∈ extract C Q, let m := r.reply.length
              let close := closeReplies R (Eval.noiseNumber seed) prompt m a
              r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      {won | won} ≤
      ε (n + n') k + permissiveShare Λ L s Eval.noiseNumber := by
  with_reducible_and_instances exact @Proved.soundChecksAcceptOneOfFew Commitments Submission check request Λ D standard extract ε sound L s n n' k committer

end Statements
