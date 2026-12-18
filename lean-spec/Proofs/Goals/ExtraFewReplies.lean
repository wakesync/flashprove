-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Fixing
import Statements.Code.FlashProveInterpreter
import Statements.DecodingRules
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL

def Goal.acceptedOutputIsOneOfFew : Prop :=
    let T : Translator flashProveChecker := flashProveTranslator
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
        permissiveShare Λ L s Eval.noiseNumber

def Goal.soundChecksAcceptOneOfFew : Prop :=
  ∀ {Commitments Submission : Type}
    (check : Commitments → Submission → DeterministicAlgorithm Bool)
    (request : Submission → Eval.Request) (Λ : Set Eval.Run)
    (D : Eval.Scored) (standard : IsStandard D)
    (extract : Commitments → Trace → Option Eval.Run) (ε)
    (sound : RarelyFooledRepeatedly check (fun C Q x accepted =>
      accepted ∧ ¬ ∃ R ∈ extract C Q, R ∈ Λ ∧
        (request x).WellFormed R none 0 ∧ D.IsMet R (request x)) ε) (L s : ℕ)
    (n n' k : ℕ) (committer : Bounded n (Commitments × List ℕ ×
      ((seed : ℕ) →
        {a : AdaptiveAdversary Submission Bool // a.Bound n' k}))),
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
      ε (n + n') k + permissiveShare Λ L s Eval.noiseNumber

end Statements
