-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.SoundOnRequests
import Proofs.Earlier.Service
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Submissions.** A _submission_ is an output with a list of at most $42$ prompts. This is the number of scores, so one proof can be tried at each score. -/
structure Submission where
  prompts : List (List Token)
  few : prompts.length ≤ 42
  output : List Token

/-! **The accepted prompts.** The _accepted prompts_ of a submission (`Submission`) with a proof, under a commitment, are those of its prompts with which the compiled verifier (`HolographicProtocol.verify`) accepts its output and the proof. -/
def HolographicProtocol.acceptedPrompts (P : HolographicProtocol)
    (commitment : Commitment) (r : Submission) (proof : P.Proof) :
    DeterministicAlgorithm (List (List Token)) :=
  r.prompts.filterM fun x => P.verify commitment x r.output proof

/-! **Soundness on texts over many proofs.** Let an extractor $\mathcal E$ map a commitment and a query log to weights or to nothing. A protocol $\Pi$ (`HolographicProtocol`) is _sound over many proofs with_ $\mathcal E$ and error $\varepsilon$ if the following holds. It speaks of the client's check of the texts alone, which is part of each check of a request (`requestInTwoChecks`).
Let $\mathcal C$ be a committer that makes at most $n$ hash queries and returns a commitment $C$ and a state. Let $\mathcal A$ be an adaptive adversary (`AdaptiveAdversary`) that gets this state, makes at most $n'$ hash queries and sends at most $k$ submissions (`Submission`) with proofs.
First $\mathcal C$ runs, with query log $Q$. Then $\mathcal A$ runs, and the reply to each proof is its accepted prompts under $C$.
With probability at most $\varepsilon(n + n', k)$, some submission with output $y$ has an accepted prompt $x$, and $\mathcal E(C, Q)$ is not weights for which $y$ is valid with $x$ (`Parameters.ValidOutput`). -/
def SoundForManyWith (P : HolographicProtocol)
    (extractor : Commitment → Trace → Option P.Weights)
    (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n n' k : ℕ) (State : Type)
    (committer : RandomizedAlgorithm (Commitment × State))
    (adversary : State →
      AdaptiveAdversary (Submission × P.Proof) (List (List Token))),
    committer.QueryBound n → (∀ state, (adversary state).Bound n' k) →
    Prob (do
        let ((commitment, state), trace) ← committer.withTrace
        let run ← (adversary state).run fun (r, proof) =>
          P.acceptedPrompts commitment r proof
        pure (extractor commitment trace, run))
      {(extracted, run) | ∃ r proof prompts,
        ((r, proof), prompts) ∈ run ∧ ∃ x ∈ prompts,
          ¬ ∃ w ∈ extracted, P.ValidOutput w x r.output}
      ≤ ε (n + n') k

/-! **Requests that hold at a batch layout.** A request _holds_ at a batch layout for weights and a safeguard if the batch layout allows its score and temperature, its output is valid at its score, and its bits are the safeguard's (`HolographicProtocol`). -/
def HolographicProtocol.Holds (P : HolographicProtocol)
    (p : P.BatchLayout) (w : P.Weights) (g : P.Safeguard)
    (r : ProofRequest) : Prop :=
  let x := r.score :: r.prompt
  P.Allows p x ∧ P.ValidOutput w x r.output ∧
    r.bits = P.bits p w g x r.output

/-! **The two checks of a proof.** A proof is checked under commitments $C$ and $C'$ with a submission and, apart, with a request by slot. The results are the accepted prompts (`HolographicProtocol.acceptedPrompts`), which are left out unless the proof names $C'$, and whether the bits _pass_ the check without texts (`HolographicProtocol.checkWithoutMessages`). -/
def HolographicProtocol.bothChecks (P : HolographicProtocol)
    (C C' : Commitment) (r : Submission) (proof : P.Proof)
    (b : SlotRequest) :
    DeterministicAlgorithm (List (List Token) × Bool) := do
  let prompts ← P.acceptedPrompts C r proof
  pure (if proof.2.2.safeguardCommitment = C' then prompts else [],
    ← decides (P.checkWithoutMessages C C' b proof))

/-! **Soundness on requests.** Let $\Pi$ be a protocol (`HolographicProtocol`). Let extractors $\mathcal E$ and $\mathcal E'$ map a commitment and a query log to weights and to a safeguard, or to nothing. Unless another condition is stated, a prompt, an output and bits are _right_ for a batch layout, weights and a safeguard if the output is valid and the bits are the safeguard's. $\Pi$ is _sound on requests with_ these extractors and error $\varepsilon$ if the following holds.
Let $\mathcal C$ be a committer that makes at most $n$ hash queries and returns two commitments $C$ and $C'$ and a state. Let $\mathcal A$ be an adaptive adversary (`AdaptiveAdversary`) that gets this state, makes at most $n'$ hash queries and sends at most $k$ submissions (`Submission`), each with a proof and a request by slot (`SlotRequest`).
First $\mathcal C$ runs, with query log $Q$. Then $\mathcal A$ runs, and the reply to a proof is the results of its two checks under $C$ and $C'$ (`HolographicProtocol.bothChecks`).
With probability at most $\varepsilon(n + n', k)$, some proof has an accepted prompt $x$ and bits that pass at its client's slot (`slotNumber`), and $x$, the submission's output and these bits aren't right for the proof's batch layout, $\mathcal E(C, Q)$ and $\mathcal E'(C', Q)$. This covers each request that passes all checks in one (`requestInTwoChecks`). Neither of the two checks tests that score and temperature are allowed. Bits at a slot where no client's check passes are the adversary's choice. -/
def SoundOnRequests (P : HolographicProtocol)
    (extractor : Commitment → Trace → Option P.Weights)
    (extractor' : Commitment → Trace → Option P.Safeguard)
    (ε : (queries proofs : ℕ) → ℝ≥0∞)
    (Right : P.BatchLayout → P.Weights → P.Safeguard →
        (prompt output : List Token) → (bits : ℕ) → Prop :=
      fun p w g x y v => P.ValidOutput w x y ∧ v = P.bits p w g x y) :
    Prop :=
  ∀ (n n' k : ℕ) (State : Type)
    (committer :
      RandomizedAlgorithm ((Commitment × Commitment) × State))
    (adversary : State → AdaptiveAdversary
      (Submission × P.Proof × SlotRequest) (List (List Token) × Bool)),
    committer.QueryBound n → (∀ state, (adversary state).Bound n' k) →
    Prob (do
        let (((C, C'), state), trace) ← committer.withTrace
        let run ← (adversary state).run fun (r, proof, b) =>
          P.bothChecks C C' r proof b
        pure (extractor C trace, extractor' C' trace, run))
      {(extracted, extracted', run) | ∃ r proof b prompts,
        ((r, proof, b), prompts, true) ∈ run ∧
        b.slot = slotNumber proof.2.2.slotString ∧ ∃ x ∈ prompts,
          ¬ ∃ w ∈ extracted, ∃ g ∈ extracted',
            Right proof.1 w g x r.output b.bits}
      ≤ ε (n + n') k

end Statements
