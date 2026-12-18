-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Notion
import Statements.SoundOnRequests
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Checks rarely fooled over many submissions.** Let a check be given, which responds to submissions under commitments, and a condition that says which submissions with responses are _wrong_ for the commitments and a query log. The check is _rarely fooled over many submissions_ with error $\varepsilon$ if the following holds.
Let a committer make at most $n$ hash queries, and return commitments and an adaptive adversary (`AdaptiveAdversary`), which makes at most $n'$ queries and sends at most $k$ submissions.
The committer runs, with query log $Q$, and then the adversary, with the check's responses. With probability at most $\varepsilon(n + n', k)$, some submission with its response is wrong for the commitments and $Q$. -/
def RarelyFooledRepeatedly {Commitments Message Reply : Type}
    (check : Commitments → Message → DeterministicAlgorithm Reply)
    (Wrong : Commitments → Trace → Message → Reply → Prop)
    (ε : (queries messages : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (n n' k : ℕ) (committer : Bounded n (Commitments ×
      {a : AdaptiveAdversary Message Reply // a.Bound n' k})),
    Prob (do
        let ((C, adversary), Q) ← committer.val.withTrace
        let run ← adversary.val.run (check C)
        pure (∃ x ∈ run, let (sent, reply) := x; Wrong C Q sent reply))
      {won | won} ≤ ε (n + n') k

end Statements
