-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.DecodingRules
import Statements.Groups
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL
open KL.Eval (Score Scored)

/-! **The request of a client record.** The _request of a client record_ (`sampleOf`) at a score has the client record's prompt, output and temperature. Its seed is the number whose digits in base $256$, the lowest first, are the first $32$ bytes of the client record's seed. -/
def recordRequest (r : KL.Final.Line) (score : Score) : Eval.Request :=
  ⟨r.prompt, r.reply,
    Nat.ofDigits 256 ((r.seed.toList.take 32).map (·.toNat)),
    r.temperature, score⟩

/-! **Client records that witness a met score.** Take a decoding rule, a model behavior and a score. A client record _witnesses the met score_ if the following holds for its request at this score (`recordRequest`).

- The client record's three numbers are the score parameters of this score (`numbersOfScore`).
- The prompt isn't empty, and all tokens are below the vocabulary size of the model behavior.
- The decoding rule permits the request, and the score is met (`KL.Eval.Scored.Permits`, `KL.Eval.Scored.IsMet`). -/
def ShowsMetScore (D : Scored) (R : Eval.Run) (r : KL.Final.Line)
    (score : Score) : Prop :=
  let q := recordRequest r score
  r.score = some (numbersOfScore score r.reply.length) ∧
    (r.prompt ≠ [] ∧ ∀ u ∈ q.text, u < R.vocab) ∧ D.Permits q ∧ D.IsMet R q

/-! **The logit gaps of a client record.** The _logit gaps of a client record_ are those of its request (`KL.Eval.Run.gap`), one for each token of its output. They don't depend on the score. -/
def gapsOf (R : Eval.Run) (r : KL.Final.Line) : List ℤ :=
  (List.range r.reply.length).map
    (R.gap (recordRequest r ⟨none, none, false⟩))

/-! **Capped-gap loss.** The _capped-gap loss_ of a client record is the sum of $\min(g, 2816)$ over its logit gaps $g$. For a list $S$ of client records, $L(S)$ is the sum of their capped-gap losses. -/
def lossOf (R : Eval.Run) (S : List KL.Final.Line) : ℤ :=
  ((S.flatMap (gapsOf R)).map (min · 2816)).sum

end Statements
