-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProvePieces
import Statements.RequestPieces
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements
open KL

def Goal.piecesCoverTexts : Prop :=
  ∀ (first w : ℕ) (wide : 2 ≤ w) (r : Eval.Request),
    let pieces := requestPieces first w r
    (∀ l : List ℕ, l.length ≤ w ⌈/⌉ 4 →
      (l <:+: r.prompt → ∃ x ∈ pieces, l <:+: x.prompt) ∧
      (l <:+: r.reply → ∃ x ∈ pieces, l <:+: x.reply)) ∧
    (∀ (R : Eval.Run) added, w + 1 + added ≤ R.context →
      (∀ u ∈ first :: r.text, u < R.vocab) →
      ∀ x ∈ pieces, x.WellFormed R (some first) added) ∧
    ∀ k, cutRequest 
        first (w + 1) k r.prompt r.reply =
      pieces[k]?.map fun x =>
        (x.prompt, x.reply, x.seed, x.temperature)

end Statements
