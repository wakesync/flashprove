-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.RequestPieces
import Proofs.Extra.Pieces
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements
open KL

/-! **Request segments cover the prompt and the output.** Take the request segments (`requestPieces`) for a token $t$, a segment width $w \ge 2$ and a request. Any $\lceil w / 4 \rceil$ or fewer consecutive tokens of the prompt are consecutive tokens of the prompt of some request segment. Likewise, such tokens of the output are consecutive tokens of the output of some request segment.
Take a number $n$ of added tokens, and a model behavior (`KL.Eval.Run`) with a context length of at least $w + 1 + n$. Let $t$ and all tokens of the request be below $\text{vocab}$. Then every request segment is well formed for the start token $t$ (`KL.Eval.Request.WellFormed`).
On $t$, the length $w + 1$, a number $k$, the prompt and the output, the executable function that cuts out a request segment (`cutRequest`) returns prompt, output, seed and temperature of request segment $k$, counted from $0$, or nothing if there is no such segment. -/
theorem piecesCoverTexts (first w : ℕ) (wide : 2 ≤ w) (r : Eval.Request) :
    let pieces := requestPieces first w r
    (∀ l : List ℕ, l.length ≤ w ⌈/⌉ 4 →
      (l <:+: r.prompt → ∃ x ∈ pieces, l <:+: x.prompt) ∧
      (l <:+: r.reply → ∃ x ∈ pieces, l <:+: x.reply)) ∧
    (∀ (R : Eval.Run) added, w + 1 + added ≤ R.context →
      (∀ u ∈ first :: r.text, u < R.vocab) →
      ∀ x ∈ pieces, x.WellFormed R (some first) added) ∧
    ∀ k, descriptionVerifier.cutRequest (K := validityChecker)
        first (w + 1) k r.prompt r.reply =
      pieces[k]?.map fun x =>
        (x.prompt, x.reply, x.seed, x.temperature) := by
  with_reducible_and_instances exact @Proved.piecesCoverTexts first w wide r

end Statements
