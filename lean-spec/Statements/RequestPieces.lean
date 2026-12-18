-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalConstraints
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements
open KL

/-! **The segments of a request.** Take a token $t$ with which each request segment is to begin, a _segment width_ $w \ge 2$, and a request (`KL.Eval.Request`). Let $x$ be the prompt, without its first token if this is $t$. Let $z$ be $x$ followed by the output, or by the token $0$ if the output is empty.
Let $b = \max(|z| - w, 0)$. There is one _request segment_ for each multiple $a$ of $\lfloor 3w / 4 \rfloor$ below $b$, and a last one for $a = b$. Its _segment window_ consists of the $w$ tokens of $z$ from position $a$ on, counted from $0$, or of all of $z$ if $|z| < w$.
A request segment is a request with temperature $0$ and the score of the given request. Its seed is $2^{256} - 1$ if there are several request segments, and otherwise $0$. If the segment window lies wholly in $x$, the request segment's prompt has $t$ and then the segment window without its last token, and its output is the token $0$. Otherwise its prompt has $t$ and then the tokens of the segment window that lie in $x$, and its output is the rest of the segment window. -/
def requestPieces (first w : ℕ) (r : Eval.Request) : List Eval.Request :=
  let x := if r.prompt.head? = some first then r.prompt.tail else r.prompt
  let z := x ++ if r.reply = [] then [0] else r.reply
  let b := z.length - w
  let starts := (List.range b).filter (3 * w / 4 ∣ ·) ++ [b]
  let piece (a : ℕ) : Eval.Request :=
    let part := (z.drop a).take w
    let k := min (x.length - a) (w - 1)
    { r with
      prompt := first :: part.take k
      reply := if x.length ≤ a + k then part.drop k else [0]
      seed := if 0 < b then 2 ^ 256 - 1 else 0
      temperature := 0 }
  starts.map piece

end Statements
