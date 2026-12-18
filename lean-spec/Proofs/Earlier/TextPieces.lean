-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import KL.EntryMore
import Proofs.Earlier.HonestService
import Proofs.Earlier.VerifierDescription
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The pieces of a text.** Take a token $t$ with which each piece is to begin, a _width_ $w \ge 2$, the tokens of a prompt, and an output. Let $x$ be the prompt's tokens, without the first if this is $t$. Let $z$ be $x$ followed by the output, or by the token $0$ if the output is empty.
Let $b = \max(|z| - w, 0)$. There is one _piece_ for each multiple $a$ of $\lfloor 3w / 4 \rfloor$ below $b$, and a last one for $a = b$. Its _part_ consists of the $w$ tokens of $z$ from position $a$ on, counted from $0$, or of all of $z$ if $|z| < w$.
A piece is a client request (`ClientRequest`) of temperature $0$ and nonce $0$. Its seed is $2^{256} - 1$ if there are several pieces, and otherwise $0$. If the part lies wholly in $x$, the piece's prompt has $t$ and then the part without its last token, and its output is the token $0$. Otherwise its prompt has $t$ and then the part's tokens from $x$, and its output is the rest of the part. -/
def piecesOf (first : Token) (w : ℕ) (tokens output : List Token) :
    List ClientRequest :=
  let x := if tokens.head? = some first then tokens.tail else tokens
  let z := x ++ if output = [] then [0] else output
  let b := z.length - w
  ((List.range b).filter (3 * w / 4 ∣ ·) ++ [b]).map fun a =>
    let part := (z.drop a).take w
    let seed := List.replicate 8 (if 0 < b then 2 ^ 32 - 1 else 0)
    let k := min (x.length - a) (w - 1)
    { prompt := seed ++ 0 :: first :: part.take k
      output := if x.length ≤ a + k then part.drop k else [0]
      nonce := 0 }

end Statements
