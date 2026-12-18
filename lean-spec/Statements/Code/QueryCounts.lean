-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.VerifierDescription
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The cost of a script.** The _cost_ of a script (`scheduleOf`) is a sum over its moves. A toss of $s$ coins after $w$ bits of work (`Verifier`) costs $2^{w + 9} + s + 4$, an oracle of $n$ symbols $41 n + 2$, a query $1$, and any other move $0$. Informally, this counts the prover's hash queries. -/
def scriptCost (script : List KL.Move) : ℕ :=
  (script.map fun
    | .draw w strings _ _ => 2 ^ (w + 9) + strings.sum + 4
    | .commit _ n _ => 41 * n + 2
    | .query .. => 1
    | _ => 0).sum

/-! **The query bound of a length variant.** Take a length variant of a verifier description. For each secret (`formatOf`), add $41$ times the numbers of symbols of the word and the copy, the costs of both attempts at the commit proof, and $64$. Let $a$ and $a'$ be these sums for the weights and the safeguard.
Let $s$ be the number of strings in the random string, $m$ the number of slots, and $c$ and $c'$ the costs of the two attempts at a batch (`parametersOf`).
The _query bound_ is $2^{48}$ if $c + 1 \le 2^{48}$ and $a + a' + 2 s + 37 m + c + c' + 9 \le 2^{50}$, and otherwise $2^{51}$. -/
def queryBound (T : KL.Klv.Papers) : ℕ :=
  let a (H : KL.Klv.Half) :=
    41 * (H.code.n + (H.longer.getD H.code).n) +
      scriptCost H.ties.1.moves +
      scriptCost (H.ties.2.getD H.ties.1).moves + 64
  let s := (T.index.labels.map (·.2)).sum
  let c := scriptCost T.moves.1
  let c' := scriptCost (T.moves.2.getD T.moves.1)
  if c + 1 ≤ 2 ^ 48 ∧ a T.model + a T.guard + s + 37 * T.slots +
      c + c' + s + 9 ≤ 2 ^ 50
  then 2 ^ 48 else 2 ^ 51

end Statements
