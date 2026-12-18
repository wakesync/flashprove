-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Parameters
import Statements.Placements
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The arrays of a client.** Let $r$ be the decoded request (`DecodedRequest`) of the client of a slot, and let the slot be at place $j$ of its track (`BatchShape`). The client has arrays $0$ to $8$ of integers, and any further ones are $0$. In an index $(a, u)$, a missing number counts as $0$, and $a$ stands for position $t = \max(a - 32 j, 0)$ of the text. A _mark_ is $1$ at the stated indices and $0$ elsewhere.
Array $0$ marks the slot, or slot $0$ if the slot serves no client. Array $1$ is $-1$ everywhere if the slot serves no client, or the text has no room in the rest of the track. Apart from this, every entry at a non-empty index with $a < 32 j$ is $0$.
Otherwise, arrays $1$ and $2$ are the bounds $G$ and $K$ of the score (`scoreNumbers`).
Arrays $3$ and $4$ are the tokens at $t$ and $t + 1$, or $0$. Array $5$ marks the positions before each token of the output. Array $6$ marks the position before the last token, if the score bounds the gap there.
Array $7$ marks the last position of the question, which follows the text. The mark is $3$ if the length variant marks pieces of long texts and the seed is $2^{256} - 1$.
At the positions that array $5$ marks, and for each token $u$, array $8$ is the noise of $u$ less the noise of the next token $b$ (`noiseAt`), plus $1$ if $u < b$. Elsewhere it is $0$. -/
def BatchShape.clientArray (B : BatchShape) (marked : Bool) (slot : ℕ)
    (r : DecodedRequest) (k : ℕ) (index : List ℕ) : ℤ :=
  let offset := 32 * (slot % B.track)
  let t := index.headD 0 - offset
  let u := index.getD 1 0
  let mark (condition : Prop) : ℤ := if condition then 1 else 0
  let length := r.text.length
  if k = 0 then
    mark (index.headD 0 = if slot < B.usableSlots then slot else 0)
  else if k = 1 ∧ ¬ (slot < B.usableSlots ∧
    length ≤ B.longestIn (B.positions - offset)) then -1
  else if index ≠ [] ∧ index.headD 0 < offset then 0
  else
    let (G, K, β) := scoreNumbers r.score (length - r.promptLength)
    let judged := r.promptLength - 1 ≤ t ∧ t < length - 1
    let next := r.text.getD (t + 1) 0
    match k with
    | 1 => G
    | 2 => K
    | 3 => (r.text.getD t 0 : ℕ)
    | 4 => (next : ℕ)
    | 5 => mark judged
    | 6 => mark (t = length - 2 ∧ β = 1)
    | 7 => mark (t = length + B.question - 1) *
        if marked ∧ r.seed = 2 ^ 256 - 1 then 3 else 1
    | 8 => mark (judged ∧ u < B.tokens) *
        ((noiseAt r.seed r.temperature t u : ℤ) -
          noiseAt r.seed r.temperature t next + mark (u < next))
    | _ => 0

end Statements
