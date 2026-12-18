-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Parameters
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Batch shapes.** Each length variant of a protocol has a _batch shape_ (`BatchShapes`), which consists of the following.

A batch has a number of _slots_. Those below a given number are _client slots_.
The slots are cut into _slot tracks_ of $n$ consecutive slots, and a slot track has a given number of positions. If $n = 1$, a request has a slot track to itself. Otherwise each slot stands for $32$ positions and requests share slot tracks. The _offset_ of a slot is its place $j < n$ in its slot track, and each offset has an _earliest start_ $e_j$.
There are a vocabulary size and possibly a fixed first token. Two numbers stand for the tokens that constraints add to the token sequence of a request (`KL.Eval.Constraint`): the number of question tokens and, if there is a classifier safeguard, the length of the classifier prompt. There may be a _position limit_, which bounds the positions that a request uses. -/
structure BatchShape where
  (slots usableSlots : ℕ)
  (track positions : ℕ)
  earliest : ℕ → ℕ
  tokens : ℕ
  firstToken : Option Token
  question : ℕ
  (classifier limit : Option ℕ)

/-! **The maximum sequence length for a number of positions.** For a batch shape, the _maximum sequence length for $m$ positions_ is the greatest length of a token sequence that meets the following conditions, or $0$ if there is none.

- The sequence and the question tokens together have at most $m$ tokens.
- If there is a classifier safeguard, the sequence, the question tokens and the classifier prompt together have at most $m$ tokens if $m \ge 2048$, and at most $1024$ otherwise.
- If there is a position limit, the sequence, the question tokens and any classifier prompt together stay within it. -/
def BatchShape.longestIn (B : BatchShape) (m : ℕ) : ℕ :=
  min (min m (B.classifier.elim m ((if m < 2048 then 1024 else m) - ·)))
    (B.limit.elim m (· - B.classifier.getD 0)) - B.question

/-! **Well-formed requests for a batch shape.** A decoded request is _well formed for_ a batch shape if it respects the following request limits (`DecodedRequest.Fits`): the vocabulary size and first token of the batch shape, and the maximum sequence length for the positions of a slot track (`BatchShape.longestIn`). -/
def BatchShape.WellFormedFor (B : BatchShape) (r : DecodedRequest) : Prop :=
  r.Fits B.tokens (B.longestIn B.positions) B.firstToken

/-! **The maximum request length.** The _maximum request length_ of a batch shape is the number of positions that one request can have. These are all those of a slot track if $n = 1$, and otherwise $32$ for each offset $j$ with $e_j = 0$. -/
def BatchShape.reach (B : BatchShape) : ℕ :=
  if B.track = 1 then B.positions
  else 32 * Nat.count (B.earliest · = 0) B.track

/-! **Batch layouts.** A _batch layout_ for a batch shape (`BatchShape`) cuts each slot track into _slot ranges_ of consecutive slots. It is given by the first slot $s(i)$ of the slot range of each slot $i$, and $s(i) = i$ past the last slot. If $i$ has the offset $j$, then $s(i)$ has an offset of at least $e_j$. So for $n = 1$ there is no choice. -/
structure BatchLayout (B : BatchShape) where
  start : ℕ → ℕ
  runs : ∀ i, start i = i ∨
    (i < B.slots ∧ i % B.track ≠ 0 ∧ start i = start (i - 1))
  late : ∀ i < B.slots, B.earliest (i % B.track) ≤ start i % B.track

/-! **Admitted batches.** Request $i$ of a list of client requests (`ClientRequest`) belongs to slot $i$. A batch layout _admits_ the list if all these slots are client slots and the following holds.

- If $n = 1$, every request is well formed for the batch shape (`BatchShape.WellFormedFor`).
- Otherwise, for each request that is well formed for the batch shape, a slot range begins at its slot and has positions for its token sequence and the question tokens. The other requests only fill the list. -/
def BatchLayout.Admits {B : BatchShape} (p : BatchLayout B)
    (requests : List ClientRequest) : Prop :=
  requests.length ≤ B.usableSlots ∧ ∀ i, ∀ x ∈ requests[i]?,
    let r := request (0 :: x.prompt) x.output
    if B.track = 1 then B.WellFormedFor r
    else B.WellFormedFor r →
      p.start (i + (r.text.length + B.question - 1) / 32) = i

/-! **The entries of a batch layout.** Let a batch shape (`BatchShape`) have $8m$ slot tracks of $n \ne 1$ slots. The _entries of a batch layout_ (`BatchLayout`) are the numbers $s(i) \bmod n$. They are listed by slot track, in the order $0, 8, \dots, 8(m - 1), 1, 9, \dots$ of the slot tracks. For $n = 1$ there are no entries. -/
def BatchLayout.entries {B : BatchShape} (p : BatchLayout B) : List ℕ :=
  let n := B.track
  let m := B.slots / n / 8
  let entry (k : ℕ) :=
    p.start (n * (8 * (k / n % m) + k / n / m) + k % n) % n
  if n = 1 then [] else (List.range B.slots).map entry

/-! **The bytes of a batch layout.** The _bytes of a batch layout_ are its entries, in $4$ bytes each. -/
def BatchLayout.bytes {B : BatchShape} (p : BatchLayout B) : Bytes :=
  p.entries.flatMap (littleEndian 4)

end Statements
