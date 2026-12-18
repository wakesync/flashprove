-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- **Read this page first.** Sections are those of spec/PROTOCOL.md.

## The chain of hashes (section 14; ../lean-spec/Statements/Compiler.lean, Verifier.run)
A run of the text lists steps. The compiler hashes the prover's bytes, and never the steps.
  start    A batch absorbs its label (Top/Room), the index's identifier and point, the layout, the strings
           that name both commitments and their copies, two flags, the root of the request commitments, and 32 free bytes.
           A commit proof or link absorbs its labels, the index's identifier and point, the commitment and the copy's root.
  send     The elements are absorbed ahead of the next root, toss or query.
  commit   The root is absorbed.
  toss w   A nonce with w bits of work is absorbed, if w > 0. String i is the hash of the state and i.
           Then the state moves on.
  query    The columns are checked against the root, which fixed them, and aren't absorbed.
  define, ghost, check   Arithmetic over the prime, other arithmetic, and the final equations. No string depends on these.

## What strings give (../lean-spec/Statements/Code/Schedule.lean, drawnArray)
  a coin   2 + the string mod (p - 2), so it is neither 0 nor 1, and products of coins have inverses
  .points  two coins, as an array            .far 3, .many 3 m   3 x coin ^ 2, which lies outside the codes' domain
  .ext     element of GF(2^128), top bit 1   .bits, .lanes       the strings' bits
  .spots   one-hots of positions             .cells              the same, in distinct aligned cells
  .bytes   one-hots of six-bit offsets       .lot                one-hots of the places that these offsets pick in a table
  .matrix  parts of a parity-check matrix, from the fixed random string (Planes)

## Arrays with fixed numbers
  0 the domain   1, 2, 3 word, answers and points of the first stack   8, 9, 10 of the second   7 a reader's mask
  2^24 + 0, 1, 2, 3 points, rows, word and answers of the index   from 2^24 + 17 on a reader's own
  from 2^25 on what is sent, opened or made of strings   from 2^44 on what the verifier computes or finds listed
Reading an array outside its shape gives 0, and so do most of Lean's defaults (a Leaf's is the domain, a Coin's a half).
Requires stop a text where we saw that this could drop a term; only the proofs show that none is missing.

## Where the running claim rests
Each page keeps its state in a monad on top of those before. A term rests in one of these fields, or in a value that a step
returns with the words "the caller owes".
  P  Transcript   known: public terms; terms: weights on a secret or its squares      absorb, weightsOn
  O  Oracles      words; rowClaims on kept oracles; a stack's onFold                  reduce, foldStack
                  valued, folded, bounded: tests that are still to be batched in      addFolds, openFolded
  I  IndexState   deferred: a x signs x matrix x W                                    closeIndex
  D  QueryState   onCopies: weights on u at queried places; deferred                  deferOnU, closeQueries
  B  Binary       a second claim, over GF(2^128)                                      endBinary
  S  Stages       rowValues; onU: masked weights of u; copies and syndromes           Stage.fold, reduceAll, the next stage
  F  Descent      waiting; large; constants; copies                                   descend, closeLarge, runStage
toDelegation, delegate, openAll and conclude require that all are empty. W lies under P, for steps that only write.
R (Relation) and Stating (Format) lie on P alone, and hold the constraints that aren't batched in yet.
On these pages messages and columns enter only known, never a weight. Weights are made of coins, inverses and constants.

## Names
  coin, toss, draw      challenge, verifier message, to take challenges
  secret; unknown       what the prover holds; an operand that the verifier doesn't evaluate here, be it secret or public
  known                 -phi: the claim says that all terms add up to 0
  guard, ranges, proof  the programs: commit proofs of safeguards and model, and a batch
  masks; link           also a class's words on what is live; also the map from a copy's places to its source's
  the planner           ../plan, which wrote the programs of the keys; some oddities only match its output
  told; cells           a private output; of a circuit, a card's room for wires
  hint, hide, note, foretell, covered, risk   notes for proofs, which change no step that is hashed
Names of arrays, such as "check sums" for syndromes, only serve reports. Axes, tensors, fields and choices go by name. -/
