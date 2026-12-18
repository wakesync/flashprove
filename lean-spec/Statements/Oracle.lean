-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024, 2025 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Mathlib
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Tokens.** A _token_ is a natural number. -/
abbrev Token : Type := ℕ

/-! **Byte strings.** A _byte string_ is a finite list of bytes. -/
abbrev Bytes : Type := List UInt8

/-! **Bit strings.** A _bit string_ is a finite list of bits. -/
abbrev BitString : Type := List Bool

/-! **Digests.** A _digest_ is a sequence of 256 bits. -/
abbrev Digest : Type := Fin 256 → Bool

/-! **Hash functions.** A _hash function_ $h$ is a function from bit strings to digests. -/
abbrev Hash : Type := BitString → Digest

/-! **Commitments.** In FlashProve, a _commitment_ is a digest. In Section 1 it comes with a header (`Encoding.verify`). -/
abbrev Commitment : Type := Digest

/-! **Randomized oracle algorithms.** A _randomized oracle algorithm_ with results in a set $X$ is a well-founded tree that describes a computation with access to a hash function (`Hash`). Each node is one of the following:

- a result in $X$, which ends the computation;
- a query, which is a bit string with a subtree for each digest that may answer it;
- a draw, which is a number $n \in \mathbb{N}$ with a subtree for each element of $\{0, \dots, n\}$. -/
inductive RandomizedAlgorithm (α : Type) : Type
  | done (result : α) : RandomizedAlgorithm α
  | query (input : BitString)
      (next : Digest → RandomizedAlgorithm α) :
      RandomizedAlgorithm α
  | sample (bound : ℕ)
      (next : Fin (bound + 1) → RandomizedAlgorithm α) :
      RandomizedAlgorithm α

/-! **Composition of randomized algorithms.** The _composition_ of an algorithm with a family of algorithms, indexed by its results, replaces each result by the algorithm of that index. -/
def RandomizedAlgorithm.bind {α β : Type} :
    RandomizedAlgorithm α → (α → RandomizedAlgorithm β) →
    RandomizedAlgorithm β
  | .done result, rest => rest result
  | .query input next, rest =>
      .query input fun answer => (next answer).bind rest
  | .sample bound next, rest =>
      .sample bound fun draw => (next draw).bind rest

/-! **Notation for randomized algorithms.** In the Lean, "do" lists the steps of an algorithm, which are composed in order. -/
instance randomizedMonad : Monad RandomizedAlgorithm where
  pure := RandomizedAlgorithm.done
  bind := RandomizedAlgorithm.bind

/-! **Distribution of the result.** Under a hash function $h$, the result of an algorithm has the following distribution: each query is answered by $h$, and each draw is uniform and independent of the others. -/
def RandomizedAlgorithm.run {α : Type} (hash : Hash) :
    RandomizedAlgorithm α → PMF α
  | .done result => PMF.pure result
  | .query input next => (next (hash input)).run hash
  | .sample bound next =>
      (PMF.uniformOfFintype (Fin (bound + 1))).bind fun draw =>
        (next draw).run hash

/-! **Query bounds.** An algorithm _makes at most $n$ queries_ if no path of its tree has more than $n$ of them. -/
def RandomizedAlgorithm.QueryBound {α : Type} :
    RandomizedAlgorithm α → ℕ → Prop
  | .done _, _ => True
  | .query _ _, 0 => False
  | .query _ next, t + 1 => ∀ answer, (next answer).QueryBound t
  | .sample _ next, t => ∀ draw, (next draw).QueryBound t

/-! **Query logs.** A _query log_ $Q$ is a list of queries, each with its answer. -/
abbrev Trace : Type := List (BitString × Digest)
abbrev Trace.queries (tr : Trace) : List BitString :=
  tr.map Prod.fst

/-! **Consistent query logs.** A query log is _consistent_ if two entries with the same query have the same answer. -/
def Trace.Consistent (tr : Trace) : Prop :=
  ∀ input answer answer', (input, answer) ∈ tr →
    (input, answer') ∈ tr → answer = answer'

/-! **Algorithms with their query log.** An algorithm _with its query log_ makes the same queries and draws, and returns its result together with the log of its queries, in order. -/
def RandomizedAlgorithm.withTrace {α : Type} :
    RandomizedAlgorithm α →
    RandomizedAlgorithm (α × Trace)
  | .done result => .done (result, [])
  | .query input next => .query input fun answer =>
      (next answer).withTrace.bind fun (result, tr) =>
        .done (result, (input, answer) :: tr)
  | .sample bound next =>
      .sample bound fun draw => (next draw).withTrace

/-! **Probability.** The _probability_ that the result of a randomized oracle algorithm (`RandomizedAlgorithm`) lies in a set averages over the draws of the algorithm and over a uniform hash function $h$, which gives all inputs independent digests with equal weights. -/
def Prob {α : Type} (experiment : RandomizedAlgorithm α)
    (event : Set α) : ℝ≥0∞ :=
  let uniform (_ : BitString) := (PMF.uniformOfFintype Digest).toMeasure
  ∫⁻ hash, (experiment.run hash).toOuterMeasure event
    ∂Measure.infinitePi uniform

/-! **Statistical distance.** Let $\mu$ and $\nu$ assign a number in $[0, \infty]$ to each subset of a set $X$. Their _statistical distance_ is
$$\sup_{U \subseteq X} |\mu(U) - \nu(U)|.$$ -/
def statisticalDistance {α : Type} (first second : Set α → ℝ≥0∞) :
    ℝ≥0∞ :=
  ⨆ event : Set α,
    max (first event - second event) (second event - first event)

/-! **Deterministic oracle algorithms.** A _deterministic oracle algorithm_ is a well-founded tree as for randomized oracle algorithms (`RandomizedAlgorithm`), with results and queries but no draws. -/
inductive DeterministicAlgorithm (α : Type) : Type
  | done (result : α) : DeterministicAlgorithm α
  | query (input : BitString)
      (next : Digest → DeterministicAlgorithm α) :
      DeterministicAlgorithm α

/-! **Composition of deterministic algorithms.** Composition replaces each result by the algorithm of that index, as for randomized algorithms. -/
def DeterministicAlgorithm.bind {α β : Type} :
    DeterministicAlgorithm α →
    (α → DeterministicAlgorithm β) →
    DeterministicAlgorithm β
  | .done result, rest => rest result
  | .query input next, rest =>
      .query input fun answer => (next answer).bind rest

/-! **Notation for deterministic algorithms.** In the Lean, "do" composes the steps of deterministic algorithms too. -/
instance deterministicMonad : Monad DeterministicAlgorithm where
  pure := DeterministicAlgorithm.done
  bind := DeterministicAlgorithm.bind

/-! **Value of a deterministic algorithm.** The _value_ of a deterministic algorithm under a hash function $h$ is its result when $h$ answers each query. -/
def DeterministicAlgorithm.evaluate {α : Type} (hash : Hash) :
    DeterministicAlgorithm α → α
  | .done result => result
  | .query input next => (next (hash input)).evaluate hash

/-! **Deterministic algorithms as randomized ones.** A deterministic algorithm is regarded as a randomized one with no draws. -/
def DeterministicAlgorithm.toRandomized {α : Type} :
    DeterministicAlgorithm α → RandomizedAlgorithm α
  | .done result => .done result
  | .query input next =>
      .query input fun answer => (next answer).toRandomized

/-! **Little-endian encodings.** The _$l$-byte little-endian encoding_ of $n \in \mathbb{N}$ lists the $l$ lowest digits of $n$ in base $256$, the lowest first. -/
def littleEndian (length n : ℕ) : Bytes :=
  let byte (i : ℕ) := (n >>> (8 * i)).toUInt8
  (List.range length).map byte

/-! **Little-endian values.** The _little-endian value_ of a byte string is the number that has these bytes as its digits in base $256$, the lowest first. -/
def number (bytes : Bytes) : ℕ :=
  Nat.ofDigits 256 (bytes.map UInt8.toNat)

end Statements
