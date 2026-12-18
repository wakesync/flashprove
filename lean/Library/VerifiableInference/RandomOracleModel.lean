-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
VerifiableInference/RandomOracleModel.lean

The random oracle model. A hash function is a single function from bit strings to 256-bit strings.
In every `Prob` of VerifiableInference/Statements.lean it is sampled uniformly at random, and an
algorithm has only query access to it. In the simulated experiment the simulator answers the queries
in place of the hash function.

This file contains only definitions and imports only Mathlib. Nothing is proved here, and no other
file of this library is imported.
-/
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
noncomputable section -- Lean itself marks the definitions that it cannot compile

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace VerifiableInference

/-! ## 1. Hash functions -/

/-- A bit string, of any finite length. -/
abbrev BitString : Type := List Bool

/-- A value of the hash function: 256 bits. -/
abbrev Digest : Type := Fin 256 → Bool

/-- A hash function: one function from bit strings to 256 bits. -/
abbrev Hash : Type := BitString → Digest

/-- The product, over all bit strings, of the measure that gives each of the 2^256 digests
the same weight. -/
def uniformRandomOracle : Measure Hash :=
  Measure.infinitePi fun _ : BitString => (PMF.uniformOfFintype Digest).toMeasure

/-! ## 2. Randomized algorithms that query the hash function -/

/-- A randomized algorithm with query access to the hash function, with a result in α. It is a tree.
At each step it
* stops with a result, or
* queries the hash function at a bit string and continues with the answer, or
* samples a number uniformly from 0, …, `bound` and continues with it.
Its running time is not bounded: the next step is any function of what it has seen. -/
inductive RandomizedOracleAlgorithm (α : Type) : Type
  | done (result : α) : RandomizedOracleAlgorithm α
  | query (input : BitString) (next : Digest → RandomizedOracleAlgorithm α) : RandomizedOracleAlgorithm α
  | sample (bound : ℕ) (next : Fin (bound + 1) → RandomizedOracleAlgorithm α) : RandomizedOracleAlgorithm α

/-- Run the first algorithm, then `rest` on its result. -/
def RandomizedOracleAlgorithm.bind {α β : Type} : RandomizedOracleAlgorithm α → (α → RandomizedOracleAlgorithm β) →
    RandomizedOracleAlgorithm β
  | .done result, rest => rest result
  | .query input next, rest => .query input fun answer => (next answer).bind rest
  | .sample bound next, rest => .sample bound fun draw => (next draw).bind rest

/-- This instance only provides the do-notation of the experiments. -/
instance : Monad RandomizedOracleAlgorithm where
  pure := RandomizedOracleAlgorithm.done
  bind := RandomizedOracleAlgorithm.bind

/-- The distribution of the result under one fixed hash function: the probability is over the
algorithm's own random choices. -/
def RandomizedOracleAlgorithm.run {α : Type} (hash : Hash) : RandomizedOracleAlgorithm α → PMF α
  | .done result => PMF.pure result
  | .query input next => (next (hash input)).run hash
  | .sample bound next => (PMF.uniformOfFintype (Fin (bound + 1))).bind fun draw => (next draw).run
      hash

/-- No branch of this tree holds more than `queries` hash calls. Asking the same input again
is one more call. -/
def RandomizedOracleAlgorithm.QueryBound {α : Type} : RandomizedOracleAlgorithm α → ℕ → Prop
  | .done _, _ => True
  | .query _ _, 0 => False
  | .query _ next, queries + 1 => ∀ answer, (next answer).QueryBound queries
  | .sample _ next, queries => ∀ draw, (next draw).QueryBound queries

/-- A query log: the queries that an algorithm made to the hash function, each with its answer, in
order. -/
abbrev QueryLog : Type := List (BitString × Digest)

/-- The same algorithm, returning its query log together with its result. -/
def RandomizedOracleAlgorithm.withQueryLog {α : Type} : RandomizedOracleAlgorithm α → RandomizedOracleAlgorithm
    (α × QueryLog)
  | .done result => .done (result, [])
  | .query input next => .query input fun answer =>
      (next answer).withQueryLog.bind fun rest => .done (rest.1, (input, answer) :: rest.2)
  | .sample bound next => .sample bound fun draw => (next draw).withQueryLog

/-! ## 3. Probability -/

/-- The probability of an event under a distribution. -/
def eventProbability {α : Type} (distribution : PMF α) (event : Set α) : ℝ≥0∞ :=
  distribution.toOuterMeasure event

/-- The probability that the result of an experiment is in `event`, over a hash function sampled
uniformly at random and the random choices of the experiment. This is where the random oracle model
enters: the hash function is sampled here, once, for the whole experiment.
Written as a lower integral. The integrand is measurable (`measurable_eventProbability_run`,
Library/VerifiableInference/HashModelCorrespondence.lean). -/
def Prob {α : Type} (experiment : RandomizedOracleAlgorithm α) (event : Set α) : ℝ≥0∞ :=
  ∫⁻ hash, eventProbability (experiment.run hash) event ∂uniformRandomOracle

/-- The statistical distance between two distributions, each given by the probabilities of events.
It is the supremum, over all events, of the absolute difference between the two probabilities of the
event. -/
def statisticalDistance {α : Type} (first second : Set α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ event : Set α, max (first event - second event) (second event - first event)

/-! ## 4. Deterministic algorithms that query the hash function -/

/-- A deterministic algorithm with query access to the hash function:
it stops with a result, or it queries the hash function and continues with the answer. It uses no
randomness. -/
inductive DeterministicOracleAlgorithm (α : Type) : Type
  | done (result : α) : DeterministicOracleAlgorithm α
  | query (input : BitString) (next : Digest → DeterministicOracleAlgorithm α) : DeterministicOracleAlgorithm α

/-- The result under the hash function `hash`. -/
def DeterministicOracleAlgorithm.evaluate {α : Type} (hash : Hash) : DeterministicOracleAlgorithm α → α
  | .done result => result
  | .query input next => (next (hash input)).evaluate hash

/-- The same algorithm as a step of an experiment. -/
def DeterministicOracleAlgorithm.asExperimentStep {α : Type} : DeterministicOracleAlgorithm α → RandomizedOracleAlgorithm
    α
  | .done result => .done result
  | .query input next => .query input fun answer => (next answer).asExperimentStep

end VerifiableInference
