-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/FixedString.lean: algorithms with some hash values prescribed, and the values that give a public random string.
At all other inputs the hash function stays the random oracle. Definitions only.
-/
import Face.Compiler

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference

variable {α : Type} (values : BitString → Option Digest)

/-- The hash function with the prescribed values in place of its own. -/
def hashWithValues (hash : Hash) : Hash := fun input => (values input).getD (hash input)

/-- Prob for a hash function that has the prescribed values and is uniform and independent at all other inputs. -/
def ProbWithValues (experiment : RandomizedOracleAlgorithm α) (event : Set α) : ℝ≥0∞ :=
  ∫⁻ hash, eventProbability (experiment.run (hashWithValues values hash)) event ∂uniformRandomOracle

/-- The log without the queries at inputs with a prescribed value. -/
def withoutValues (log : QueryLog) : QueryLog := log.filter fun entry => (values entry.1).isNone

/-- The algorithm that makes no query at an input with a prescribed value and continues with that value. -/
def DeterministicOracleAlgorithm.withValues : DeterministicOracleAlgorithm α → DeterministicOracleAlgorithm α
  | .done result => .done result
  | .query input next => match values input with
    | some answer => (next answer).withValues
    | none => .query input fun answer => (next answer).withValues

/-- The same for a randomized algorithm. -/
def RandomizedOracleAlgorithm.withValues : RandomizedOracleAlgorithm α → RandomizedOracleAlgorithm α
  | .done result => .done result
  | .query input next => match values input with
    | some answer => (next answer).withValues
    | none => .query input fun answer => (next answer).withValues
  | .sample bound next => .sample bound fun draw => (next draw).withValues

/-- The argument system with the prescribed values written into all its algorithms. -/
def ArgumentSystem.withValues (system : ArgumentSystem) : ArgumentSystem :=
  { system with
    sampleCommitmentRandomness := system.sampleCommitmentRandomness.withValues values
    commit := fun weights randomness => (system.commit weights randomness).withValues values
    prove := fun weights randomness prompt output => (system.prove weights randomness prompt output).withValues values
    verify := fun commitment prompt output proof => (system.verify commitment prompt output proof).withValues values }

/-- The bit check with the prescribed values written into the client's check and the bit check's reading. -/
def BitCheck.withValues {Announced : Type} (bitCheck : BitCheck Announced) : BitCheck Announced :=
  { bitCheck with
    check := fun commitments prompt output files => (bitCheck.check commitments prompt output files).withValues values
    read := fun commitments shared evidence => (bitCheck.read commitments shared evidence).withValues values }

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference

/-- The inputs at which drawString queries the hash function. -/
def stringInputs (names : List Bytes) : List BitString :=
  names.map fun name => (tagged 11 name).flatMap fun byte => (List.range 8).map byte.toNat.testBit

/-- The hash values that give a string: at the input of each name the digest whose bytes are the name's piece, and none elsewhere. -/
def stringValues (names string : List Bytes) (input : BitString) : Option Digest :=
  (((stringInputs names).zip string).lookup input).map fun piece bit => (number piece).testBit bit

end FlashProve.Compiler
