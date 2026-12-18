-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/SimulatorFacts.lean: what is stated of the programs of the simulators.
-/
import Face.Simulator

set_option autoImplicit false

namespace VerifiableInference

/-- A property of the result, for all answers and random choices. -/
def RandomizedOracleAlgorithm.Always {α : Type} (property : α → Prop) : RandomizedOracleAlgorithm α → Prop
  | .done result => property result
  | .query _ next => ∀ answer, (next answer).Always property
  | .sample _ next => ∀ draw, (next draw).Always property

/-- A property of every input that is queried. -/
def RandomizedOracleAlgorithm.AsksOnly {α : Type} (allowed : BitString → Prop) : RandomizedOracleAlgorithm α → Prop
  | .done _ => True
  | .query input next => allowed input ∧ ∀ answer, (next answer).AsksOnly allowed
  | .sample _ next => ∀ draw, (next draw).AsksOnly allowed

/-- Where the proof of a client, the files of a bit check and the file of the batch stand in what is shown. -/
structure Carries (I : Interface) (Proof BitChecked : Type) where
  proof : I.BatchFile → I.Package → Proof
  bitCheck : I.Part → Option BitChecked
  file : I.BatchFile → List UInt8

variable {I J : Interface} {Proof BitChecked : Type} (extension : Extension I J)

structure Extension.Keeps (below : Carries I Proof BitChecked) (above : Carries J Proof BitChecked) : Prop where
  proofs : ∀ state shown, (extension.batch state shown).Always fun made => above.file made.1 = below.file shown.2.1 ∧
    ∀ entry ∈ shown.2.2.zipIdx, above.proof made.1 (made.2.1 entry.2) = below.proof shown.2.1 entry.1.2
  bitChecks : ∀ state batch ask part, (extension.part state batch ask (some part)).Always fun made =>
    ∀ bitCheck ∈ made.1.bind above.bitCheck, bitCheck ∈ below.bitCheck part
  noOther : ∀ state batch ask, extension.asks state batch ask = none →
    (extension.part state batch ask none).Always fun made => made.1.bind above.bitCheck = none

/-- At most one query below for a query from above, and at most so many in every other step. -/
structure Extension.AsksAtMost (bound : ℕ) : Prop where
  start : ∀ commitment published, (extension.start commitment published).QueryBound bound
  query : ∀ state input, (extension.query state input).QueryBound 1
  batch : ∀ state shown, (extension.batch state shown).QueryBound bound
  part : ∀ state batch ask part, (extension.part state batch ask part).QueryBound bound

end VerifiableInference

/-- The input is one of the compiler's form with one of these uses. -/
def FlashProve.Compiler.HasUse (uses : List ℕ) (input : VerifiableInference.BitString) : Prop :=
  ∃ use ∈ uses, ∃ bytes, input = (tagged use bytes).flatMap fun byte => (List.range 8).map byte.toNat.testBit
