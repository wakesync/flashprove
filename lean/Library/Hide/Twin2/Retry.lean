-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Retry.lean: the second attempt. Attempts.write and Protocol.writeBatch with "retry" are the run without it, followed by the second
attempt only if the first ends in "dropped". Says nothing on how often that is.
-/
import Hide.Twin2.Base
import Hide.Twin2.Kept

set_option autoImplicit false

namespace FlashProve.Compiler.Twin2
open VerifiableInference

variable {Name α Weights Safeguard Verdict : Type} [DecidableEq Name]

/-- One attempt, as Attempts.write runs it. -/
def attempt (attempts : Attempts Name α) (label : String) (statement : Bytes → Bytes) (trees : List (Name × Tree)) (second : Bool) :
    DeterministicOracleAlgorithm (Bytes × Bytes × α × Bool) := do
  pure ((attempts second).1, ← (attempts second).2.run (← chain (littleEndian 32 0) label (statement (attempts second).1)) trees [])

theorem write_false (attempts : Attempts Name α) (label statement trees) :
    attempts.write false label statement trees = attempt attempts label statement trees false := by
  simp [Attempts.write, attempt]

theorem write_true (attempts : Attempts Name α) (label statement trees) :
    attempts.write true label statement trees = (do
      let first ← attempts.write false label statement trees
      if first.2.2.2 then pure first else attempt attempts label statement trees true) := by
  rw [write_false]
  simp only [Attempts.write, attempt, true_and]
  congr 1
  funext first
  by_cases kept : first.2.2.2 <;> simp [kept]

variable (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (prover : protocol.Prover)

/-- The files of a batch, the tree of slots and the outcome. -/
abbrev Written : Type := ProofFiles × List (List Bytes) × protocol.Outcome

/-! ## From the kept release -/

/-- An attempt on a batch behind all questions on the release (Kept.writeRest). -/
def restAttempt (kept : Kept) (slots : List (List Bytes)) (statements : Bytes × Bytes) (second : Bool) :
    DeterministicOracleAlgorithm (Bytes × Bytes × protocol.Outcome × Bool) :=
  attempt (prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)) protocol.label
    (protocol.configuration ++ kept.hashes ++ statements.1 ++ · ++ (top slots ++ prover.free ++ statements.2))
    ((kept.model.trees prover.copy).map ((copyNames protocol).1, ·) ++ (kept.safeguard.trees prover.copy).map ((copyNames protocol).2, ·)) second

/-- The first attempt. -/
abbrev restFirst (kept : Kept) (slots : List (List Bytes)) (statements : Bytes × Bytes) := restAttempt protocol prover kept slots statements false

/-- The files from what an attempt gives. -/
def restFiles (kept : Kept) (slots : List (List Bytes)) (written : Bytes × Bytes × protocol.Outcome × Bool) : Written protocol :=
  (⟨kept.model.weightsFile, kept.model.namesFile prover.copy, written.1 ++ top slots ++ prover.free ++ written.2.1, [],
    kept.safeguard.commitment, kept.safeguard.weightsFile, kept.safeguard.namesFile prover.copy⟩, slots, written.2.2.1)

theorem writeRest_true (kept : Kept) (slots : List (List Bytes)) (statements : Bytes × Bytes) :
    writeRest protocol kept prover true slots statements = (do
      let first ← restFirst protocol prover kept slots statements
      if first.2.2.2 then pure (restFiles protocol prover kept slots first)
      else pure (restFiles protocol prover kept slots (← restAttempt protocol prover kept slots statements true))) := by
  simp only [writeRest, restAttempt, restFiles, write_true, write_false, bind_assoc]
  refine bind_congr fun first => ?_
  by_cases kept : first.2.2.2 <;> simp [kept]

end FlashProve.Compiler.Twin2
