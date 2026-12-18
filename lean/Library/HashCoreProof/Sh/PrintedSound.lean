-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Sh/PrintedSound.lean: lemmas on binds and their runs, for the client's program that tries every claim.
-/
import HashCoreProof.Sh.Played
noncomputable section
open scoped Classical ENNReal
open VerifiableInference MeasureTheory
namespace HashCore.Sh.Game
open HashCore HashCore.Game

variable (write : ℕ × ℕ → List Nat → List Nat) (grid : List (ℕ × ℕ)) (c : Dig) (prompt output : List Nat) {β : Type} (pick : List Nat → List Nat → (ℕ × ℕ → Bool) → β)

variable {write grid c prompt output pick}

variable {own : ℕ → ℝ≥0∞} {thin : Set Fn}

theorem ro_bind_assoc {α β γ : Type} (X : Alg α) (k : α → Alg β) (m : β → Alg γ) :
    (X.bind k).bind m = X.bind fun a => (k a).bind m := by
  induction X with
  | done a => rfl
  | query i next ih => simp only [RandomizedOracleAlgorithm.bind, ih]
  | sample b next ih => simp only [RandomizedOracleAlgorithm.bind, ih]

theorem ro_run_bind {α β : Type} (h : Hash) (k : α → Alg β) :
    ∀ a : Alg α, (a.bind k).run h = (a.run h).bind fun x => (k x).run h
  | .done _ => by simp [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run]
  | .query x n => by simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, ro_run_bind h k]
  | .sample b n => by
    simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, ro_run_bind h k, PMF.bind_bind]

theorem step_bind_run {α β : Type} (A : DeterministicOracleAlgorithm α) (k : α → Alg β) (h : Hash) :
    (A.asExperimentStep.bind k).run h = (k (A.evaluate h)).run h := by
  induction A with
  | done a => rfl
  | query x next ih => exact ih (h x)

theorem verifyEach_bind_run (system : ArgumentSystem) (c : Commitment) {β : Type}
    (k : List (List Token × List Token × Bool) → Alg β) (h : Hash) :
    ∀ l : List (List Token × List Token × system.Proof), ((system.verifyEach c l).bind k).run h =
      (k (l.map fun e => (e.1, e.2.1, (system.verify c e.1 e.2.1 e.2.2).evaluate h))).run h
  | [] => rfl
  | e :: l => by
    obtain ⟨p, o, pf⟩ := e
    show (((system.verify c p o pf).asExperimentStep.bind fun accepted => (system.verifyEach c l).bind fun others =>
      .done ((p, o, accepted) :: others)).bind k).run h = _
    rw [ro_bind_assoc, step_bind_run, ro_bind_assoc, verifyEach_bind_run system c _ h l]
    rfl

end HashCore.Sh.Game
