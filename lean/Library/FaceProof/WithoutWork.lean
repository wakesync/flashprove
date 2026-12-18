-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/WithoutWork.lean: what leaving out the proofs of work does not move.
-/
import Face.WithoutWork
import FaceProof.RoundSound
import FaceProof.CompilerQueries

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Compiler
open VerifiableInference

variable {Name Secret Weights Safeguard Verdict : Type}

variable {p : Protocol Weights Safeguard Verdict}

theorem forall_withoutWork {P : Committed p.Name Safeguard → Prop} :
    (∀ part ∈ p.withoutWork.safeguard, P part) ↔ ∀ part ∈ p.safeguard, P part.withoutWork := by
  show (∀ part ∈ p.safeguard.map (·.withoutWork), P part) ↔ _
  cases p.safeguard <;> simp

theorem isSome_withoutWork : p.withoutWork.safeguard.isSome = p.safeguard.isSome := Option.isSome_map

theorem toList_withoutWork {α : Type} (f : Committed p.withoutWork.Name Safeguard → α) :
    p.withoutWork.safeguard.toList.map f = p.safeguard.toList.map fun part => f part.withoutWork := by
  show (p.safeguard.map (·.withoutWork)).toList.map f = _
  cases p.safeguard <;> rfl

variable {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {goal : p.Goal} {credited error : Errors}

/-- The clause on the batch of a record of the protocol without work, at the copies of the protocol with its work. -/
theorem batch_withoutWork (r : p.withoutWork.RoundByRound extract extract' goal error) (string) (good : r.Good string) (options data data' copy copy')
    (slots : ℕ → Sealed) (h : p.model.copy.2.Holds copy) (h' : ∀ part ∈ p.safeguard, part.copy.2.Holds copy') :
    (p.withoutWork.rounds string options data data').Enforces
      (fun outcome => ∀ weights found, r.Fixes string data copy weights → (p.safeguard.isSome → r.FixesSafeguard string data' copy' found) →
        ∀ slot < p.slots, goal weights found outcome slot (slots slot))
      ((p.model.copy.1, copy) :: p.safeguard.toList.map fun part => (part.copy.1, copy')) (r.batchErrors options) := by
  have := r.batch string good options data data' copy copy' slots h (forall_withoutWork.2 h')
  rw [isSome_withoutWork] at this
  rw [toList_withoutWork (p := p)] at this
  exact this

end FlashProve.Compiler
