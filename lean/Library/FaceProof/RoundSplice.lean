-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundSplice.lean: `Committed.head` and two lemmas for a check at kept digests.
-/
import FaceProof.RoundVerdict

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

section
variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} {h : Hash} {string : List Bytes} {c : Commitment}

def Committed.head (part : Committed Name Secret) (file : Bytes) : Bytes := file.take (66 + part.indexLength)

theorem first_head {file kept r} (e : Check.at h (part.first string c file kept) = some r) :
    r = (part.head file, ((part.head file).drop 34).take 32, (part.head file).drop 66) ∧
      ∀ d ∈ kept, d = (part.keep c file).evaluate h := by
  have run := Check.does_of_at e
  generalize asks h _ = qs at run
  unfold Committed.first at run
  generalize part.keep c file = keep at run ⊢
  rw [Reading.does_whole, Reading.read_bind] at run
  obtain ⟨options, _, lo, rfl, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨anchor, _, la, rfl, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨copies, _, lc, rfl, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨index, tail, li, rfl, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, -⟩ := run
  rw [Reading.guard_bind, Reading.lift_bind] at run
  obtain ⟨-, _, run, -⟩ := run
  simp only [] at run
  rw [Reading.does_bind] at run
  obtain ⟨_, _, _, _, r1, r2, -⟩ := run
  obtain ⟨rfl, -⟩ := Reading.does_pure.1 r2
  have head : part.head (options ++ (anchor ++ (copies ++ (index ++ tail)))) = options ++ anchor ++ copies ++ index := by
    rw [Committed.head, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, List.take_left' (by simp [*]; omega)]
  refine ⟨?_, fun d m => ?_⟩
  · rw [head, List.drop_left' (l₁ := options ++ anchor ++ copies) (i := 66) (by simp [*]), List.append_assoc (options ++ anchor),
      List.drop_left' (by simp [*]), List.take_left' lc]
  · obtain rfl : kept = some d := m
    rw [if_neg (by simp), Reading.lift_bind] at r1
    obtain ⟨_, r1, -⟩ := r1
    exact Option.some.inj (Reading.guard_bind.1 r1).1

omit [DecidableEq Name] in
theorem silent_keep (file) : Silent (asks h (part.keep c file)) := by simp [Committed.keep, use_tagged]

end

end FlashProve.Compiler
