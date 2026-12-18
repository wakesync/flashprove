-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Defs

/-! Checks and readings at a hash function, as in the implementation's `FaceProof.CompilerBase_0`. -/

noncomputable section
namespace Statements
variable {α β : Type} (h : Hash) (file : Bytes)

@[simp] theorem Check.at_pure (a : α) : Check.at h (pure a) = some a := rfl
@[simp] theorem Check.at_failure : Check.at h (failure : Check α) = none := rfl
@[simp] theorem Check.at_bind (x : Check α) (f : α → Check β) :
    Check.at h (x >>= f) = (Check.at h x).bind fun a => Check.at h (f a) := by
  refine (DeterministicAlgorithm.evaluate_bind h _ _).trans ?_
  unfold Check.at OptionT.run
  cases DeterministicAlgorithm.evaluate h x <;> rfl
@[simp] theorem Check.at_monadLift (x : DeterministicAlgorithm α) : Check.at h (monadLift x) = some (x.evaluate h) :=
  DeterministicAlgorithm.evaluate_bind h _ _
@[simp] theorem Check.at_liftM (x : DeterministicAlgorithm α) : Check.at h (liftM x) = some (x.evaluate h) := Check.at_monadLift h x
@[simp] theorem Check.at_guard (p : Prop) [Decidable p] : Check.at h (guard p) = if p then some () else none := by
  unfold guard; split <;> rfl
theorem Check.at_mapM (f : α → Check β) (l : List α) : Check.at h (l.mapM f) = l.mapM fun a => Check.at h (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Check.at_bind, ih, Check.at_pure]; rfl

@[simp] theorem Reading.at_pure (a : α) : Reading.at h (pure a) file = some (a, file) := rfl
@[simp] theorem Reading.at_failure : Reading.at h (failure : Reading α) file = none := rfl
@[simp] theorem Reading.at_bind (x : Reading α) (f : α → Reading β) :
    Reading.at h (x >>= f) file = (Reading.at h x file).bind fun r => Reading.at h (f r.1) r.2 :=
  Check.at_bind h _ _
@[simp] theorem Reading.at_monadLift (x : DeterministicAlgorithm α) : Reading.at h (monadLift x) file = some (x.evaluate h, file) :=
  (Check.at_bind h (monadLift x) _).trans (by rw [Check.at_monadLift]; rfl)
@[simp] theorem Reading.at_liftM (x : DeterministicAlgorithm α) : Reading.at h (liftM x) file = some (x.evaluate h, file) :=
  Reading.at_monadLift h file x
@[simp] theorem Reading.at_guard (p : Prop) [Decidable p] : Reading.at h (guard p) file = if p then some ((), file) else none := by
  unfold guard; split <;> rfl
@[simp] theorem Reading.at_read (n : ℕ) :
    Reading.at h (read n) file = if n ≤ file.length then some (file.take n, file.drop n) else none := by
  unfold Reading.at StateT.run read; dsimp only; split <;> rfl
@[simp] theorem Reading.at_ite (p : Prop) [Decidable p] (x y : Reading α) :
    Reading.at h (if p then x else y) file = if p then Reading.at h x file else Reading.at h y file := by split <;> rfl
@[simp] theorem Reading.at_whole (r : Reading α) :
    Check.at h (Reading.whole file r) = FlashProve.Compiler.finished (Reading.at h r file) := by
  unfold Reading.whole FlashProve.Compiler.finished Reading.at
  rw [Check.at_bind]; congr 1; funext ⟨a, rest⟩
  simp only [Check.at_bind, Check.at_guard, Check.at_pure]; split <;> rfl

end Statements
