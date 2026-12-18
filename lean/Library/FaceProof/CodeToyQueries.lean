-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CodeToyQueries.lean: the levels of a tree make few queries.
-/
import FaceProof.CodeToyHides
import FaceProof.CompilerQueries2
import FaceProof.UnsaltedForm

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.CodeToy
open VerifiableInference Counted

/-! ## Trees and strategies -/

theorem few_levelAbove : ∀ level : List Bytes, Few (levelAbove level) level.length fun above => above.length ≤ level.length
  | [] | [_] => done le_rfl
  | _ :: _ :: rest => step (few_hash _) (fun _ _ => step (few_levelAbove rest) (fun _ h => done (by simp only [List.length_cons]; omega))
      (by simp only [List.length_cons]; omega)) (by simp only [List.length_cons]; omega)

theorem few_levelsAbove {n : ℕ} : ∀ (height : ℕ) (level : List Bytes), level.length ≤ n → Few (levelsAbove height level) (n * height) Any
  | 0, _, _ => done trivial
  | height + 1, level, h => step (few_levelAbove level) (fun above h' => step (few_levelsAbove height above (h'.trans h)) (fun _ _ => done trivial)
      (by rw [Nat.mul_succ]; omega)) (by rw [Nat.mul_succ]; omega)

end FlashProve.Compiler.CodeToy
