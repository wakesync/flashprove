/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro; Devon Tuma
-/
/-
Adapted from Mathlib (https://github.com/leanprover-community/mathlib4), file Mathlib/Data/Vector/Basic.lean, commit 0df444a3, and VCV-io (https://github.com/Verified-zkEVM/VCV-io), file ToMathlib/Control/Monad/Fold.lean.
Licence: Apache-2.0, see ThirdParty/Mathlib/LICENSE.
Modified by Anthropic, December 2026 (for a family of types, on the library's oracle algorithms).
-/
/- ThirdParty/Mathlib/Each.lean: the steps of Vector.mOfFn and Fin.mOfFn, for a family of types, on the library's oracle algorithms. -/
import Mathlib
import Face.CompilerTrees
noncomputable section
namespace VerifiableInference
/-- Programs in turn. -/
def RandomizedOracleAlgorithm.each : {n : ℕ} → {α : Fin n → Type} → (∀ i, RandomizedOracleAlgorithm (α i)) → RandomizedOracleAlgorithm (∀ i, α i)
  | 0, _, _ => .done finZeroElim
  | _ + 1, _, f => (f 0).bind fun a => (each fun i => f i.succ).bind fun rest => .done (Fin.cons a rest)
end VerifiableInference
namespace VerifiableInference
def DeterministicOracleAlgorithm.each : {n : ℕ} → {α : Fin n → Type} → (∀ i, DeterministicOracleAlgorithm (α i)) → DeterministicOracleAlgorithm (∀ i, α i)
  | 0, _, _ => .done finZeroElim
  | _ + 1, _, f => (f 0).bind fun a => (each fun i => f i.succ).bind fun rest => .done (Fin.cons a rest)
end VerifiableInference
open VerifiableInference
namespace KL.Final.Sets
/-- Steps in turn. -/
def inTurn : {n : ℕ} → {α : Fin n → Type} → (∀ i, DeterministicOracleAlgorithm (α i)) → DeterministicOracleAlgorithm (∀ i, α i)
  | 0, _, _ => pure finZeroElim
  | _ + 1, _, f => do let a ← f 0; let b ← inTurn fun i => f i.succ; pure (Fin.cons a b)
end KL.Final.Sets
