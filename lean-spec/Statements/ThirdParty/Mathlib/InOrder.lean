/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Copyright (c) 2024 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro; Devon Tuma
-/
/-
Adapted from Mathlib (https://github.com/leanprover-community/mathlib4), file Mathlib/Data/Vector/Basic.lean, commit 0df444a3, and VCV-io (https://github.com/Verified-zkEVM/VCV-io), file ToMathlib/Control/Monad/Fold.lean.
Licence: Apache-2.0, see ThirdParty/Mathlib/LICENSE.
Modified by Anthropic, December 2026 (for a family of types, on the statements' algorithms).
-/
import Statements.Renewals
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Algorithms in order.** Numbered algorithms are run _in order_, from number $0$. -/
def inOrder : {n : ℕ} → {α : Fin n → Type} →
    (∀ i, RandomizedAlgorithm (α i)) → RandomizedAlgorithm (∀ i, α i)
  | 0, _, _ => pure finZeroElim
  | _ + 1, _, f => do
      pure (Fin.cons (← f 0) (← inOrder fun i => f i.succ))

end Statements
