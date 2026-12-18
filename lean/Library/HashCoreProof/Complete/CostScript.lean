-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Complete/CostScript.lean: a bound on the length of a list with its duplicates erased.
-/
import HashCoreProof.FS.Tables
set_option maxHeartbeats 1000000
namespace HashCore
open Game
variable {Ω α β : Type}

theorem length_eraseDups_le2 : ∀ l : List ℕ, l.eraseDups.length ≤ l.length
  | [] => le_rfl
  | a :: l => by
    have := length_eraseDups_le2 (l.filter fun b => !b == a)
    have := List.length_filter_le (fun b => !b == a) l
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]; omega
termination_by l => l.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)
end HashCore
