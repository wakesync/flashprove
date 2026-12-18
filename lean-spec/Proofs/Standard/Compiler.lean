-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Compiler
import Proofs.Earlier.Service

/-! The search as a recursion. -/
namespace Statements

def searchFrom (work : ℕ) (state : Bytes) (tries first : ℕ) : DeterministicAlgorithm (Option ℕ) :=
  (List.range' first tries).findM? fun n => do
    let test ← hash (tagged 44 (state ++ littleEndian 8 n))
    pure (number test % 2 ^ work = 0)

theorem search_from (work : ℕ) (state : Bytes) (tries : ℕ) : search work state tries = searchFrom work state tries 0 := by
  rw [search, List.range_eq_range']; rfl

theorem search_succ (work : ℕ) (state : Bytes) (tries first : ℕ) : searchFrom work state (tries + 1) first = (do
    let test ← hash (tagged 44 (state ++ littleEndian 8 first))
    if number test % 2 ^ work = 0 then pure (some first)
    else searchFrom work state tries (first + 1)) := by
  unfold searchFrom
  rw [List.range'_succ, List.findM?]
  generalize hash (tagged 44 (state ++ littleEndian 8 first)) = A
  generalize List.findM? (m := DeterministicAlgorithm) _ _ = rest
  induction A with
  | query x k ih => exact congrArg (DeterministicAlgorithm.query x) (funext ih)
  | done a =>
    show (match decide (number a % 2 ^ work = 0) with | true => pure (some first) | false => rest) = ite (number a % 2 ^ work = 0) _ _
    by_cases h : number a % 2 ^ work = 0 <;> simp [h]

end Statements
