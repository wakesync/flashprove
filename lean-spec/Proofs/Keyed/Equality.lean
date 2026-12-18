-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Requests
import Proofs.Earlier.Masters

/-! The check of an equality proof, in terms of the reading of all openings. -/

open scoped Classical
namespace Statements

theorem evaluate_checkEquality (P : HolographicProtocol) (p master own π) (h : Hash) : (P.checkEquality p master own π).evaluate h =
    decide (π.strings.safeguardCommitment = master ∧ (P.verify own π.prompt π.output (p, {}, π.strings)).evaluate h ∧
      ((P.readOpenings (own, master) (p, {}, π.strings) π.openings).evaluate h (slotNumber π.strings.slotString)).isSome) := by
  simp only [HolographicProtocol.checkEquality, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, decides_eq,
    HolographicProtocol.readOpenings, evaluate_workRuled]
  refine decide_eq_decide.2 (and_congr_right' (and_congr_right' ?_))
  change _ ↔ ((Check.at _ _).bind _).isSome
  simp only [Check.at_bind, Check.at_guard, HolographicProtocol.checkOpenings, Check.at_pure, if_true]
  rcases Check.at _ (P.checkBatch ..) with _ | z; · simp
  simp only [Option.bind_some]
  rcases Check.at _ (List.mapM ..) with _ | l; · simp
  simp only [Option.bind_some]
  by_cases k : (l.map (·.1)).Perm (List.range (P.maxBatchSize p)) <;> simp [k, List.lookup_isSome_iff]

end Statements
