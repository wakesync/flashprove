-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Eval

/-! The checks of requests, in terms of the reading of a list of openings. -/

noncomputable section
open scoped Classical
namespace Statements
variable {α : Type} {P : HolographicProtocol} {h : Hash}

theorem decides_eq (check : Check α) : (decides check).evaluate h = (Check.at (ruledHash h) check).isSome := by
  rw [decides, evaluate_workRuled]; exact DeterministicAlgorithm.evaluate_bind ..

theorem readOpening_lt {p root second outcome opening x} (e : Check.at h (P.readOpening p root second outcome opening) = some x) : x.1 < P.maxBatchSize p := by
  simp only [HolographicProtocol.readOpening, Reading.at_whole, Reading.at_bind, Reading.at_liftM, Reading.at_monadLift, Option.bind_some, FlashProve.Compiler.finished,
    Option.bind_eq_some_iff] at e
  obtain ⟨_, ⟨a, -, _, -, _, -, d, -, _, k, z⟩, y⟩ := e
  rw [checkPaths, Reading.at_bind, Reading.at_guard] at k
  obtain ⟨_, k, -⟩ := Option.bind_eq_some_iff.1 k
  have := (Option.ite_none_right_eq_some.1 k).1 _ (List.mem_singleton_self _)
  revert z
  cases P.readBits p second outcome (number a.1) d.1 <;> rintro ⟨⟩
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 y
  exact this

theorem readOpening_iff {p root second outcome opening slot bits} : Check.at h (P.readOpening p root second outcome opening) = some (slot, bits) ↔
    (Check.at h (P.checkOpenings p root second outcome [opening] false)).bind (·.lookup slot) = some bits := by
  simp only [HolographicProtocol.checkOpenings, List.mapM_cons, List.mapM_nil, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_some, Bool.false_eq_true, if_false, List.length_singleton]
  rcases e : Check.at h (P.readOpening ..) with _ | ⟨s, b⟩; · simp
  have : 1 ≤ P.maxBatchSize p := Nat.lt_of_le_of_lt (Nat.zero_le _) (readOpening_lt e)
  by_cases k : slot = s <;> simp [this, List.lookup, k, beq_false_of_ne, Ne.symm]

theorem checkSlot_iff {p root second outcome r client opening} :
    (Check.at h (P.checkSlot p root second outcome r client opening)).isSome ↔ P.Allows p (r.score :: r.prompt) ∧
      (Check.at h (P.checkSlotString p root second outcome (r.score :: r.prompt) r.output client)).isSome ∧
      Check.at h (P.readOpening p root second outcome opening) = some (slotNumber client, r.bits) := by
  simp only [HolographicProtocol.checkSlot, Check.at_bind, Check.at_guard]
  by_cases a : P.Allows p (r.score :: r.prompt); swap; · simp [a]
  rcases Check.at h (P.checkSlotString ..) with _ | ⟨⟩; · simp [a]
  rcases Check.at h (P.readOpening ..) with _ | x <;> simp [a]

theorem checkWithoutTexts_iff {C C' b} {π : P.Proof} : (decides (P.checkWithoutMessages C C' b π)).evaluate h = true ↔
    (P.readOpenings (C, C') π [b.opening] false).evaluate h b.slot = some b.bits := by
  simp only [HolographicProtocol.checkWithoutMessages, decides_eq, HolographicProtocol.readOpenings, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  change _ ↔ (Check.at _ _).bind _ = _
  simp only [Check.at_bind, Check.at_guard]
  rcases Check.at _ (P.checkBatch ..) with _ | z; · simp
  simp only [Option.bind_some, ← readOpening_iff]
  rcases Check.at _ (P.readOpening ..) with _ | x <;> simp

theorem checkWithoutTexts_eq {C C' b} {π : P.Proof} : (decides (P.checkWithoutMessages C C' b π)).evaluate h =
    decide ((P.readOpenings (C, C') π [b.opening] false).evaluate h b.slot = some b.bits) :=
  Bool.eq_iff_iff.2 (checkWithoutTexts_iff.trans decide_eq_true_iff.symm)

/-- All checks in one are the test of the score, the check of the texts and the check without texts. -/
theorem checkAll_iff {C C' r} {π : P.Proof} {opening} : (decides (P.checkAll C C' r π opening)).evaluate h = true ↔
    P.Allows π.1 (r.score :: r.prompt) ∧ π.2.2.safeguardCommitment = C' ∧ (P.verify C (r.score :: r.prompt) r.output π).evaluate h = true ∧
      (decides (P.checkWithoutMessages C C' ⟨slotNumber π.2.2.slotString, r.bits, opening⟩ π)).evaluate h = true := by
  obtain ⟨p, key, files⟩ := π
  simp only [HolographicProtocol.checkAll, decides_eq, HolographicProtocol.verify, HolographicProtocol.check,
    HolographicProtocol.checkWithoutMessages, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
  change _ ↔ _ ∧ _ ∧ (Check.at _ _).isSome ∧ _
  simp only [Check.at_bind, Check.at_guard]
  by_cases e : files.safeguardCommitment = C'
  swap; · simp [e]
  subst e
  simp only [if_true, Option.bind_some, true_and]
  rcases Check.at _ (P.checkBatch ..) with _ | z; · simp
  simp only [Option.bind_some, checkSlot_iff]
  rcases Check.at _ (P.readOpening ..) with _ | x <;> simp

theorem evaluate_bothChecks (C C' r) (π : P.Proof) (b) : (P.bothChecks C C' r π b).evaluate h =
    (if π.2.2.safeguardCommitment = C' then (P.acceptedPrompts C r π).evaluate h else [],
      decide ((P.readOpenings (C, C') π [b.opening] false).evaluate h b.slot = some b.bits)) := by
  simp only [HolographicProtocol.bothChecks, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, checkWithoutTexts_eq]

end Statements
