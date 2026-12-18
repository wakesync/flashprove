-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Iop.Files

/-! What a yes of the page's verifier says at once. -/

noncomputable section
namespace Proofs.Iop
open Statements
variable {α β : Type} {h : Hash}

theorem check_bind {x : Check α} {f : α → Check β} {r} (e : Check.at h (x >>= f) = some r) :
    ∃ a, Check.at h x = some a ∧ Check.at h (f a) = some r := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans e)

theorem reading_bind {x : Reading α} {f : α → Reading β} {file r} (e : Reading.at h (x >>= f) file = some r) :
    ∃ a, Reading.at h x file = some a ∧ Reading.at h (f a.1) a.2 = some r := Option.bind_eq_some_iff.1 ((Reading.at_bind ..).symm.trans e)

theorem reading_whole {x : Reading α} {file r} (e : Check.at h (Reading.whole file x) = some r) : ∃ a, Reading.at h x file = some a := by
  rw [Reading.at_whole] at e
  cases k : Reading.at h x file
  · rw [k] at e; cases e
  · exact ⟨_, rfl⟩

theorem of_verify {P : HolographicProtocol} {C x y} {proof : P.Proof} (yes : (P.verify C x y proof).evaluate h = true) :
    ∃ root second outcome slot mask,
      Check.at (ruledHash h) (P.checkBatch proof.1 proof.2.1 (C, proof.2.2.safeguardCommitment) proof.2.2) = some (root, second, outcome) ∧
      P.acceptsSlot proof.1 second outcome.1 slot mask x y := by
  obtain ⟨p, key, f⟩ := proof
  simp only [HolographicProtocol.verify, evaluate_workRuled, HolographicProtocol.check, HolographicProtocol.checkSlotString, DeterministicAlgorithm.evaluate_bind,
    DeterministicAlgorithm.evaluate_pure, Option.isSome_iff_exists] at yes
  obtain ⟨u, yes⟩ := yes
  obtain ⟨⟨root, second, outcome, last⟩, batch, e⟩ := check_bind yes
  clear yes
  obtain ⟨_, k⟩ := reading_whole e
  clear e
  iterate 12 (replace k := reading_bind k; obtain ⟨_, -, k⟩ := k)
  classical
  exact ⟨root, second, (outcome, last), _, _, batch, (Option.ite_none_right_eq_some.1 ((Reading.at_guard ..).symm.trans k)).1⟩

/-- No proof is accepted without the weights' one-time proof. -/
theorem setup_of_verify {P : HolographicProtocol} {C x y} {proof : P.Proof} (yes : (P.verify C x y proof).evaluate h = true) :
    proof.2.2.weights.commitString ≠ [] := by
  obtain ⟨_, _, _, _, _, a, -⟩ := of_verify yes
  obtain ⟨_, -, b⟩ := check_bind a
  obtain ⟨_, -, b⟩ := check_bind b
  obtain ⟨_, c, -⟩ := check_bind b
  obtain ⟨_, -, c⟩ := check_bind c
  obtain ⟨_, d, -⟩ := check_bind c
  obtain ⟨_, e⟩ := reading_whole d
  obtain ⟨_, e, -⟩ := reading_bind e
  obtain ⟨_, k, -⟩ := reading_bind e
  intro empty
  simp [empty] at k

end Proofs.Iop

/-- An accepted request is one that the proof's room takes. -/
theorem Statements.ParsedVerifierDescription.valid_of_verify {scope} (files : ParsedVerifierDescription scope) {h C x y} {proof : files.iop.Proof}
    (yes : (files.iop.verify C x y proof).evaluate h = true) :
    (batchShapeOf (files.contents proof.1.1).schedules (files.sharedSlots proof.1.1)).WellFormedFor (request x y) ∧
      (KL.Ends.request x y).Valid (files.contents proof.1.1).schedules.terms := by
  obtain ⟨_, _, _, _, _, -, -, -, own, m, -⟩ := Proofs.Iop.of_verify yes
  classical
  have takes := (Option.ite_none_right_eq_some.1 m).1
  exact ⟨takes, (PlacementEq.takes_iff (KL.Final.Proof.question (files.rooms.setup proof.1.1)) _ x y).2 takes⟩
