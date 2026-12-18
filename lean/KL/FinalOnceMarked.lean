-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceMarked.lean: statements 4 and 5 under keys survive returns to earlier states with renewals, for a setup, rooms and kits, for clients alone: no bit check is answered.
The count of turns and the PRF keys' record of names aren't put back; a real restore keeps them only if the service's marks lie outside the restored state, which no program checks. -/
import KL.Marked
import KL.FinalOnceDrawn
import KL.FinalOnceRooms
import KL.FinalOnceKits
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- A state of the same copy is taken back, and any state before a link within the budget; the turns stand. Else the return is refused. -/
theorem marksTake {I : Interface} {F : Type} (S : LinkingService I F) (budget : LinkBudget) (old now : (S.within budget).State) (move requests) :
    (Marks.within S budget).mend (some (move, requests)) old now = if old.1.count .link = now.1.count .link ∨ move = none ∧ budget.Allows now.1 move then some (now.1, old.2) else none :=
  if_congr (or_congr_right ⟨fun ⟨⟨_, e⟩, a⟩ => by cases e; exact ⟨rfl, a⟩, fun ⟨e, a⟩ => by cases e; exact ⟨⟨_, rfl⟩, a⟩⟩) rfl rfl
end KL.Final
