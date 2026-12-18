-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardGuardEarly.lean: an equation for the decks with all copies of the weights shown at the start. -/
import KL.YardGuard
import KL.YardModel
import KL.YardEarly
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Star Kits Keys
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail}
theorem early_eq (x z : Y.Secrets) (any) : (drafting x z).early z.2 any z.1 .done = earlyAt x z any := by
  have mk {S l c c' t a} (e : c = c') : (Star.Layer.mk (I := Y.facing (Unit × (Fin Y.size → Y.Print))) S l c t).world a = (Star.Layer.mk S l c' t).world a := by rw [e]
  refine mk (funext₂ fun s ⟨move, l⟩ => congrArg (RandomizedOracleAlgorithm.bind · _) ?_)
  obtain ⟨i, move⟩ | i := move <;> simp only [Deck.layer, drafting, layerBy, Ground.turnWith, Stand.turn]
  · rcases s.1.1.1.site i with _ | ⟨t, y, o⟩; · rfl
    rcases s.1.1.1.late _ with _ | ν; · rfl
    dsimp only; split; swap; · rfl
    cases move <;> simp only [Ride.assoc] <;> rfl
  split; swap; · rfl
  simp only [Ride.assoc]; rfl
end FlashProve.Compiler.Yard
