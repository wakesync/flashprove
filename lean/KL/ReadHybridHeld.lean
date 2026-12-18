-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadHybridHeld.lean: the network of Super's family in the weights of a class, for any batch. -/
import KL.ReadHybridSame
import KL.CardsSaysMenu
namespace KL.Eval.Hybrid
open KL.Menu (Depth Chosen superParts pickParts tokens)
open Says.Menu (view heldNear heldFar meaning)
attribute [-instance] KL.Menu.Depth.plain
variable [Depth]
/-- **The network that the class's tensors hold**, if Super's family is on. -/
def opened (context : ℕ) (w : Spec.Tensors) : Network scheme :=
  if Depth.far then let y := Reach.superParts.seen (Reach.pickParts.seen w); read true (Super.Hybrid.Far.shapeOf y) y tokens context w
  else let y := view superParts (view pickParts w); read false (Super.Hybrid.shapeOf y) y tokens context w
variable {D : Llama.Dial} {B q w fs G}
theorem ended (F : ((Menu.lined D Ends.oneSlot).at B q).Format w) (C : Chosen (Menu.families D) w G) : Ended ((Menu.lined D Ends.oneSlot).at B q) w :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun v lt => by have := (F.2 v lt).1.1 rfl; omega, Says.Menu.some_layer C F.1.1.1⟩
theorem same_held {M} (E : Ended M w) (n : M.vocabulary = tokens) (far : Depth.far → D.cells.isSome) (on : (Says.Menu.held D M w).2 matches .hybrid _ | .distant _) (context L rows) :
    Same ((opened context w).run L) (meaning (Says.Menu.held D M w).1 (Says.Menu.held D M w).2) rows 0 := by
  unfold opened Says.Menu.held at *; rw [← n]; split <;> rename_i k <;> simp only [k, if_true, if_false, Bool.false_eq_true] at on ⊢
  · obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (far k); simp only [e, Option.elim, heldFar] at on ⊢; split_ifs at on ⊢; exact same_far E ..
  simp only [Option.elim, heldNear] at on ⊢; split_ifs at on ⊢; exact same_near E ..
end KL.Eval.Hybrid
