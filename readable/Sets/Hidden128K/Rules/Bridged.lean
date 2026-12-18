-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Among
import Sets.Hidden128K.Rules.Tables
import Sets.Hidden128K.Rules.ZeroA
import Sets.Hidden128K.Rules.ZeroB
import Sets.Hidden128K.Rules.Within
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
run_cmd Lean.Elab.Command.liftCoreM do let l := [common (nearby D), super.once]; inParts `Hidden128 "nearZero" (l.map (·.zero)); inParts `Hidden128 "nearWithin" (l.map (·.within))
theorem near_0 : common (nearby D) = ⟨nearZero_0.flatten, [], nearWithin_0.flatten⟩ := rules_eq (by brisk) (by brisk) (by brisk)
theorem near_1 : super.once = ⟨nearZero_1.flatten, [], nearWithin_1.flatten⟩ := rules_eq (halves 1280 5 (by brisk) (by brisk)) (by brisk) (by brisk)
theorem far_0 : common (families D) = ⟨bodyZero_0.flatten, [], bodyWithin_0.flatten⟩ := rules_eq (.trans (by kern) zero_0) (by brisk) (.trans (by kern) within_0)
theorem far_1 : (@Reach.super _ ⟨2⟩).once = ⟨bodyZero_2.flatten, [], bodyWithin_2.flatten⟩ := rules_eq (.trans (by kern) zero_2) (by brisk) (.trans (by kern) within_2)
theorem absent_eq : Reach.absent.once = ⟨bodyZero_3.flatten, [], bodyWithin_3.flatten⟩ := rules_eq absent_zero (by kern) absent_within
theorem absent_reads : Reach.absent.once.reads Reach.absent.onceKeys [] = true := by rw [absent_eq]; brisk
theorem bridged : suited D Menu.lone → Menu.apart (nearby D) → Menu.bridged D := bridged_of (by rw [near_0, far_0]; brisk) (by rw [near_1, far_1]; brisk) 
  (by rw [near_0, far_0]; exact among_cut 1000 571 (by brisk) (among_cut 1000 569 (by brisk) (among_cut 1000 533 (by brisk) (among_cut 1000 622 (by brisk) (among_cut 1000 641 (by brisk) (by brisk))))))
  (by rw [near_1, far_1]; exact among_cut 1000 981 (by brisk) (among_cut 1000 982 (by brisk) (among_cut 1000 1000 (by brisk) (among_less (by brisk))))) (by rw [absent_eq]; brisk)
end Hidden128
