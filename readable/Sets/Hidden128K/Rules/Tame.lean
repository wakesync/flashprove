-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem ownInts_eq : Ints.owned = ownInts := by brisk
theorem ownMixed_eq : Mixed.owned = ownMixed := by brisk
theorem tameInts : Sized.tame = true := Ints.tame (by by_layers)
theorem readsInts : Sized.once.reads Sized.onceKeys Ints.boundData = true := reads_all (layered (by brisk) fun i _ => three (p := fun i => (Sized.onceAt i).reads _ _ = true) (by brisk) (by brisk) (by any_layer) i)
theorem readsMixed : Super.Hybrid.once.reads Super.Hybrid.onceKeys [] = true := reads_all (layered (by brisk) fun i _ => (show ∀ j, (mixedAt (j + 1)).reads _ _ = true by any_layer) i)
theorem ok : Menu.ok (families D) = true := by brisk
theorem apart : Menu.apart (families D) := by brisk
theorem ok' : Menu.ok (nearby D) = true := by brisk
theorem apart' : Menu.apart (nearby D) := by brisk
theorem ownFarMixed_eq : FarMixed.owned = ownFarMixed := by brisk
theorem heated : (List.range (Menu.layers + 1)).all FarInts.heated = true := by brisk
theorem readsFarInts : (Reach.Int.once cells).reads (Reach.Int.onceKeys cells) Ints.boundData = true := reads_all (headed (reads_all (layered (by brisk) fun i _ => three (p := fun i => (@Sized.onceAt Reach.far (Reach.Int.dial cells) i).reads _ _ = true) (by brisk) (by brisk) (by any_layer) i)) (by brisk))
theorem readsFarMixed : Super.Hybrid.Far.once.reads Super.Hybrid.onceKeys [] = true := reads_all (layered (by brisk) fun i _ => (show ∀ j, (farAt (j + 1)).reads _ _ = true by any_layer) i)
theorem tameFar : @Sized.tame Reach.far (Reach.Int.dial cells) _ = true := @Ints.tame _ Reach.far (Reach.Int.dial cells) (by by_layers)
theorem fitsRoom : @Sized.fits Reach.far (Reach.Int.dial cells) _ Reach.room = true := ranged (three (by brisk) (by brisk) (by any_layer))
end Hidden128
