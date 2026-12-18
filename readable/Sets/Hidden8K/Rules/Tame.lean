-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Rules.Tables
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden8
attribute [local instance] P D Depth.reach
theorem ownInts_eq : Ints.owned = ownInts := by brisk
theorem ownMixed_eq : Mixed.owned = ownMixed := by brisk
theorem tameInts : Sized.tame = true := Ints.tame (by by_layers)
theorem readsInts : Sized.once.reads Sized.onceKeys Ints.boundData = true := reads_all (layered (by brisk) fun i _ => three (p := fun i => (Sized.onceAt i).reads _ _ = true) (by brisk) (by brisk) (by any_layer) i)
theorem readsMixed : Super.Hybrid.once.reads Super.Hybrid.onceKeys [] = true := reads_all (layered (by brisk) fun i _ => (show ∀ j, (mixedAt (j + 1)).reads _ _ = true by any_layer) i)
theorem ok : Menu.ok (families D) = true := by brisk
theorem apart : Menu.apart (families D) := by brisk
theorem ownWide_eq : Class.Wide.owned = ownWide := by brisk
theorem tameWide : Broad.tame = true := Class.Wide.tame (by by_layers) (by brisk)
theorem readsWide : Broad.once.reads Broad.onceKeys Broad.onceData = true := reads_all (List.forall_mem_map.2 fun i _ => three (p := fun i => (Broad.onceAt i).reads _ _ = true) (by brisk) (by brisk) (by any_layer) i)
end Hidden8
