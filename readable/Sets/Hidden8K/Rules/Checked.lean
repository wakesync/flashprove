-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Cells
import Sets.Hidden8K.Rules.Tables
import Sets.Hidden8K.Rules.Tame
import Sets.Hidden8K.Rules.AtInts
import Sets.Hidden8K.Rules.AtSuper
import Sets.Hidden8K.Rules.AtPick
import Sets.Hidden8K.Rules.AtWide
import Sets.Hidden8K.Rules.LoneInts
import Sets.Hidden8K.Rules.LoneMixed
import Sets.Hidden8K.Rules.LoneSuper
import Sets.Hidden8K.Rules.LonePick
import Sets.Hidden8K.Rules.LoneWide
import Sets.Hidden8K.Rules.K1Ints
import Sets.Hidden8K.Rules.K1Mixed
import Sets.Hidden8K.Rules.K1Super
import Sets.Hidden8K.Rules.K1Pick
import Sets.Hidden8K.Rules.K1Wide
import Sets.Hidden8K.Rules.K4Ints
import Sets.Hidden8K.Rules.K4Mixed
import Sets.Hidden8K.Rules.K4Super
import Sets.Hidden8K.Rules.K4Pick
import Sets.Hidden8K.Rules.K4Wide
import Sets.Hidden8K.Rules.K8Ints
import Sets.Hidden8K.Rules.K8Mixed
import Sets.Hidden8K.Rules.K8Super
import Sets.Hidden8K.Rules.K8Pick
import Sets.Hidden8K.Rules.K8Wide
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden8
attribute [local instance] P D Depth.reach
theorem Lone.checked : checked D Menu.lone = true := checked_of (as_of (by kern) ok (cells_suit rfl Class.suits) Lone.fitsInts (Ints.cut ownInts_eq readsInts Lone.cutInts) (Mixed.checked ownMixed_eq readsMixed Lone.cutMixed Lone.rest)
  (parted_by atInts_eq (Lone.partedInts onceInts)) (parted_by atSuper_eq (Lone.partedSuper onceSuper)) (parted_by atPick_eq (Lone.partedPick oncePick)) fun _ => ⟨(parted_by atWide_eq (Lone.partedWide onceWide)), Lone.fitsWide, tameWide, Class.Wide.cut ownWide_eq readsWide Lone.cutWide⟩)
theorem K1.checked : checked D ⟨8, 36, 32, true⟩ = true := checked_of (as_of (by kern) ok (cells_suit rfl Class.suits) K1.fitsInts (Ints.cut ownInts_eq readsInts K1.cutInts) (Mixed.checked ownMixed_eq readsMixed K1.cutMixed K1.rest)
  (parted_by atInts_eq (K1.partedInts onceInts)) (parted_by atSuper_eq (K1.partedSuper onceSuper)) (parted_by atPick_eq (K1.partedPick oncePick)) fun _ => ⟨(parted_by atWide_eq (K1.partedWide onceWide)), K1.fitsWide, tameWide, Class.Wide.cut ownWide_eq readsWide K1.cutWide⟩)
theorem K4.checked : checked D ⟨8, 6, 128, true⟩ = true := checked_of (as_of (by kern) ok (cells_suit rfl Class.suits) K4.fitsInts (Ints.cut ownInts_eq readsInts K4.cutInts) (Mixed.checked ownMixed_eq readsMixed K4.cutMixed K4.rest)
  (parted_by atInts_eq (K4.partedInts onceInts)) (parted_by atSuper_eq (K4.partedSuper onceSuper)) (parted_by atPick_eq (K4.partedPick oncePick)) fun _ => ⟨(parted_by atWide_eq (K4.partedWide onceWide)), K4.fitsWide, tameWide, Class.Wide.cut ownWide_eq readsWide K4.cutWide⟩)
theorem K8.checked : checked D ⟨8, 2, 256, true⟩ = true := checked_of (as_of (by kern) ok (cells_suit rfl Class.suits) K8.fitsInts (Ints.cut ownInts_eq readsInts K8.cutInts) (Mixed.checked ownMixed_eq readsMixed K8.cutMixed K8.rest)
  (parted_by atInts_eq (K8.partedInts onceInts)) (parted_by atSuper_eq (K8.partedSuper onceSuper)) (parted_by atPick_eq (K8.partedPick oncePick)) fun _ => ⟨(parted_by atWide_eq (K8.partedWide onceWide)), K8.fitsWide, tameWide, Class.Wide.cut ownWide_eq readsWide K8.cutWide⟩)

end Hidden8
