-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Cells
import Sets.Hidden.Rules.Tables
import Sets.Hidden.Rules.Tame
import Sets.Hidden.Rules.AtInts
import Sets.Hidden.Rules.AtSuper
import Sets.Hidden.Rules.AtPick
import Sets.Hidden.Rules.AtWide
import Sets.Hidden.Rules.LoneInts
import Sets.Hidden.Rules.LoneMixed
import Sets.Hidden.Rules.LoneSuper
import Sets.Hidden.Rules.LonePick
import Sets.Hidden.Rules.LoneWide
import Sets.Hidden.Rules.K1Ints
import Sets.Hidden.Rules.K1Mixed
import Sets.Hidden.Rules.K1Super
import Sets.Hidden.Rules.K1Pick
import Sets.Hidden.Rules.K1Wide
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden
attribute [local instance] P D Depth.reach
theorem Lone.checked : checked D Menu.lone = true := checked_of (as_of (by kern) ok (cells_suit rfl Class.suits) Lone.fitsInts (Ints.cut ownInts_eq readsInts Lone.cutInts) (Mixed.checked ownMixed_eq readsMixed Lone.cutMixed Lone.rest)
  (parted_by atInts_eq (Lone.partedInts onceInts)) (parted_by atSuper_eq (Lone.partedSuper onceSuper)) (parted_by atPick_eq (Lone.partedPick oncePick)) fun _ => ⟨(parted_by atWide_eq (Lone.partedWide onceWide)), Lone.fitsWide, tameWide, Class.Wide.cut ownWide_eq readsWide Lone.cutWide⟩)
theorem K1.checked : checked D ⟨8, 36, 32, true⟩ = true := checked_of (as_of (by kern) ok (cells_suit rfl Class.suits) K1.fitsInts (Ints.cut ownInts_eq readsInts K1.cutInts) (Mixed.checked ownMixed_eq readsMixed K1.cutMixed K1.rest)
  (parted_by atInts_eq (K1.partedInts onceInts)) (parted_by atSuper_eq (K1.partedSuper onceSuper)) (parted_by atPick_eq (K1.partedPick oncePick)) fun _ => ⟨(parted_by atWide_eq (K1.partedWide onceWide)), K1.fitsWide, tameWide, Class.Wide.cut ownWide_eq readsWide K1.cutWide⟩)

end Hidden
