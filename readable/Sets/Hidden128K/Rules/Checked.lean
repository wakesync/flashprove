-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Cells
import Sets.Hidden128K.Rules.Tables
import Sets.Hidden128K.Rules.Tame
import Sets.Hidden128K.Rules.AtInts
import Sets.Hidden128K.Rules.AtSuper
import Sets.Hidden128K.Rules.AtPick
import Sets.Hidden128K.Rules.AtFarInts
import Sets.Hidden128K.Rules.AtFarSuper
import Sets.Hidden128K.Rules.AtFarPick
import Sets.Hidden128K.Rules.LoneInts
import Sets.Hidden128K.Rules.LoneMixed
import Sets.Hidden128K.Rules.LoneSuper
import Sets.Hidden128K.Rules.LonePick
import Sets.Hidden128K.Rules.N2Ints
import Sets.Hidden128K.Rules.N2Mixed
import Sets.Hidden128K.Rules.N2Super
import Sets.Hidden128K.Rules.N2Pick
import Sets.Hidden128K.Rules.N4Ints
import Sets.Hidden128K.Rules.N4Mixed
import Sets.Hidden128K.Rules.N4Super
import Sets.Hidden128K.Rules.N4Pick
import Sets.Hidden128K.Rules.N8Ints
import Sets.Hidden128K.Rules.N8Mixed
import Sets.Hidden128K.Rules.N8Super
import Sets.Hidden128K.Rules.N8Pick
import Sets.Hidden128K.Rules.N16Ints
import Sets.Hidden128K.Rules.N16Mixed
import Sets.Hidden128K.Rules.N16Super
import Sets.Hidden128K.Rules.N16Pick
open KL KL.Bridge KL.Ends KL.Spec KL.Menu Consts Consts.Class
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Hidden128
attribute [local instance] P D Depth.reach
theorem Lone.checked : suited D Menu.lone = true := suited_of (as_of (by kern) ok' (cells_suit rfl Class.suits) Lone.fitsInts (Ints.cut ownInts_eq readsInts Lone.cutInts) (Mixed.checked ownMixed_eq readsMixed Lone.cutMixed Lone.rest)
  (parted_by atInts_eq (Lone.partedInts onceInts)) (parted_by atSuper_eq (Lone.partedSuper onceSuper)) (parted_by atPick_eq (Lone.partedPick oncePick)) nofun)
theorem N2.reached : reached D ⟨1, 8, 512, false⟩ = true := reached_of (N := ⟨2⟩) (c := cells) rfl rfl (by kern) N2.ok Class.fair (@FarInts.fits _ _ ⟨2⟩ fitsRoom tameFar heated N2.fitsInts) (@FarInts.cut _ _ ⟨2⟩ _ N2.own readsFarInts N2.cutInts)
  (@FarMixed.checked _ ⟨2⟩ _ ownFarMixed_eq readsFarMixed N2.cutMixed N2.rest) (parted_by atFarInts_eq (N2.partedFarInts ((any_deal ⟨2⟩ (c := cells)).1 onceFarInts))) (parted_by atFarSuper_eq (N2.partedFarSuper ((any_deal ⟨2⟩ (c := cells)).2.1 onceFarSuper))) (parted_by atFarPick_eq (N2.partedFarPick ((any_deal ⟨2⟩ (c := cells)).2.2 onceFarPick))) N2.apart
theorem N4.reached : reached D ⟨1, 4, 1024, false⟩ = true := reached_of (N := ⟨4⟩) (c := cells) rfl rfl (by kern) N4.ok Class.fair (@FarInts.fits _ _ ⟨4⟩ fitsRoom tameFar heated N4.fitsInts) (@FarInts.cut _ _ ⟨4⟩ _ N4.own readsFarInts N4.cutInts)
  (@FarMixed.checked _ ⟨4⟩ _ ownFarMixed_eq readsFarMixed N4.cutMixed N4.rest) (parted_by atFarInts_eq (N4.partedFarInts ((any_deal ⟨4⟩ (c := cells)).1 onceFarInts))) (parted_by atFarSuper_eq (N4.partedFarSuper ((any_deal ⟨4⟩ (c := cells)).2.1 onceFarSuper))) (parted_by atFarPick_eq (N4.partedFarPick ((any_deal ⟨4⟩ (c := cells)).2.2 onceFarPick))) N4.apart
theorem N8.reached : reached D ⟨1, 2, 2048, false⟩ = true := reached_of (N := ⟨8⟩) (c := cells) rfl rfl (by kern) N8.ok Class.fair (@FarInts.fits _ _ ⟨8⟩ fitsRoom tameFar heated N8.fitsInts) (@FarInts.cut _ _ ⟨8⟩ _ N8.own readsFarInts N8.cutInts)
  (@FarMixed.checked _ ⟨8⟩ _ ownFarMixed_eq readsFarMixed N8.cutMixed N8.rest) (parted_by atFarInts_eq (N8.partedFarInts ((any_deal ⟨8⟩ (c := cells)).1 onceFarInts))) (parted_by atFarSuper_eq (N8.partedFarSuper ((any_deal ⟨8⟩ (c := cells)).2.1 onceFarSuper))) (parted_by atFarPick_eq (N8.partedFarPick ((any_deal ⟨8⟩ (c := cells)).2.2 onceFarPick))) N8.apart
theorem N16.reached : reached D ⟨1, 1, 4096, false⟩ = true := reached_of (N := ⟨16⟩) (c := cells) rfl rfl (by kern) N16.ok Class.fair (@FarInts.fits _ _ ⟨16⟩ fitsRoom tameFar heated N16.fitsInts) (@FarInts.cut _ _ ⟨16⟩ _ N16.own readsFarInts N16.cutInts)
  (@FarMixed.checked _ ⟨16⟩ _ ownFarMixed_eq readsFarMixed N16.cutMixed N16.rest) (parted_by atFarInts_eq (N16.partedFarInts ((any_deal ⟨16⟩ (c := cells)).1 onceFarInts))) (parted_by atFarSuper_eq (N16.partedFarSuper ((any_deal ⟨16⟩ (c := cells)).2.1 onceFarSuper))) (parted_by atFarPick_eq (N16.partedFarPick ((any_deal ⟨16⟩ (c := cells)).2.2 onceFarPick))) N16.apart

end Hidden128
