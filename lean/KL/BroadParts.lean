-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadParts.lean: the family wide in the class -b-wide. -/
import KL.MenuLean
import KL.BroadBody
namespace KL.Menu
open Spec
attribute [local instance] Depth.reach
variable [Depth]
def broadParts : Parts := Broad.family.placing ⟨true, ["curve/ends", "head/eye"], 16, "mask/wide/dense", [], ("second_down", 1, 255) :: grouped "" 0 255 ["loudness", "peaks"], fun _ => none⟩
def broad : Family := Broad.family.inParts broadParts [] [(Parts.part, "wide_dense"), (Parts.group, "wide_dense_groups")]
end KL.Menu
