-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Plans
import Sets.Fastest.Z
import Consts.Every
open Consts
namespace Fastest256K
noncomputable def layer (i : ℕ) : Bool := keys.all fun k => layerOk Fastest.Z k.2.2.1 ⟨1, k.2.1 / 1, k.1 / 32, false⟩ 4197184 i
#copy layer
end Fastest256K
