-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden.Filed
import Sets.Hidden8K.Spec
open KL.Dsl Consts
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Sets.Hidden8K
theorem filed : readFiles Hidden.data = contents ∧ Hidden.data.map fileDigest = spec.files.eraseDups := ⟨Hidden.filed.1.trans (by kern), Hidden.filed.2.trans (by quick)⟩
end Sets.Hidden8K
