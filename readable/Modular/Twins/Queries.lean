-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Modular.TensorTwin
import Modular.Twins.QueriesClose
noncomputable section
namespace Readable.Direct.Mod
instance [Setting] : Sem IndexState Unit := ⟨fun _ _ _ => True, fun _ => id⟩
@[denM] theorem den_indexState [Setting] {ω a b c} : den ω (IndexState.mk a b c) () := trivial
twin_structureM QueryState
twinM defer closeQueries
end Readable.Direct.Mod
