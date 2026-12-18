-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of the descent. -/
import Modular.Numbers
import Direct.Twins.Descent
import Modular.Twins.Defer
import Modular.Unmade
import Prover.Modular.Mind
import Modular.Quiet
noncomputable section
namespace Readable.Direct.Mod
twin_structureM RowValues
section
variable [Setting] {ω : World}
instance : Sem Binary Unit := ⟨fun _ _ _ => True, fun _ => id⟩
instance : Sem Stages (Assoc ℕ (List RowValues.V)) := ⟨fun ω a => den ω a.rowValues, Sem.mono⟩
@[denM] theorem den_stages {a x y b c d e f g h i j k l} : den ω x y → den ω (Stages.mk a x b c d e f g h i j k l) y := id
@[denM] theorem den_rowsOf {a : Stages} {b} : den ω a b → den ω a.rowValues b := id
@[denM] theorem den_binary {a b c d e f g h i j} : den ω (Binary.mk a b c d e f g h i j) () := trivial
/-- A late claim has no copies, and no commitment takes its terms. -/
instance : Sem Ruled Empty := ⟨fun _ _ _ => False, fun _ => id⟩
instance : Sem Registered Empty := ⟨fun _ _ _ => False, fun _ => id⟩
instance : Sem Readable.Tree Empty := ⟨fun _ _ _ => False, fun _ => id⟩
@[denM] theorem den_tree : den ω Registered.tree Empty.elim := nofun
@[denM] theorem den_treeClaim : den ω Readable.Tree.claim Empty.elim := nofun
@[denM] theorem den_takeRows : den ω takeRows Empty.elim := nofun
end
twin_structureM Descent Move
end Readable.Direct.Mod
