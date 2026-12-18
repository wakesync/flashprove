-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Reading
import Sets.Fastest.Data
open KL.Dsl
set_option maxRecDepth 100000
namespace Sets.FastestClassifier
run_cmd Lean.Elab.Command.liftCoreM (Consts.readSpec "fastest" "fastest-classifier" none)
noncomputable def spec : Spec := { _root_.Fastest.spec with blocks }
noncomputable def contents := _root_.Fastest.contents
noncomputable def read : Spec := { _root_.Fastest.bare with blocks, families := _root_.Fastest.bare.families.map fun m => { m with fields := m.fields ++ [("layers", .list _root_.Fastest.layers)] } }
end Sets.FastestClassifier
