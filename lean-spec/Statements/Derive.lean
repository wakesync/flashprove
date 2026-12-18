-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Core
import Statements.KeyedArgument
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Committed parts of a model class.** The _committed part_ of a model class for the weights is its model part (`KL.Dsl.Spec.modelAlone`). The committed part for the safeguard also has the constraints without judge models (`KL.Dsl.Spec.inner`). Each contains the file contents of the data files that its model blocks and tokenizers name, and no judge class definition. -/
def Spec.part (s : Spec) (kind : SecretKind) : Spec :=
  let blocks := match kind with
    | .model => []
    | .constraints => s.inner.blocks
  let values := s.families.flatMap (fun x =>
      (x.fields ++ x.variants.flatten).map fun (_, value) => value) ++
    blocks.map (·.tokenizer)
  let names := (values.flatMap (·.parts)).filterMap fun
    | .atom (.file name) => some name | _ => none
  { toSpec := { s.modelAlone with blocks }
    contents := names.filterMap fun name =>
      (s.contents.lookup name).map (name, ·)
    models := [] }

end Statements
