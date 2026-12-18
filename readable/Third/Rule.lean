-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The attribute den marks the rules that twins are made of. -/
import Lean
open Lean
namespace Readable.Direct.Thd
initialize denRules : SimpleScopedEnvExtension (Name × Name) (Std.HashMap Name (Array Name)) ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun m (h, r) => m.alter h fun l => some (#[r] ++ l.getD #[]) }
initialize registerBuiltinAttribute { name := `denT, descr := "a rule for twins", add := fun r _ kind => do
  denRules.add (((← getConstInfo r).type.getForallBody.getArg! 5).getAppFn.constName!, r) kind }
end Readable.Direct.Thd
