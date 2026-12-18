-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Specs
import KL.Walk
set_option autoImplicit false
namespace Statements

/-! **Test of model blocks.** This program tests a resolved text. Its model blocks are in different integer schemes and only bound sizes from above, in the sense of the implementation, and its decoding rule permits the score without bounds. -/
def testModelBlocks (text : KL.Dsl.Spec) : Bool :=
  (text.families.map (·.scheme)).Nodup ∧ text.decoding.lists 20 ∧
    text.walk.toOption.any fun
      | .menu frame _ => frame.spec = ""
      | _ => false

end Statements
