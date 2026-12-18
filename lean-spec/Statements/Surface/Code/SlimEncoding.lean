-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Encodings
/-! Encodings with their role in the type. -/
set_option autoImplicit false
namespace Statements

@[reducible] def Encoding.as {Secret} (S : Encoding Secret) (role : Surface.Role) : Surface.Encoding role Secret := { S with }
@[reducible] def Surface.Encoding.old {role Secret} (S : Surface.Encoding role Secret) : Statements.Encoding Secret := { S with }
@[reducible] def Committer.as {Secret} {S : Encoding Secret} (c : Committer S) (role : Surface.Role) : Surface.Committer (S.as role) := { c with }
@[reducible] def Surface.Committer.old {role Secret} {S : Surface.Encoding role Secret} (c : Surface.Committer S) : Statements.Committer S.old := { c with }
@[reducible] def Surface.Role.flag : Surface.Role → Bool | .weights => false | .safeguard => true

end Statements
