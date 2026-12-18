-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Digests
import Statements.Requests
import KL.Entry
set_option autoImplicit false
namespace Statements

/-! **The prompt of a client record.** The _prompt_ of a client record (`KL.Entry.Own`) at a score number $c$ consists of $c$, the first $32$ bytes of the client record's seed as eight little-endian values of $4$ bytes each (`number`), its temperature and its prompt tokens. -/
def recordPrompt (r : KL.Entry.Own) (c : ℕ) : List Token :=
  let seed := (List.range 8).map fun i =>
    number ((r.seed.toList.drop (4 * i)).take 4)
  c :: seed ++ r.temperature :: r.prompt

end Statements
