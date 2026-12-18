-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A table can go into pages before its constraints are known. -/
import Direct.Region
import Direct.Closing
theorem Readable.Direct.housable_base [Setting] {t u : Table.V} (e : t.base = u.base) (h : t.Housable) (c : t.coded = []) : u.Housable :=
  have : u.base.Housable := e ▸ { h with coded := absurd c }; { this with coded := absurd ((congrArg (·.coded) e).symm.trans c) }
