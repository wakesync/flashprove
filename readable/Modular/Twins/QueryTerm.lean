-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Modular.Twins.Table
import Direct.QueryTerm
noncomputable section
namespace Readable.Direct.Mod
inherit_typeM Folded Queries
inheritM Queries.toFolded Folded.sides Queries.g Queries.n Queries.offset
@[denM] theorem den_draws [Setting] {ω} {a : Queries} {b} (h : den ω a b) : den ω a.D (.of b.D) := den_of (Readable.Queries.D.den h)
twin_structureM QueryTerm
end Readable.Direct.Mod
