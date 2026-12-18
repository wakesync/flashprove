-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.Table
import Protocol.Queries
noncomputable section
namespace Readable.Direct
twin_structure Queries QueryTerm
twin Queries.offset newCopy queriedOf copiesOf onCopyRows
end Readable.Direct
