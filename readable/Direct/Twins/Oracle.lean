-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.MoreLists
import Protocol.Oracle
noncomputable section
namespace Readable.Direct
instance : Plain Readable.Code := {}
twin_structure Oracle
twin_structure Columns
twin_structure Block
twin_page Protocol.Oracle
end Readable.Direct
