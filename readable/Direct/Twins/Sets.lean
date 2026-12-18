-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of the page on sets, as far as it needs no prover. -/
import Direct.Twins.Sumcheck
import Protocol.Sets
noncomputable section
namespace Readable.Direct
instance : Plain Readable.Values := {}
instance : Plain Member := {}
twin_structure Products SetPoints
twin Products.summand Products.lowered Products.onPoint Products.onRow Products.onLeaf Values.points drawPoints Products.whole
twin Products.claimBits Member.trees Products.apart Products.onEntries SetPoints.less
end Readable.Direct
