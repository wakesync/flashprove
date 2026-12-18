-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Attention. -/
import Direct.Twins.Norm
import Protocol.Attention
noncomputable section
namespace Readable.Direct
open Model
twin_structure Common Projected Attended
twin swapping Common.rotated Common.opened headWeights headSums rounded project laterKeys cells scoreCells underCeiling rowWords
twin lowered average attention
end Readable.Direct
