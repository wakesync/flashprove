-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a layer and of the ends in bf16. -/
import Dyadic.Twins.Site
import Dyadic.Twins.Head
import Protocol.Floats.Ends
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat
twin_structureD Normed Tiles
twinD Readable.Model.laterKeys Site.nearest Readable.Bfloat.read Normed.tensor Readable.Bfloat.norm Readable.Bfloat.tiles Readable.Bfloat.turned Readable.Bfloat.attention route gated
twinD Readable.Bfloat.layer plainLayer Readable.Bfloat.probed limbs carried logit Readable.Bfloat.report answers margins Readable.Bfloat.judge
end Readable.Direct.Dy
