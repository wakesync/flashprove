-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the half with several experts. -/
import Dyadic.Twins.Ends
import Protocol.Mixed.Experts
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat
twinD Readable.Mixed.rank Readable.Mixed.squared Readable.Mixed.experts
end Readable.Direct.Dy
