-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the words of a state space mixer. -/
import Dyadic.Twins.Ends
import Protocol.Mixed.Steps
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat
instance : Plain KL.Bf16.Mix.Curve := {}
instance : Plain KL.Bf16.Mix.Turn := {}
twin_structureD Readable.Mixed.Steps
twinD Readable.Mixed.earlier Readable.Mixed.pairs Readable.Mixed.lookingBack Readable.Mixed.bitTable Readable.Mixed.statesOf Readable.Mixed.States.among
twinD Readable.Mixed.curve Readable.Mixed.spelledLog Readable.Mixed.stepLog Readable.Mixed.decay Readable.Mixed.walk Readable.Mixed.steps
end Readable.Direct.Dy
