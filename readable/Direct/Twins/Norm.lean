-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Norm. -/
import Direct.Twins.Seating
import Protocol.Norm
noncomputable section
namespace Readable.Direct
open Model
instance : Plain KL.Ten.Norm := {}
instance : Plain KL.Ten.Coding := {}
instance : Plain KL.Ten.Heads := {}
instance : Plain KL.Ten.Soft := {}
instance : Plain KL.Ten.Half := {}
instance : Plain KL.Ten.Group := {}
instance : Plain KL.Ten.Router := {}
instance : Plain KL.Ten.Block := {}
instance : Plain KL.Ints.Curve := {}
instance : Plain KL.Ints.Cells := {}
instance : Plain KL.Ints.Plane := {}
twin_structure Model.Stream Model.Inner
twin byToken Model.words Model.clamp Model.gates curveRules encoded normWords Model.middle outerNorm innerNorm
end Readable.Direct
