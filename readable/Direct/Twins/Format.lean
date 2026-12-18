-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.Sheet
import Direct.RelationTwin
import Protocol.Format
noncomputable section
namespace Readable.Direct
instance plainValues : Plain Readable.Values := {}
instance plainCoding : Plain KL.Ten.Coding := {}
instance plainHeads : Plain KL.Ten.Heads := {}
instance plainBlock : Plain KL.Ten.Block := {}
instance plainCap : Plain KL.Ints.Cap := {}
twin_structure Format
twin Tensor.written Format.member Format.rule Format.limbs Format.number Format.notNegative Format.between
twin Format.ranged Format.short Format.withinReach Format.model Format.figures Format.safeguards
end Readable.Direct
