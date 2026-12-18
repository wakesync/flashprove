-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Hiding/Gadgets. -/
import Direct.RelationTwin
import Protocol.Hiding.Gadgets
noncomputable section
namespace Readable.Direct
open Model Menu Hybrid
instance hybridPieces : Plain KL.Nemotron.Pieces := {}
instance hybridRun : Plain KL.Super.Run := {}
instance hybridSilu : Plain KL.Super.Silu := {}
instance hybridDoubling : Plain KL.Super.Doubling := {}
instance hybridLower : Plain KL.Super.Lower := {}
instance hybridCurve : Plain KL.Super.Curve := {}
instance hybridCut : Plain KL.Super.Cut := {}
instance hybridBox : Plain KL.Super.Box := {}
instance hybridCode : Plain KL.Super.Code := {}
twin_page Protocol.Hiding.Gadgets
end Readable.Direct
