-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.Twins
import Statements.Surface.Published
import Statements.Surface.Code.Classes
import Statements.Surface.Code.SlimIop
/-! From the types that the proofs use to those of the page, which have fewer fields. -/
set_option autoImplicit false
noncomputable section
namespace Statements

@[reducible] def ExplicitProtocol.slim {claim} (P : ExplicitProtocol claim) : Surface.ExplicitProtocol :=
  ⟨⟨claim.definition, claim.contents⟩, P.iop.slim, P.model, P.constraints, {H | ∃ x ∈ P.provers, H = x.provers.joining x.join}⟩
def Surface.ProtocolName.old : Surface.ProtocolName → Published
  | .fastest => .fastest
  | .fastestPacked => .fastestPacked
  | .fastestQuiet => .fastestQuiet
  | .fastestClassifier => .fastestClassifier
  | .fastestTo8K => .fastest8K
  | .fastestPackedTo8K => .fastest8KPacked
  | .fastestClassifierTo8K => .fastest8KClassifier
  | .fastestTo256K => .fastest256K
  | .bf16 => .bf16
  | .bf16Packed => .bf16Packed
  | .bf16Classifier => .bf16Classifier
  | .bf16To8K => .bf168K
  | .bf16PackedTo8K => .bf168KPacked
  | .bf16ClassifierTo4K => .bf164KClassifier
  | .bf16To128K => .bf1616K128KTotals
  | .bf16To128KRestricted => .bf1616K128K
  | .bf16Alone => .bf16Alone
  | .bf16AloneTo8K => .bf168KAlone
  | .hiddenBf16 => .hiddenBf16
  | .hiddenBf16To8K => .hiddenBf168K
  | .hidden => .hidden
  | .hiddenTo8K => .hidden8K
  | .hiddenTo128K => .hidden128K
abbrev Surface.ProtocolName.modelClass (name : Surface.ProtocolName) : Surface.ModelClass := Surface.publishedClasses name.claim.className
abbrev Surface.ProtocolName.spec (name : Surface.ProtocolName) : KL.Dsl.Spec := name.old.claim.spec

end Statements
