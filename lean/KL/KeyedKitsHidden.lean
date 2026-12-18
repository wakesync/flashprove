-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsHidden.lean: zero knowledge of the kits of KL/KeyedKitsBeside. -/
import KL.KeyedKitsBeside
import KL.KeyedKitsHides
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (ZeroKnowledge renewing)
open scoped ENNReal Classical
variable [Lifetime] {J : Final.Beside}
namespace Proof
variable (rule : Rule J) (weights : J.Weights) (safeguards : Safeguards J)
/-- Tables that serve as the routines do at these secrets. -/
abbrev tables : J.Tables := Final.Beside.Proof.adopting (rule.routines weights safeguards) (rule.fit weights safeguards)
abbrev staff (kit) := ((J.site kit).provider.taking (tables rule weights safeguards kit)).toStaff
end Proof
end KL.Keyed.Beside
