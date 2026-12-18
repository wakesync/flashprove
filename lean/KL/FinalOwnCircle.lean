-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnCircle.lean: steps under 5 with common roots, where each member, root and bond fills its tables by a rule of its own. -/
import KL.GlueWheel
import KL.GlueRideTroupe
import KL.FinalOwn
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
namespace Circle
variable (J : Circle)
abbrev wheel : Wheel := ⟨J.n, J.m, J.k, (J.member · |>.base), (J.member · |>.plans), (J.member · |>.Places), (J.member · |>.budget), J.memberOf, J.rootOf, J.guard, (J.tie · |>.bound), J.maker⟩
end Circle
end KL.Final
