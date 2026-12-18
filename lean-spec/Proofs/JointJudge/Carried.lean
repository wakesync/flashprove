-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalJointHallCheck
import Proofs.Formats.Planned
import Proofs.Judges.Protocol

open scoped Proofs.Conditions

/-! Under one frame, the weights of checked files are a judge's. -/

namespace Proofs.JointJudge
open Statements Proofs.Judges

theorem judge_carried (files : ParsedVerifierDescription) [files.Faithful] (J : Judge) (same : files.iop.weights.label = J.iop.weights.label)
    (noCollision : let a := KL.Bridge.reading (files.contents 0).schedules (files.contents 0).layout false
      let b := KL.Bridge.reading J.contents.schedules J.contents.layout false
      KL.Bridge.hexDigest a = KL.Bridge.hexDigest b → a = b)
    (w : files.iop.Weights) : ∃ v : J.iop.Weights, arrayOf v.1 = arrayOf w.1 := by
  obtain ⟨v, e⟩ := KL.Final.Judge.carried (files.rooms.setup 0) (src J) same noCollision ((files.weightsEquiv w).at 0)
  exact ⟨(weightsEquiv J).symm v, (congrArg Subtype.val (weightsOf_symm J v)).trans e⟩

end Proofs.JointJudge
