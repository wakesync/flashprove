-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceJudgeServe

/-! What a judge's seals ask, under any bytes. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Judges.Framed
open KL KL.Klv KL.Final KL.Spun FlashProve FlashProve.Compiler VerifiableInference
variable {judge : Final.Judge} (formed : judge.FormedOnce)
include formed
theorem pasteAsks (x n frame made cs mode files links) : ((judge.kernel.sealingAt x n frame).paste made cs mode files links).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) := by
  let G := Spun.named (judge.schedules.guarded (judge.settings.meaning judge.schedules judge.layout fun _ => True)) x; have F := Spun.formedNamed x formed.1
  refine SealsApart.paste_asks_of F (fun m => ?_) ..
  have k := SealsApart.leafy (G := G) ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8⟩ ((Says.Judging.checked judge.accepted).1.renamed ..) n G.bareKinds id m
  exact ⟨⟨k.1.1, by rintro _ ⟨⟩; exact k.1.2 _ rfl, k.1.3⟩, k.2.1, by rintro _ ⟨⟩; exact k.2.2 _ rfl⟩
theorem few (x n frame) : ((judge.kernel.sealingAt x n frame).recast (judge.kernel.indexingAt x n frame ()) (.refl (Unit × Tag)) ℕ).Asks (2 ^ 53) (5 * 2 ^ 47 + 4) := by
  obtain ⟨c, calls, -⟩ := Says.Judging.checked judge.accepted; have n := (judge.kernel.named x).index.length_pieces; have F := Spun.formedNamed x formed.1
  replace calls : (judge.kernel.named x).queries + (judge.kernel.named x).guard.queries + 2 * (judge.kernel.named x).index.counts.sum ≤ 2 ^ 48 := calls
  exact Paths.Sealing.asks (FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_indexer F _ _) (by omega)))
    fun _ _ _ _ _ => FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_paste F _ _ _ _ (c.renamed x.bound x.guardBound x.frame x.guardFrame x.describe).passes ..)
      (by show 2 * ((judge.kernel.named x).queries + (judge.kernel.named x).guard.queries + 2 * (judge.kernel.named x).index.counts.sum) + _ + _ ≤ _; omega))
end Proofs.Judges.Framed
