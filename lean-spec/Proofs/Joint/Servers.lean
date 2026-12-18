-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftJudgeService
import Proofs.Framing.JudgeCosts
import Proofs.Joint.Defs
import Proofs.Sites.Main

open scoped Proofs.Conditions

/-! Each server alone: it serves, and makes few queries. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Sites
variable {n : ℕ} {V : Installation n} (c : Fin (V.coServices.last + 1)) (y : V.Secrets)

theorem server_serves [V.Total] (t asks) : ∀ i, HoldsInEveryRun (batchProverOf c y i) ⟨fun mode => (V.limits y 0).admits ⟨i, mode⟩, t, 2 ^ 64, asks⟩
    ((V.provers y c i).ServesTurns (V.server i).bound (y.own i))
  | .inl i => (staffs y.coServices c i).serves (y.coServices.scoresToTry i) (y.coServices.own i) (.framed (V.labelling i)) (V.coServices.member i).bound fun _ _ => id
  | .inr j => let J := V.judge j
    let ⟨_, A⟩ := Judges.tables_exist _ (V.witnesses j c); byKernel% (Judges.Framed.servesTurns A (y.judge j) (Judges.Framed.labelled _ (V.judgeLabelling j)) J.batchLayout (J.same c ▸ J.renews).1 J.bound t asks)

theorem server_cheap : ∀ i, ∃ links : Prop, links ∧ Keys.Cheap (V.provers y c i) links
  | .inl i => ⟨_, (V.coServices.member i).renews.1, Framing.cheap_framed _ (.inr (V.coServices.member i).proverDescription.accepted) _ _ _⟩
  | .inr j => ⟨_, (V.judge j).same c ▸ (V.judge j).renews.1, Extra.Judged.cheap_under ((V.judge j).proverSetup c) _ _⟩

end Proofs.Joint
