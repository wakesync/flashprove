-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadOpens.lean: what each road of the walk owes. -/
import KL.EvalTop
import KL.SeatKit
import KL.EvalRequireSame
namespace KL.Eval
def LanguageModel.unit : LanguageModel → ℕ | .bf16 _ => 32 | _ => 0
/-- The model is a member, and runs as the program in the weights on texts of up to so many tokens. -/
structure Opens (spec : Dsl.Spec) (M : LanguageModel) (meant : Says.Meant) (rows : ℕ) : Prop where
  member : IsMember spec M
  same : Same (eval spec M) meant rows M.unit
  ends : let R := eval spec M; R.vocab = spec.vocab ∧ R.context = spec.context ∧ R.depth ≤ spec.depth ∧ R.d_model ≤ (spec.families.map (·.width.most)).foldl max 0
theorem Network.calm {S} (N : Network S) (block : ∀ b x t, (S.apply N.ends b x t).2 = false) (last : ∀ d x t, (S.finalNorm N.ends d x t).2 = false) (L l) : (N.run L).saturated l = false := by
  have a (q : List S.Block) (s : Vec (S.Stream × Bool)) (h : ∀ t, (s t).2 = false) (t) : (q.foldl N.step s t).2 = false := by
    induction q generalizing s with
    | nil => exact h t
    | cons b q ih => exact ih _ fun t => by simp [Network.step, h, block]
  simp [Network.run, Network.tap, Network.streams, a, last]
theorem calm {spec} {M : LanguageModel} (h : M.unit ≠ 0) (l) : (eval spec M).saturated l = false := by
  cases M <;> first | exact absurd rfl h | exact Network.calm _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) ..
end KL.Eval
