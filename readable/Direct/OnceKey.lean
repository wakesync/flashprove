-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The one-time texts of a key for an integer function state what its meaning asks. -/
import Direct.OnceCommit
import Direct.Keyed
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Model
variable {x : Inputs} {T : Texts}
abbrev plainTexts [Model] (y : Text × ℕ × ℕ) : Texts := ⟨modelFrame, guardFrame, modelProof y.2.1, guardProof y.2.2, y.1, verdicts, laidOut⟩
def Texts.State (T : Texts) (x : Inputs) (R : Meaning) : Prop := ∃ M : Model, M ∈ x.model ∧ ∃ batch, T = plainTexts (batch, x.modelFile, x.guardFile) ∧ AsStated R
theorem Texts.State.proves {R} (h : T.State x R) (rows : T.modelFrame.rows.sum ≠ 0 ∧ T.guardFrame.rows.sum ≠ 0) :
    ProvesOnce T.modelProof T.modelFrame R.Format ∧ ProvesOnce T.guardProof T.guardFrame R.Shaped := by
  obtain ⟨_, -, _, rfl, h⟩ := h; exact h.proves rows
namespace Inputs
variable (plain : x.Plain)
include plain
theorem texts_plain (e : x.texts = .ok T) : ∃ M : Model, M ∈ x.model ∧ ∃ batch, T = plainTexts (batch, x.modelFile, x.guardFile) ∧
    M.terms = x.terms ∧ (x.fits → ∀ three S, x.lineup.models three = [S] → (∀ B q, (S.at B q).Format = (Ends.Model.ofTen M.settings).Format) ∧
      Matches (S.at Ends.oneSlot x.terms.toManner) ∧ 0 < M.terms.vocabulary ∧ modelFits ∧ guardFits) := by
  unfold texts fits model Plain at *
  cases l : x.lineup <;> simp only [l] at e plain ⊢ <;> cases plain <;> cases e <;> refine ⟨_, rfl, _, rfl, rfl, fun h _ _ e => ?_⟩ <;> cases e <;>
    obtain ⟨d, a, b, c⟩ := of_decide_eq_true h
  exacts [⟨fun _ _ => rfl, matches_ten (M := _) a b, c, d⟩, ⟨fun _ _ => rfl, matches_every (M := _) a b .., c, d⟩]
theorem once_twinned (e : x.texts = .ok T) : OnceTwinned T.modelProof T.modelFrame ∧ OnceTwinned T.guardProof T.guardFrame := by
  obtain ⟨_, -, _, rfl, -⟩ := texts_plain plain e; exact ⟨model_twinned, guard_twinned⟩
variable {passes K N L S Y d text} (k : x.Keyed passes K N L)
include k
/-- **Under the stock safeguard.** -/
theorem stock_state (c : K.listing.Constant N L S Y d text) (e : x.texts = .ok T) : T.State x (pairMeaning (K.listing.slim N).unfed L) := by
  obtain ⟨⟨-, one, -⟩, -, ⟨none, -⟩, ok, -⟩ := c
  obtain ⟨_, m, _, rfl, t, h⟩ := texts_plain plain e
  rw [← (key_owns plain k.key).2.2.1] at t h; rw [← k.layout.1] at h
  obtain ⟨a, b, v, fit⟩ := h k.fits _ _ one.models
  exact ⟨_, m, _, rfl, stating_stock fit (Option.some.inj (k.layout.2 _ e)).symm one a b (ok _ (one.pair .. ▸ .head _)) v (t ▸ none)⟩
/-- **With further settings.** -/
theorem told_state {X} (c : K.listing.ToldConstant N L S Y X d text) (e : x.texts = .ok T) : T.State x (X.meaning (K.listing.slim N).unfed L) := by
  obtain ⟨⟨-, one, -⟩, tells, bare, -⟩ := c
  obtain ⟨_, m, _, rfl, -, h⟩ := texts_plain plain e
  rw [← (key_owns plain k.key).2.2.1, ← k.layout.1] at h
  obtain ⟨a, b, v, fit⟩ := h k.fits _ _ one.models
  exact ⟨_, m, _, rfl, stating_further fit (Option.some.inj (k.layout.2 _ e)).symm one a b tells.sides.1 v tells.sides.2.1 bare⟩
end Inputs
end Readable
