-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The text's sizes are those of the class's function with its ends (KL.Menu.lined). -/
import Direct.MenuEndsNear
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
variable [Setting] [Depth] (D : Llama.Dial) [M : Outline]
/-- The class's function with its ends, on the batch A. -/
def classEnds (A : Batch) : Ends.Model := (KL.Menu.lined D Ends.oneSlot).at A M.terms.toManner
/-- What KL.Bridge and the text ask of the sizes. -/
class ClassSuits (A : Batch) : Prop where
  (terms : (classEnds D A).toTerms = M.terms) (sizes : ∃ k, ((classEnds D A).alone k).ok ∨ (classEnds D A).ok) (spans : 0 < A.spans)
  (layers : M.layers = KL.Menu.layers) (blocks : Depth.blocks = 64) (parted : Depth.parted = true) (clamps : M.terms.clamps = false)
variable {D} {A B : Batch} [K : Classy B] [W : Worded'] [T : ClassSuits D A] {ns nw : ℕ} {ax : Axes}
local notation "𝕆" => reseated ns nw ax
omit K W T M [Setting] [Depth] in
theorem straight_parted [d : Depth] (h : d.parted = true) : d.plus = false := by obtain ⟨_ | _ | _ | _⟩ := d <;> first | rfl | cases h
instance : Gained (classEnds D A) := ⟨rfl, rfl, lt_irrefl _, rfl, rfl, rfl, ite_self _⟩
include K
theorem cut_class : Cut (classEnds D A).byCard embeddingLines := by
  rw [W.lines, K.cards.2, show (classEnds D A).byCard = (8, 64, 16) from congrArg (8, ·, 16) T.blocks]
  exact ⟨rfl, rfl, by decide +kernel, by decide +kernel, rfl⟩
theorem agrees_class : @Agrees 𝕆 (classEnds D A) :=
  @Agrees.mk 𝕆 _ T.terms K.cards.2 (Nat.mul_pos (by decide) T.spans) (cut_class (B := B)) rfl rfl (congrArg (· + 1) T.layers.symm) rfl volume_channels
    (by obtain ⟨k, h | h⟩ := T.sizes <;> exact h.cuts)
    (by show _ = 31 + log2 (Readable.volume (Readable.bare channels) * (M.layers + 1)); rw [volume_channels, T.layers]; rfl) rfl
    (straight_parted T.parted) le_rfl (by obtain ⟨k, h | h⟩ := T.sizes <;> exact h.2.2.2.1) (fun c => absurd (T.clamps ▸ c : false = true) nofun)
    fun q => by obtain ⟨k, h | h⟩ := T.sizes <;> exact let x := h.2.2.2.2.2.2 q; ⟨x.1, x.2.2.2.1.1, x.2.2.2.2.2.2⟩
theorem topped_class [Y : @Mannered 𝕆] (s : A.slots = ns ∧ 0 < ns) : @Topped 𝕆 _ (classEnds D A) :=
  have c : (classEnds D A).cut = (classEnds D A).byCard := by
    have : M.terms.heats = 0 := congrArg (·.heats) Y.manner
    simp only [Ends.Model.cut, classEnds, Ends.Model.at, this, if_true]; rfl
  @Topped.mk 𝕆 _ _ (c ▸ cut_class (B := B)) s fun W e o => by
    obtain ⟨-, a, b, c, d, -⟩ := (agrees_class (B := B) (D := D) (A := A) (ns := ns) (nw := nw) (ax := ax)).cuts.2
    have : 0 < (classEnds D A).lines := d ▸ by positivity
    have lt : e (classEnds D A).word < (classEnds D A).lines := by have := o (classEnds D A).word; simp at this; omega
    obtain ⟨k, h | h⟩ := T.sizes; exacts [Ends.Model.under_val (S := (classEnds D A).alone k) h lt, Ends.Model.under_val h lt]
end Readable.Direct
