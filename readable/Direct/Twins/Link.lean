-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.Last
import Direct.Twins.Matrix
import Protocol.Link
noncomputable section
namespace Readable.Direct
twin_page Protocol.Link
variable [Setting] (f : Frame) (word width : ℕ)
/-- The verifier starts with this oracle, its answers and its points. -/
def Starts : Prop := (word, f.n, f.cards * f.rows.sum) ∈ Setting.words ∧ ∀ id ∈ [word + 1, word + 2], id ∈ Setting.shown ∧ id < 2 ^ 34
def _root_.Readable.Frame.stackV : V Stack.V := let rows := f.cards * f.rows.sum
  newStack.V ⟨⟨word, f.n, rows, word = KL.indexWord⟩, Setting.start word⟩ ⟨⟨[2, rows], Setting.start (word + 1)⟩, none⟩
    ⟨⟨[2], Setting.start (word + 2)⟩, none⟩ f.randomness f.length width
variable {f word width}
theorem den_stack {ω} (h : Starts f word) : den ω (f.stack word width) (f.stackV word width) := by
  have a := h.2 _ (.head _); have b := h.2 _ (.tail _ (.head _))
  unfold Frame.stack givenStack Frame.stackV
  exact den_app (den_app (den_app (den_app (den_app (den_app newStack.den (den_startWord h.1)) (den_start a.1 a.2)) (den_start b.1 b.2)) (den_refl ..)) (den_refl ..)) (den_refl ..)
end Readable.Direct
