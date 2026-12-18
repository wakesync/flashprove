-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsPackedHide.lean: completeness and zero knowledge when requests share slots. The layout is told. -/
import KL.CardsHide
import KL.CardsPacked
import KL.BridgeShared
namespace KL.Cards.Packed
open KL.Klv KL.Bridge KL.Ends KL.File FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal NNRat
theorem unlinked {S H C} {part : Committed ℕ S} {label q more c w n roots} (h : ∀ o, List.getD o 0 0 ≠ 0 → q o = .reject) : File.linked H C part label q more c w none n roots = File.link H C part q c w n roots := by
  unfold File.linked; split_ifs with k; rfl
  rw [show (L (w.extract 0 1)).head? = (L w).head? by simp [L, ByteArray.extract, ByteArray.copySlice, List.head?_take]] at k
  by_cases s : 2 ≤ w.size
  · have : q (L (cut w 0 2)) = .reject := h _ (by have := Quick.Run.L_length w; rw [L_cut]; generalize L w = l at *; rcases l with _ | ⟨a, l⟩ <;> simp_all; omega)
    simp [File.link, File.first, whole, takeL, show File.take w 2 0 = _ from if_pos s, bind, StateT.bind, pure, StateT.pure, this, Q.start, Q.run, failure, StateT.failure]
  · simp [File.link, File.first, whole, takeL, show File.take w 2 0 = _ from if_neg s, bind, StateT.bind]

variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named) (X : Scrolls)
/-- The plans pass, the pair's tables meet what they ask at every layout, and each branch has weights. -/
def planned (most : ℕ := 2 ^ 48) : Bool := honest T X proofs most && (sharedBack T laid (X.plans T.pair) once batch ++ pairBlank T laid).isEmpty
end KL.Cards.Packed
