-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsNarrow.lean: cards 13 and 14 for a frame under lines (spec/COMPILER.md, section 3). -/
import KL.CardsTold
namespace KL.Says.Menu
open KL.Klv KL.Bridge KL.Ends
open KL.Menu (Depth)
open StatementLanguage hiding Model Meaning
/-- **The weights pass the frame's lines and budgets** (KL/NarrowSound, KL/MenuBudget). -/
def Narrowed (_ : Papers) (L : Setup) (_ : Statement) (w : List ℕ → ZMod HashCore.F128.p128) : Prop := ∀ (P : Depth) D, L.lineup = .menu P D → (KL.Menu.more D).rules.Passes (KL.Menu.more D).data (L.at .weight w w)
variable {T : Papers} {L : Setup}
theorem narrowed (S w) (F : (pairMeaning T L).Format w) : Narrowed T L S w := fun P D U => by
  obtain ⟨⟨⟨_, m, F⟩, _⟩, _⟩ := F
  obtain rfl : _ = (whole T L D).player.branch := by simpa [pair_eq U] using List.mem_of_getElem? m
  exact (F : (whole T L D).Format (L.at .weight w w)).1.2
/-- The statement has the class's own frame and patterns. -/
theorem hosted_stated {P : Depth} {D text} (U : L.lineup = .menu P D) : hosted (stated T L text) = stated T L text := by unfold stated; rw [U]; rfl
theorem hosted_classed {X : Further} {P : Depth} {D text} (U : L.lineup = .menu P D) : hosted (X.classed T L text) = X.classed T L text := by
  unfold Further.classed; rw [← hosted_stated (text := text) U]; rfl
end KL.Says.Menu
