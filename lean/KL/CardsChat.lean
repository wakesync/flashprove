-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsChat.lean: what the readings on the pieces of a text give together (spec/ENDS.md, section 6). -/
import KL.ChatPieces
import KL.CardsTold
namespace KL.Chat
open FlashProve FlashProve.Compiler VerifiableInference KL.Klv KL.Bridge KL.Ends KL.Cards
open scoped ENNReal
variable {W S W' S' : Type} {A B : BitCheck}
theorem partner {α β} {R : α → β → Prop} {l l'} (f : List.Forall₂ R l l') {x} (m : x ∈ l) : ∃ y ∈ l', R x y := by
  obtain ⟨i, k, rfl⟩ := List.getElem_of_mem m; exact ⟨_, List.get_mem .., f.get k (f.length_eq ▸ k)⟩
end KL.Chat
