-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PublishedBoxes
import Proofs.Bridge.Forms
/-! The published protocols don't read nonces, a field that the page's type has dropped. -/
open Statements
theorem Statements.Bridge.blind : ∀ files n, let P := ((publishedProtocols files).protocol n).iop; ∀ p l, P.Admitted p l ↔ P.Admitted p (clients (texts l)) := fun files n => by
  unfold publishedProtocols; dsimp only
  by_cases x : n.Expands <;> [rw [dif_pos x]; rw [dif_neg x]]
  · intro p l
    refine and_congr ?_ (by simp [clients, texts])
    exact (room_iff _ l).symm.trans (by have := room_iff p.2 (clients (texts l)); rwa [texts_clients] at this)
  · exact nofun
