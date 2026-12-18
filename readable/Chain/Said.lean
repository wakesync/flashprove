-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the outputs of long requests say, in any ring. -/
import Protocol.Chain.Ends
import Direct.Match
noncomputable section
namespace Readable.Chain
open Direct Model Finset
variable [M : Far] {R : Type} [CommRing R] (holder o : List ℕ → R) (f : Place → R)
def clients : ℕ := M.slots * M.cards / parts
/-- The sum over the request and the part that a card's slot holds, times the holder's bit. -/
def heldAt (card slot : ℕ) (a : ℕ → R) : R :=
  ∑ r ∈ range clients, ∑ part ∈ range parts, if seated[M.slots * card + slot]! = parts * r + part then holder [r] * a part else 0
def steps : ℕ := positions / M.piece
/-- What is proved less what the holder has: at a row of a turn's piece, or as a total over these rows of all slots. -/
def lack (turn : ℕ) (rows : Axes) (depth : ℕ) (η : Place) : R :=
  if depth = 0 then sumOn [Model.card, slot] (fun ξ => heldAt holder (ξ Model.card) (ξ slot) fun _ => sumOn rows f ξ) 0 -
    (∑ r ∈ range clients, holder [r]) * o []
  else heldAt holder (η Model.card) (turn / steps) fun part => f η -
    o ([positions * part + turn % steps * M.piece + index [pieceSpan, Model.pos] η, index embeddingLines η].take depth)
def clientParts := [("G", 0), ("K", 0), ("token", 1), ("next", 1), ("judged", 1), ("end", 1), ("D", 2), ("closing", 1)]
def clientNames := "number" :: clientParts.map (·.1)
/-- Bits, a piece or totals, by holder, slots, groups, and the parts' names and depths. -/
def Tellable (holder : String) (slots : Axis) (groups : List Axes) (parts : List (String × ℕ)) : Prop :=
  holder = "reveal" ∧ groups = [] ∧ parts = [("verdict", 0)] ∨ holder = "number" ∧ (∀ p ∈ parts, p ∈ clientParts) ∧
    (slots = few ∧ groups = [[Model.card, pieceSpan, Model.pos], embeddingLines] ∧ (∀ p ∈ parts, p.2 ∈ [1, 2]) ∨
      slots = slot ∧ groups = [position] ∧ ∀ p ∈ parts, p.2 = 0)
/-- The sizes that telling needs. -/
structure Sizes : Prop where
  (cards : M.cards = 8) (slots : 0 < M.slots) (spans : 0 < M.spans) (parts : parts ∣ M.slots * M.cards)
  piece : M.piece ∣ positions ∧ 32 ∣ M.piece ∧ 0 < M.piece
end Readable.Chain
