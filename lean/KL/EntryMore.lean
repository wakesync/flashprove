-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EntryMore.lean: klv cuts a client's text into pieces (spec/ENDS.md, section 8). -/
import KL.Entry
import KL.ChatPieces
namespace KL.Entry
open KL.Ends
/-- **Piece k** of the client's text, in pieces of so many tokens at most, behind the first token. Its reply isn't judged. -/
def Own.piece (o : Own) (start most k : ℕ) : Option Own := let all := Chat.cut start most o.prompt o.reply
  all[k]?.map fun x => { o with prompt := x.1, reply := x.2, temperature := 0, seed := ⟨.replicate 32 (if 1 < all.length then 255 else 0)⟩, cut := true }
theorem seed_words {u : Own} {P : Prop} [Decidable P] (e : u.seed = ⟨.replicate 32 (if P then 255 else 0)⟩) : u.words = .replicate 8 (if P then 2 ^ 32 - 1 else 0) := by
  unfold Own.words; rw [e]; split <;> decide +kernel
theorem is_piece {P : Prop} [Decidable P] (c p r) : Chat.IsPiece P (p, r) (request (c :: .replicate 8 (if P then 2 ^ 32 - 1 else 0) ++ 0 :: p) r) := by
  by_cases y : P <;> simp [Chat.IsPiece, request, Request.piece, y]
theorem piece_words {o o' : Own} {start most k} (h : o' ∈ o.piece start most k) (c) : let all := Chat.cut start most o.prompt o.reply
    (∀ x ∈ o'.words, x < 2 ^ 32) ∧ o'.temperature = 0 ∧ (o'.prompt, o'.reply) ∈ all[k]? ∧ Chat.IsPiece (1 < all.length) (o'.prompt, o'.reply) (request (c :: o'.words ++ o'.temperature :: o'.prompt) o'.reply) := by
  obtain ⟨x, m, e⟩ := Option.map_eq_some_iff.1 h; have z : o'.temperature = 0 := e ▸ rfl
  rw [seed_words (congrArg Own.seed e).symm, z]; exact ⟨fun y k => by rw [List.eq_of_mem_replicate k]; split <;> omega, rfl, e ▸ m, is_piece ..⟩
end KL.Entry
