-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalPieces.lean: texts in pieces (spec/ENDS.md, section 8). -/
import KL.FinalExit
import KL.EntryMore
import KL.CardsChat
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve VerifiableInference
open StatementLanguage (Policy)
/-- **klv's pieces are those of 20**: what it checks for piece k is that piece, or it has no prompt and is refused. At the setup's first token and room each is well formed, so 4 and 5 take it. -/
theorem piecesAreChecked (setup : Setup) (own : Entry.Own) (start most k) : ∀ piece ∈ own.piece start most k, let all := Chat.cut start most own.prompt own.reply
    (∀ sent, let (prompt, output, _) := Entry.client sent piece; prompt = [] ∨ ∃ x ∈ all[k]?, Chat.IsPiece (1 < all.length) x (request prompt output)) ∧
    let terms := setup.schedules.terms; let rows := Single.rows setup.schedules setup.layout
    (3 ≤ most → most + terms.added ≤ terms.upTo (min rows (promptRows rows)) → (∀ first ∈ terms.start, first = start) → (∀ token ∈ start :: own.prompt ++ own.reply, token < terms.vocabulary) →
      setup.WellFormed (0 :: piece.words ++ piece.temperature :: piece.prompt) piece.reply) := fun piece h => by
  refine ⟨fun sent => ?_, fun wide room first known => ?_⟩
  · obtain ⟨a, b⟩ := Entry.client_own sent piece; exact b.imp_right fun ⟨c, _, e⟩ => ⟨_, (Entry.piece_words h c).2.2.1, by have := (Entry.piece_words h c).2.2.2; rwa [← congrArg₂ request e a] at this⟩
  obtain ⟨a, b, m, is⟩ := Entry.piece_words h 0; have z := (Proof.facts setup).2.2.2.2.1; obtain ⟨room, free⟩ := Terms.le_upTo.1 room; unfold Manner.added at room
  have v := Chat.cut_valid (Z := { setup.schedules.terms with rows := Single.rows setup.schedules setup.layout }) wide (by simp only; omega) first (fun n e => by rw [show setup.schedules.terms.prompted = some n from e] at room; simp only [Option.getD_some] at room ⊢; omega) free
    (List.forall_mem_cons.2 ⟨by simp only; omega, known⟩) (List.mem_of_getElem? m) is
  exact ⟨by simp [request], List.forall_mem_append.2 ⟨a, List.forall_mem_cons.2 ⟨b ▸ by decide, fun x k => (v.2.2.2.1 x (is.1 ▸ List.mem_append_left _ k)).trans_le (z.2.1.trans (by decide))⟩⟩, v⟩
theorem Proof.bitAt (f : String → Bool) {x} : ∀ {l : List String}, x ∈ l → (Says.number (l.map f)).testBit (l.idxOf x) = f x
  | a :: l, m => by
    by_cases e : a = x; · rw [e, List.idxOf_cons_self]; cases y : f x <;> simp [Says.number, y]
    rw [List.idxOf_cons_ne _ e, Nat.testBit_succ, ← bitAt f ((List.mem_cons.1 m).resolve_left (Ne.symm e))]; congr 1; have := (f a).toNat_le; simp only [Says.number, List.map, List.foldr]; omega
end KL.Final
