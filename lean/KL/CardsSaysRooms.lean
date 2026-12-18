-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsSaysRooms.lean: card 13 where rooms share their frames. -/
import KL.CardsSays
namespace KL.Says
open KL.Klv KL.Bridge StatementLanguage
variable {T T' : Papers} {L L' : Setup} {whole whole' : String}
/-- **13c.** Under one frame of the weights (of a pair: its same half) the texts have one part on the model, and under one frame of the safeguard one part on the safeguard, short of a collision. Each batch's program names its whole text, and one text means one rule, with its lengths. -/
theorem rooms (a : states T L whole) (b : states T' L' whole') : let S := stated T L whole; let S' := stated T' L' whole'
    (modelFrame T L = modelFrame T' L' → digest (printed (modelPart S)).toUTF8.toList = digest (printed (modelPart S')).toUTF8.toList) ∧
      (T.guard.frame = T'.guard.frame → digest (printed (guardPart S)).toUTF8.toList = digest (printed (guardPart S')).toUTF8.toList) ∧
      T.states = digest whole.toUTF8.toList ∧ (whole = whole' → S.decoding.toTerm = S'.decoding.toTerm) := by
  have k {T L whole} (a : states T L whole) : whole = printed (stated T L whole) ∧ Keyed T (stated T L whole) ∧ Names (modelFrame T L) (modelPart (stated T L whole)) := ⟨(card a).1.1, (card a).1.2.1, (card a).1.2.2.1⟩
  replace a := k a; replace b := k b; dsimp only; generalize stated T L whole = S, stated T' L' whole' = S' at a b ⊢
  exact ⟨fun same => by rw [same] at a; exact one_text a.2.2 b.2.2, fun same => one_text a.2.1.2.2 (same ▸ b.2.1.2.2), a.2.1.2.1.trans (by rw [← a.1]), fun e => same_rule ⟨a.1, a.2.1.1⟩ ⟨e.trans b.1, b.2.1.1⟩⟩
end KL.Says
