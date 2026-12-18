-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsToldMore.lean: cards 3, 4 and 7 beside card 14, and card 13 for classes with links, shared slots, many proofs and G = 0. -/
import KL.CardsTold
namespace KL.Says
open KL.Klv KL.Bridge KL.Ends Cards Cards.Thin FlashProve FlashProve.Compiler VerifiableInference
namespace Further
variable {X X' : Further} {T T' : Papers} {L L' : Setup} {whole whole' : String}
/-- **7 beside 14.** The safeguard's frame names one part of the text, and a text one statement. Both are tied, so card 7 fixes logits and claim. -/
theorem fixed (a : X.Named T L whole) (b : X'.Named T' L' whole') (guard : T.guard.frame = T'.guard.frame) : let S := X.said T L whole; let S' := X'.said T' L' whole'
    digest (printed (guardPart S)).toUTF8.toList = digest (printed (guardPart S')).toUTF8.toList ∧ ((printed (guardPart S) = printed (guardPart S') → (guardPart S).toTerm = (guardPart S').toTerm) ∧
      (whole = whole' → aside S = aside S')) ∧ tied T L ∧ tied T' L' := by
  unfold Named at a b; generalize X.said .. = S, X'.said .. = S' at *; obtain ⟨rfl, a, -, c⟩ := a; obtain ⟨rfl, b, -, d⟩ := b
  exact ⟨one_text a.2.2 (guard ▸ b.2.2), ⟨(congrArg _ <| a.2.2.1.guards b.2.2.1 ·), a.1.one b.1⟩, c, d⟩
end Further
namespace Menu
variable (T : Papers) (L : Setup) {text : String}
def Gave (w : List ℕ → ZMod HashCore.F128.p128) (prompt reply : List ℕ) : Prop := (pairMeaning T L).claim w prompt reply ∧ Holds T L w fun Scores _ _ _ => Scores (request prompt reply)
def Judged (w s : List ℕ → ZMod HashCore.F128.p128) (prompt reply : List ℕ) (verdict : ℕ) : Prop := Holds T L w fun _ m G N => Short T L (request prompt reply) → Told G m (N (L.at .guard w s)) (request prompt reply) verdict
end Menu
end KL.Says
