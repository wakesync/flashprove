-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopAcceptsWhereFound.lean: completeness where searches find, between a proof system and its laid out form, both ways. After FaceProof/IopAccepts and IopAcceptsWhole.
-/
import FaceProof.CompileCompleteWhereFound
import FaceProof.IopCompile

set_option autoImplicit false
noncomputable section

namespace FlashProve.Iop.Proof.Found
open VerifiableInference Compiler
variable {Name α β Secret Weights Safeguard Verdict : Type}

theorem always_noting {p : β → Prop} : ∀ (s : Strategy Name β) (found), s.Always p → (s.noting found).Always fun result => p result.1
  | .done _, _, h => h
  | .message _ next, _, h | .oracle _ _ _ next, _, h | .answer _ _ _ next, _, h => always_noting next _ h
  | .coins _ next, _, h | .draw _ next, _, h => fun c g => always_noting (next c) _ (h c g)
  | .work _ next, _, h => fun now => always_noting (next now) _ (h now)

theorem always_lost : ∀ s : Strategy Name β, (s.noting false).Always fun result => ¬result.2
  | .done _ => Bool.false_ne_true
  | .message _ next | .oracle _ _ _ next | .answer _ _ _ next => always_lost next
  | .coins _ next | .draw _ next => fun c _ => always_lost (next c)
  | .work _ next => fun now => always_lost (next now)

variable [DecidableEq Name]

theorem accepts_more {mayDrop : Prop} {agree agree' : β → α → Prop} (more : ∀ b a, agree b a → agree' b a) (prover : Prover Name β) :
    ∀ {verifier : Verifier Name α} {words}, verifier.Accepts mayDrop agree prover words → verifier.Accepts mayDrop agree' prover words := by
  induction prover <;> intro verifier words h <;> unfold Verifier.Accepts at h ⊢ <;> refine h.imp_right ?_
  case done => exact fun ⟨outcome, e, h⟩ => ⟨outcome, e, more _ _ h⟩
  case message ih | oracle ih => exact fun ⟨rest, e, h⟩ => ⟨rest, e, ih h⟩
  case toss ih => exact fun ⟨rest, e, h⟩ => ⟨rest, e, fun c g => ih c (h c g)⟩
  case answer ih => exact fun ⟨rest, opened, e, a, b, h⟩ => ⟨rest, opened, e, a, b, ih h⟩

theorem accepts_dress {layout : Layout} {mayDrop : Prop} {agree : β → α → Prop} (work : ∀ j, layout.work j ≤ 32) (prover : Prover Name β) :
    ∀ {verifier : Verifier Name α} {words oracles} {salts : ℕ × ℕ → Bytes} (i j k), (∀ index, (salts index).length = 32) → Carried words oracles →
      verifier.Accepts mayDrop agree prover words →
      (verifier.dress layout i j k).Accepts (fun result => ¬result.2 ∨ mayDrop ∧ ¬result.1.2) (agree ·.1.1) (((prover.dress layout i j k true).salted salts).noting true) oracles := by
  have drop (p : Prover Name β) (i j k salts) (m : mayDrop) (h : p.Drops) :
      (((p.dress layout i j k true).salted salts).noting true).Always fun result => ¬result.2 ∨ mayDrop ∧ ¬result.1.2 :=
    always_mono (fun _ x => .inr ⟨m, x⟩) _ (always_noting _ _ ((Strategy.always_salted _ _).2 (always_dropped layout p i j k true (.inr h))))
  induction prover <;> intro verifier words oracles salts i j k long carried h <;> unfold Verifier.Accepts at h <;>
    (obtain h | h := h; · unfold Rounds.Accepts; exact .inl (drop _ _ _ _ _ h.1 h.2))
  case done => obtain ⟨outcome, rfl, h⟩ := h; unfold Rounds.Accepts; exact .inr ⟨outcome, rfl, h⟩
  case message ih => obtain ⟨rest, rfl, h⟩ := h; unfold Rounds.Accepts; exact .inr ⟨_, rfl, ih i j k long carried h⟩
  case oracle ih =>
    obtain ⟨rest, rfl, h⟩ := h; unfold Rounds.Accepts
    exact .inr ⟨_, rfl, ih (i + 1) j k (fun _ => long _) (carried.cons _ _ _ fun _ => long _) h⟩
  case answer names places next ih =>
    obtain ⟨rest, opened, rfl, found, fits, h⟩ := h
    obtain ⟨trees, found', rfl, salted⟩ := carried.opened names opened found
    unfold Rounds.Accepts
    refine .inr ⟨_, trees, rfl, found', fun tree m place inside => ?_, ?_⟩
    · have := fits _ (List.mem_map_of_mem m) place inside
      exact ⟨this.1, this.2, salted tree m place this.1⟩
    · rw [List.map_map] at h
      exact ih i j (k + 1) long carried h
  case toss count next ih =>
    obtain ⟨rest, rfl, h⟩ := h
    have toss : Rounds.Accepts (fun result : (β × Bool) × Bool => ¬result.2 ∨ mayDrop ∧ ¬result.1.2) (agree ·.1.1)
        ((layout.cells j).elim (.coins count fun coins => (rest coins).dress layout i (j + 1) k)
          fun cell => .draw ((List.range count).map cell) fun coins => (rest coins).dress layout i (j + 1) k)
        (((tossOf layout count next i j k true).salted salts).noting true) oracles := by
      unfold tossOf
      cases layout.cells j <;> unfold Rounds.Accepts
      · exact .inr ⟨_, rfl, fun c g => ih c i (j + 1) k long carried (h c g)⟩
      · exact .inr ⟨_, rfl, fun c g => ih c i (j + 1) k long carried (h c (coins_range.1 g))⟩
    rw [dress_toss, Verifier.dress]
    split
    · exact toss
    · unfold Rounds.Accepts
      refine .inr ⟨_, rfl, (work j).trans (by omega), toss, ?_⟩
      show (Strategy.noting _ (true && (false || decide (32 < layout.work j)))).Always _
      rw [decide_eq_false (not_lt.2 (work j))]
      exact always_mono (fun _ => .inl) _ (always_lost _)

end FlashProve.Iop.Proof.Found
