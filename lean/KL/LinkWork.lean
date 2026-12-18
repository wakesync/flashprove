-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkWork.lean: completeness with a link where searches find, if all attempts have proofs of work. After FaceProof/LinkedProtocolComplete. -/
import KL.LinkZk
set_option linter.unusedSectionVars false
noncomputable section

namespace FlashProve.Iop.Proof
open VerifiableInference Compiler
variable {Name Secret Weights Safeguard Verdict : Type} [DecidableEq Name]
theorem link_found {scheme : Scheme Name Secret} {layout : SchemeLayout Name} {prover : scheme.Prover} {link : LinkProver Name} {string copy next next'}
    {salts own : Salts} (names : layout.sealName ≠ scheme.word.1) (small : copy < 2 ^ 32) (search : ∀ second j, (layout.proof true second).work j ≤ 32)
    (long : ∀ index, (salts index).length = 32) (long' : ∀ index, (own index).length = 32)
    (more : ∀ name (size : Size) rule symbols (own : ℕ → Bytes) data, (∀ place, (own place).length = 32) → next [(name, size, symbols)] data →
      next' [(name, size.tree rule, (size.tree rule).salted (fun place => ([], symbols place)) own)] data)
    (h : (scheme.via true).Accepts string (prover.via (some link)) copy next) :
    Committed.Found _ string (((prover.dress layout).salted salts).via ⟨layout.linkLabel, scheme.rounds layout true⟩
      (some (link.laidOut (scheme.dress layout).copy.2 layout own))) copy next' := by
  obtain ⟨low, high, h⟩ := h
  refine ⟨low, high, small, names, fun root point r p => ⟨long _, (h point false p).1, fun _ => ⟨_, rfl⟩, fun second => ⟨rfl, ?_⟩⟩⟩
  obtain ⟨len, h⟩ := h point second p
  have er : scheme.rounds layout true string [1, second.toUInt8] = .query [layout.sealName] [0] false fun found =>
      (scheme.link string second ((found.flatten.flatten.drop 32).take 32) (found.flatten.flatten.drop 64)).dress
        (layout.proof true second) 0 0 0 := by cases second <;> rfl
  unfold Rounds.Accepts
  refine .inr ⟨_, [((scheme.dress layout).salted.sealShape, (scheme.dress layout).salted.sealLeaf string prover.secret (prover.randomness, salts) root point)],
    er, ?_, ?_, ?_⟩
  · have : (layout.sealName == scheme.word.1) = false := by simpa using names
    exact congrArg (· :: []) (by
      show List.lookup layout.sealName ((scheme.word.1, _) :: (layout.sealName, _) :: []) = _
      rw [List.lookup_cons, this, List.lookup_cons_self]; rfl)
  · intro oracle m place inside
    rw [List.mem_singleton] at m inside
    subst m inside
    have len : (scheme.answer string prover.secret prover.randomness point).length = scheme.answerLength := len
    exact ⟨Nat.one_pos, by simp [Committed.sealLeaf, Committed.sealShape, Scheme.dress, r, p, len]; omega, .inr (long _)⟩
  · have e : ([[root ++ point ++ scheme.answer string prover.secret prover.randomness point]] : List (List Bytes)).flatten.flatten =
        root ++ point ++ scheme.answer string prover.secret prover.randomness point := by simp
    show Rounds.Accepts _ _ ((scheme.link string second ((List.drop 32 (List.flatten (List.flatten [[root ++ point ++ scheme.answer string prover.secret prover.randomness point]]))).take 32)
      (List.drop 64 (List.flatten (List.flatten [[root ++ point ++ scheme.answer string prover.secret prover.randomness point]])))).dress _ 0 0 0) _ _
    rw [e, (seal_point r p).1, (seal_point r p).2]
    refine Found.accepts_dress (agree := fun (x : Bytes × (ℕ → Bytes)) result => let part := (scheme.dress layout).salted
      ([1, second.toUInt8] : Bytes).all (·.toNat ≤ 1) ∧ result = x.1 ∧ x.1.length = part.indexLength ∧ (x.2 copy).length = part.valuesLength ∧
      part.linked x.1 copy (x.2 copy) ∧ next' [(part.copy.1, part.copy.2, (link.laidOut (scheme.dress layout).copy.2 layout own).copy string copy)] (x.1, x.2 copy))
      (search _) _ 0 0 0 (fun _ => long' _) ((carried_nil _).cons _ _ _ fun _ => long _) (Found.accepts_more ?_ _ h)
    rintro ⟨index, values⟩ result ⟨a, b, c, d, e⟩
    exact ⟨by cases second <;> rfl, a, b, c, d, more _ _ _ _ _ _ (fun _ => long' _) e⟩
end FlashProve.Iop.Proof
