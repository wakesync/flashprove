-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedFixed.lean: binding and soundness at picked inputs give them at each fixed input. -/
import KL.PickedNotion
import KL.KeyedCore
noncomputable section
namespace CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable {lam : ℕ}
theorem Family.CheatsAtMost.fixed {Input : Type} {Key Model Safeguards Request : Input → Type} {F : Family lam Key Model Safeguards Request} {E : F.Extractor} {Answer judge Wrong ε} (k : F.CheatsAtMost E (Answer := Answer) judge Wrong ε)
    {input digests} (sure : F.digests input = .pure digests) : Preprocessing.CheatsAtMost (F.argument input digests) (E input digests) (judge input digests) (Wrong input digests) ε := by
  intro tC tP St committer prover few few'
  let T d := (F.argument input d).Keys → Option (Within lam tC ((F.argument input d).Commitment × (F.argument input d).Commitment × Within lam tP (Answer input d)))
  let own : T digests := fun keys => some ⟨(committer keys).bind fun c => .pure (c.1, c.2.1, ⟨prover c.2.2, few' _⟩), Proof.queryBound_map _ _ _ (few keys)⟩
  let next (d) : T d := if e : digests = d then e ▸ own else fun _ => none
  have := k 0 tC tP ⟨.pure ⟨input, next⟩, trivial⟩
  rw [Nat.zero_add] at this
  refine le_trans (le_of_eq ?_) this
  simp only [Family.afterPick, sure, bind_eq, pure_eq, OracleAlgorithm.withTrace, Proof.pure_bind, next, own, dite_true, Option.elim_some, List.nil_append, Proof.withTrace_map, Proof.bind_assoc]
  have e := Proof.withKeysAndTrace_map (F.argument input digests) (fun keys first => do
      let ((cm, cm', st), trace) ← (committer keys).withTrace
      let answer ← prover st
      let yes ← judge input digests keys cm cm' answer
      pure (yes, (E input digests).model keys.1.1 cm (first ++ trace), (E input digests).safeguards keys.1.2 cm' (first ++ trace), answer)) fun o => o.1 = true ∧ Wrong input digests o.2.1 o.2.2.1 o.2.2.2
  simp only [bind_eq, pure_eq, Proof.bind_assoc, Proof.pure_bind] at e
  rw [e, Proof.Pr_map]
  refine congrArg _ (funext fun _ => Set.ext fun o => ?_)
  rcases o with _ | ⟨_ | _, _, _, _⟩ <;> simp
/-- **The new notion asks no less than the old one.** -/
theorem Scheme.WithLinks.sound_of_picked {C : Claims} {X : Scheme.WithLinks lam C} {E : ∀ pp, Extractor (X.argument pp)} {β ε} (k : X.hashed.IsSound (fun pp _ => E pp) β ε) (spec par) : let pp := X.derive spec par
    Binding (X.argument pp) (E pp) β ∧ Soundness (C.relation pp) (X.argument pp) (E pp) ε ∧ Soundness (C.relation pp).withLinks (X.linking pp).argument ((X.linking pp).extractor (E pp)) ε :=
  ⟨⟨k.binding.1.fixed (input := (spec, par)) rfl, k.binding.2.fixed (input := (spec, par)) rfl, k.binding.3.fixed (input := (spec, par)) rfl, k.binding.4.fixed (input := (spec, par)) rfl⟩,
    Family.CheatsAtMost.fixed k.soundness (input := (spec, par)) rfl, Family.CheatsAtMost.fixed k.linked (input := (spec, par)) rfl⟩
end CommitAndProve.Preprocessing
