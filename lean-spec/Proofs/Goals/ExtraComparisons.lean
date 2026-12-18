-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
/- The types of theorems, for their proofs. -/
import Statements.Code.CommitAndProve
import Statements.Code.FlashProveInterpreter
import Statements.Comparisons
import Statements.DecodingRules
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.flashProveIsCommitAndProve [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    let I := pp.published.translated
    let ε := bindingErrorForAnyProtocol
    ∃ E E',
      BindsWith I.iop.commit E ε ∧ BindsWith I.iop.commitSafeguard E' ε ∧
    ∀ description, ∀ bound ∈ flashProveChecker.checkProverDescription
        pp.description description,
      (∀ s, (I.provers description {s}).Nonempty) ∧
      ∃ simulator, ∀ H : I.iop.Secrets → HonestProvers I.iop,
      (∀ s, ∃ join, ⟨H s, join⟩ ∈ I.provers description {s}) →
      IsCommitAndProve (I.commitAndProve pp.onTensors H)
        ⟨fun (C, C') Q => do pure (← E C Q, ← E' C' Q),
          fun _ _ _ _ _ => ()⟩ simulator 0
        (finalSoundnessError <| · + ·)
        fun n k => if k ≤ min bound.batches (2 ^ 15)
          then zeroKnowledgeErrorAt n k else 1

def Goal.exactScoresInFirstVersionNotion [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (score : ℕ) (listed : score ∈ pp.onTensors.scores) (exact : 7 ∣ score)
    (g : pp.published.iop.Safeguard) (H : HonestProvers pp.published.iop),
    let I := pp.published.translated
    let S := I.firstVersion pp.onTensors H score g
    let IsEmpty {Layout}
        (π : (Layout × IndexKey × ProofStrings) × ℕ × Bytes) :=
      let ((_, sent), rest) := π
      sent = ({}, ProofStrings.empty) ∧ rest = (0, [])
    (∀ w x y, I.iop.WellFormed (0 :: x) y → ∀ r,
      ProofRequest.Carries ⟨x, y, score, 0⟩ r → ∀ j < y.length,
      S.nextToken w (x ++ y.take j) =
        some (sampledToken (pp.onTensors.run (I.weights w)) r.seed r.temperature
          (r.prompt ++ r.reply.take j))) ∧
    (FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧
      FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧
      FlashProve0160.SoundAndBinding S finalSoundnessError ∧
      ∀ hash C x y π, IsEmpty π →
        (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    ∀ description join, ∀ bound ∈ flashProveChecker.checkProverDescription
        pp.description description,
      ⟨H, join⟩ ∈ I.provers description .univ →
      let Covered x y :=
        pp.onTensors.Permits ⟨x, y, score, 0⟩ ∧ I.iop.WellFormed (0 :: x) y
      let Proved w x y := Covered x y ∧ S.IsModelOutput w x y
      FlashProve0160.CompleteOn S (fun _ => Covered) 0 ∧
      FlashProve0160.HandsOutNoProof S
        (fun w (x, y) => ¬ Proved w x y) IsEmpty ∧
      FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
      let ζ n k := if k ≤ min bound.batches (2 ^ 15)
        then zeroKnowledgeErrorAt n k else 1
      let bits w x y :=
        pp.onTensors.bits (I.weights w) (I.safeguard g) ⟨x, y, score, 0⟩
      FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S (fun _ => True)
        (fun w (x, y) => if Proved w x y then some (bits w x y) else none) ζ ∧
      ((∀ w w' x y, Proved w x y → Proved w' x y →
          bits w x y = bits w' x y) →
        FlashProve0160.ZeroKnowledgeOn S (fun _ => Covered) ζ)

end Statements
