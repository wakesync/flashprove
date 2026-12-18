-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
/- The types of theorems in an earlier form, for the proofs in Proofs/Family. -/
import Statements.Code.CommitAndProve
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Page.Compare
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedProtocolsAreCommitAndProve : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∃ E E', BindsTo P.iop.commit id E fixedBindingError ∧
      BindsTo P.iop.commitSafeguard id E' fixedBindingError ∧
    ∃ simulator, ∀ x ∈ P.provers,
      IsCommitAndProve (P.iop.commitAndProve P.IsValid x.provers)
        ⟨fun (C, C') Q => do pure (← E C Q, ← E' C' Q),
          fun _ _ _ _ _ => ()⟩ simulator 0
        (soundnessErrorForOne <| · + ·)
        fun n k => if k ≤ name.claim.bound.batches
          then zeroKnowledgeErrorAt n k else 1

def Stated.publishedExactScoresMeetFirstVersion : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    ∀ score, 7 ∣ score → (∃ x r, P.IsValid x r ∧ r.score = score) →
    ∀ g, ∀ provers ∈ P.provers,
    let S := P.iop.firstVersion P.IsValid provers.provers score g
    let IsEmpty {Layout}
        (π : (Layout × IndexKey × ProofStrings) × ℕ × Bytes) :=
      let ((_, sent), rest) := π
      sent = ({}, ProofStrings.empty) ∧ rest = (0, [])
    (∀ w x y, P.iop.WellFormed (0 :: x) y → ∀ r,
      ProofRequest.Carries ⟨x, y, score, 0⟩ r → ∀ j < y.length,
      S.nextToken w (x ++ y.take j) =
        some (sampledToken (KL.Eval.eval s (P.model w)) r.seed r.temperature
          (r.prompt ++ r.reply.take j))) ∧
    (FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧
      FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧
      FlashProve0160.SoundAndBinding S soundnessErrorForOne ∧
      ∀ hash C x y π, IsEmpty π →
        (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    let Covered x y := P.iop.WellFormed (0 :: x) y ∧
      ∃ r, ProofRequest.Carries ⟨x, y, score, 0⟩ r ∧
        ∀ B ∈ s.blocks, ∀ label (D : KL.Eval.Scored),
          (label, D.written) ∈ B.items → D.Permits r
    let Proved w x y := Covered x y ∧ S.IsModelOutput w x y
    FlashProve0160.CompleteOn S (fun _ => Covered) 0 ∧
    FlashProve0160.HandsOutNoProof S
      (fun w (x, y) => ¬ Proved w x y) IsEmpty ∧
    FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
    let ζ n k := if k ≤ name.claim.bound.batches
      then zeroKnowledgeErrorAt n k else 1
    let bits w x y := sInf {n | P.IsValid (w, g) ⟨x, y, score, n⟩}
    FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S (fun _ => True)
      (fun w (x, y) => if Proved w x y then some (bits w x y) else none) ζ ∧
    ((∀ w w' x y, Proved w x y → Proved w' x y →
        bits w x y = bits w' x y) →
      FlashProve0160.ZeroKnowledgeOn S (fun _ => Covered) ζ)

end Statements
