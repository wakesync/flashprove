-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
/- The types of theorems of Theorems/PublishedGamesTwinsCompare.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.Code.CommitAndProve
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Page.PublishedGamesTwinsCompare
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedArgumentsMeetOlderNotion : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    ∃ E E', BindingToValues P.iop.commit id E bindingError ∧
      BindingToValues P.iop.commitSafeguard id E' bindingError ∧
    let index : Commitment × Commitment → Trace → Option P.iop.Secrets
      | (C, C'), tr => do pure (← E C tr, ← E' C' tr)
    ∃ simulator, ∀ x ∈ P.provers,
      IsCommitAndProve (P.iop.commitAndProve P.IsValid x.provers)
        { index, witness _ _ _ _ _ := () } simulator 0 knowledgeError
        (singleRequestError name.claim.bound.batches)

def Stated.publishedExactScoresMeetFirstNotion : Prop :=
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
    (let ε t := knowledgeError t 0
    FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧
      FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧
      FlashProve0160.SoundAndBinding S ε ∧
      ∀ hash C x y π, IsEmpty π →
        (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    let InScope (_ : P.iop.Weights) x y := P.iop.WellFormed (0 :: x) y ∧
      ∃ r, ProofRequest.Carries ⟨x, y, score, 0⟩ r ∧
        ∀ B ∈ s.blocks, ∀ label (D : KL.Eval.Scored),
          (label, D.written) ∈ B.items → D.Permits r
    let Generated w x y := InScope w x y ∧ S.IsModelOutput w x y
    let Refused w : List Token × List Token → Prop
      | (x, y) => ¬ Generated w x y
    FlashProve0160.CompleteOn S InScope 0 ∧
    FlashProve0160.HandsOutNoProof S Refused IsEmpty ∧
    FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
    let ζ := singleRequestError name.claim.bound.batches
    let bits w x y := sInf {n | P.IsValid (w, g) ⟨x, y, score, n⟩}
    let Any (_ : List Token × List Token) := True
    let told w : List Token × List Token → Option ℕ
      | (x, y) => if Generated w x y then some (bits w x y) else none
    FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S Any told ζ ∧
    ((∀ w w' x y, Generated w x y → Generated w' x y →
        bits w x y = bits w' x y) →
      FlashProve0160.ZeroKnowledgeOn S InScope ζ)

end Statements
