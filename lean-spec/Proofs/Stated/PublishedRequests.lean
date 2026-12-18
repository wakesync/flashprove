-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedRequests.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.Code.PublishedBoxes
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Stated.publishedRequestsFollowClaims : Prop :=
  ∀
    (files : AuxiliaryFiles) (name : Published),
    let P := (publishedProtocols files).protocol name
    let (c, s) := (name.claim, name.claim.spec)
    (∃ D shapes, IsStandard D ∧ P.FormsBatches shapes ∧
      (∀ D' : KL.Eval.Scored, D' = D ↔
        ∃ B ∈ s.blocks, ∃ label, (label, D'.written) ∈ B.items) ∧
      (∀ p (r : ProofRequest), P.iop.Allows p (r.score :: r.prompt) ↔
        ∃ x : KL.Eval.Request, x.score.number = some r.score ∧
          x.temperature = r.prompt.getD 8 0 ∧ D.Permits x) ∧
      (∀ w g, let (M, B) := (P.model w, P.constraints g)
        let R := KL.Eval.eval s M
        (∀ y, P.IsValid (w, g) (encode s y) ↔ classRelation.IsValid s M B y) ∧
        ∀ r, P.IsValid (w, g) r ↔ r.MeetsScore s M ∧ ∃ x, r.Carries x ∧
          x.WellFormed R s.start B.addedTokens ∧
          r.bits = (encode s { x with bits := B.revealed R x }).bits) ∧
      (let declared := c.lengths.zip name.batchSizes
      let Has i n k :=
        k * (shapes.shape i).track ≤ (shapes.shape i).usableSlots ∧
        ∀ g, n - (P.constraints g).addedTokens ∈
          [shapes.longest i, shapes.longest i + 1]
      (∀ i < shapes.variants, ∃ n k, (n, k) ∈ declared ∧ Has i n k) ∧
        ∀ n k, (n, k) ∈ declared → ∃ i < shapes.variants, Has i n k) ∧
      ∀ i < shapes.variants, ∀ secrets (score : KL.Eval.Score),
        score.sum_level ∈ D.sum_levels →
        score.outlier_level ∈ D.outlier_levels →
        let Fits (r : ProofRequest) := r.WellFormed s (shapes.longest i) ∧
          ∃ x, r.Carries x ∧ x.score = score ∧ D.Permits x
        (∃ r, Fits r ∧ P.IsValid secrets r) ∧ (score.sum_level = some 0 →
          ∃ r, Fits r ∧ ∀ bits, ¬ P.IsValid secrets { r with bits })) ∧
    ∀ family ∈ c.definition.families,
      let m := c.definition.proves.elim family family.variant
      m.field "scales" = .secret ↔
        ∃ d, .atom (.file d) ∈ (m.field "constants").parts ∧
          ∃ label entries, c.contents.lookup d = some (.node label entries) ∧
            ∃ key x, (key, x) ∈ entries ∧
              .atom (.text "private") ∈ x.parts

end Statements
