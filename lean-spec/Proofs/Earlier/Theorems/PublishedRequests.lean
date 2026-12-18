-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PublishedBoxes
import Proofs.Family.PublishedRequests
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Non-vacuity: one decoding rule, batches of the declared sizes, and valid and invalid requests at each length.** The model class of each published protocol has exactly one decoding rule $D$ in its constraint blocks, and $D$ is standard (`IsStandard`). Its batches conform to batch shapes (`ExplicitProtocol.FormsBatches`), to which the rows on batch sizes and requests refer.
Each batch layout allows (`HolographicProtocol`) a request to prove exactly if $D$ permits (`KL.Eval.Scored.Permits`) a request with its score number (`KL.Eval.Score.number`) and its temperature, which follows the eight digits of the seed.
Take secrets, with model $M$ and constraint set $B$. The encoding (`encode`) of a request is valid (`ExplicitProtocol.IsValid`) exactly if the request is valid for $M$ and $B$. A request to prove is valid exactly if it meets its score (`ProofRequest.MeetsScore`) and has an underlying request that is well formed with the added tokens of $B$ (`KL.Eval.Request.WellFormed`) and whose encoding, with the bits that $B$ reveals (`KL.Eval.ConstraintSet.revealed`), has its safeguard bits.
A length variant _has_ length $n$ and size $k$ if its client slots fill $k$ slot tracks and, for each safeguard, $n$ less the added tokens (`KL.Eval.ConstraintSet.addedTokens`) is its length bound or one more. Each length variant has a declared length and its batch size (`Published`), and each such pair occurs.
Take a length variant, secrets, and a score whose levels $D$ lists. Consider the requests to prove that are well formed up to the length bound and have an underlying request with this score that $D$ permits. One of them is valid (`ExplicitProtocol.IsValid`). At sum level $0$, one of them isn't valid with any safeguard bits.
Take a model block at the model variant that the class definition names (`KL.Dsl.Model`). Its field `scales` is `private` if and only if a data file named in its field `constants` has an entry that contains the string `private`. -/
theorem publishedRequestsFollowClaims
    (files : AuxiliaryFiles) (name : Published) :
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
              .atom (.text "private") ∈ x.parts := by
  with_reducible_and_instances exact @Bridged.publishedRequestsFollowClaims files name

end Statements
