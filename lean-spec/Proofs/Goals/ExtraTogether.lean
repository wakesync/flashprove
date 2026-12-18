-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveDeploymentInterpreter
import Statements.Running
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
import Proofs.Earlier.PickedMasters
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.systemsAreCompleteAndHide : Prop :=
    let X := @SystemTools.mk flashProveChecker judgeModelChecker
      flashProveTranslator flashProveExtendedProverCheck judgeModelTranslator
      flashProveSameWeightsChecker flashProveSameWeightsTranslator
    let Systems := MultiProtocolSystem X flashProveCompatibilityCheck
    let provers := flashProveSystemTranslator.provers
    (∀ (z : Systems) secrets Provable, ∀ H ∈ provers z secrets Provable,
      let Z := z.translated.prover H secrets Provable
      ((∀ i, (H.provers i).DrawWithoutQueries) ∧
        (∀ j m, (H.committer j m).QueryBound 0) ∧
        ∀ e memory m ρ, (H.onlineProver e memory m ρ).QueryBound 0) ∧
      z.translated.index.toRandomized.QueryBound (2 ^ 60) ∧
      Z.QueryBound 0 (2 ^ 56) ∧
      ∀ hash, ∃ keys ∈ z.translated.index.evaluate hash,
        ∀ n k (session : Z.Session n k),
        ∀ view ∈ ((session.real keys).run hash).support,
          z.translated.AllPass session.secrets.val hash keys view.proofs) ∧
    ∃ simulator : ∀ z : Systems, StatefulSimulator
        (∀ i, (z.translated.iop i).Keys) Unit z.translated.Step
        (Commitment × StepAnswer),
      ∀ (ι : Type) (z : ι → Systems) (H secrets Provable : ∀ _, _),
      (∀ a, H a ∈ provers (z a) (secrets a) (Provable a)) →
      ∀ (N J : ℕ) (t : StepCount),
      (∀ a, ∑ i, (((z a).batchProver i).chosen.links + 1) ≤ N ∧
        (z a).judges ≤ J) →
      let Hides (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge
        (fun a => (z a).translated.index)
        (fun a => (z a).translated.prover (H a) (secrets a) (Provable a))
        (simulator <| z ·) (fun _ => t)
        fun n _ => if n ≤ 2 ^ 64 then ε else 1
      Hides ((N + 1) * t / 2 ^ 154 + J * t ^ 2 / 2 ^ 172) ∧
      ((∀ a, (z a).judges = 0) →
        Hides ((N + 1) * t / 2 ^ 156))

def Goal.systemProversExist : Prop :=
  ∀
    (z : MultiProtocolSystem (@SystemTools.mk flashProveChecker
        judgeModelChecker
      flashProveTranslator flashProveExtendedProverCheck judgeModelTranslator
      flashProveSameWeightsChecker flashProveSameWeightsTranslator)
      flashProveCompatibilityCheck),
    let provers := flashProveSystemTranslator.provers z
    let I i := (z.batchProver i).translated
    let U e := flashProveSameWeightsTranslator.translate
      (z.batchProver (z.batchProverOf e)).description (z.comparison e).verifier
    ((∀ j, z.referenceOf (z.committing j) = j) ∧
      (∀ j, (z.judge j).published.translated =
        judgeModelTranslator.translate (z.judge j).description) ∧
      ∀ e (pp : SameWeightsParameters flashProveTranslator
          flashProveSameWeightsTranslator),
        (pp.description, pp.sameWeights) =
          ((z.batchProver (z.batchProverOf e)).description,
              (z.comparison e).verifier) →
        pp.published.translatedComparison = U e) ∧
    (∀ (judges : ∀ j, _) (g : ∀ i, Option (I i).iop.Safeguard),
      Set.InjOn (z.commitmentOf · (ofSafeguard := true)) {i | (g i).isSome} →
      let Extends (x : z.translated.Secrets) Provable :=
        (∀ j, x.own (.inr j) = judges j) ∧
        (∀ i, ∀ own ∈ g i, (x.own (.inl i)).safeguard = own) ∧
        (provers {x} Provable).Nonempty
      let c := (z.commitmentOf · (ofSafeguard := false))
      (∀ reference (y : ∀ e, (U e).iop.Secrets)
          (w : ∀ i, Option (I i).iop.Weights),
        (∀ e, (y e).safeguard ≍ reference (z.referenceOf e) ∧ ∃ S, y e ∈ S ∧
          ((U e).provers ((z.batchProver (z.batchProverOf e)).proverDescription,
            (z.comparison e).prover) S).Nonempty) →
        Set.InjOn (Sum.elim c (c ∘ z.batchProverOf))
          {a | ∀ i, a = .inl i → (w i).isSome} →
        ∃ x, Extends x ⊥ ∧ x.reference = reference ∧
          (∀ i, ∀ own ∈ w i, (x.own (.inl i)).weights = own) ∧
          ∀ e, let i := z.batchProverOf e
            (I i).weights (x.own (.inl i)).weights =
              (U e).weights (y e).weights) ∧
      (∀ secrets Provable, (provers secrets Provable).Nonempty → ∀ x₀ ∈ secrets,
        ∀ w : ∀ i, Option (I i).iop.Weights,
        Set.InjOn c {i | (w i).isSome} →
        (∀ i e, (w i).isSome → c i ≠ c (z.batchProverOf e)) →
        ∃ x, Extends x ⊥ ∧ x.reference = x₀.reference ∧
          (∀ i, ∀ own ∈ w i, (x.own (.inl i)).weights = own) ∧
          ∀ e, let i := z.batchProverOf e
            (x.own (.inl i)).weights = (x₀.own (.inl i)).weights) ∧
      (z.uniform ∨ z.referenceOf.Injective → ∀ (group : Fin z.batchProvers → ℕ)
          (w : ∀ i, Option (I i).iop.Weights),
        (∀ i j, c i = c j → group i = group j) →
        (∀ e e', z.referenceOf e = z.referenceOf e' →
          group (z.batchProverOf e) = group (z.batchProverOf e')) →
        Set.InjOn group {i | (w i).isSome} →
        ∃ x, Extends x ⊥ ∧ ∀ i, ∀ own ∈ w i, (x.own (.inl i)).weights = own) ∧
      (z.uniform → ∃ x, Extends x ⊤)) ∧
    ∀ secrets Provable, (provers secrets Provable).Nonempty → ∀ x ∈ secrets,
      let W i := (I i).weights (x.own (.inl i)).weights
      let G i := (I i).safeguard (x.own (.inl i)).safeguard
      (∀ i j, (z.commitmentOf i (ofSafeguard := false) =
          z.commitmentOf j (ofSafeguard := false) → W i = W j) ∧
        (z.commitmentOf i (ofSafeguard := true) =
          z.commitmentOf j (ofSafeguard := true) → G i = G j)) ∧
      ∀ e, ∃ m, m ≍ x.reference (z.referenceOf e) ∧
        ∀ compared ∈ flashProveSameWeightsChecker.check
          (z.batchProver (z.batchProverOf e)).description
            (z.comparison e).verifier,
        sameWeightsRelation.IsValid compared (W (z.batchProverOf e))
          ((U e).safeguard m) emptyRequest

end Statements
