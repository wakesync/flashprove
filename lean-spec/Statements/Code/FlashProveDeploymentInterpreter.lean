-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveDeploymentCheck
import Statements.Code.FlashProvePartialInterpreter
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The provers of multi-protocol systems in FlashProve.** The descriptions of batch provers, judge models and same-weights proofs are read as by their translators, with tables for the batch provers, prover setups for the judge models, and any arrays for reference matrices and same-weights proofs.
The set of secrets isn't empty, and the following holds for each element. The tables are witnesses as under the extended prover check (`flashProveExtendedTranslator`). Judge models have witnesses (`JudgeProverSetup.HaveWitnesses`). Batch provers that share a commitment have the same committed matrix (`Tables.matrix`), and reference matrices match the weights (`SameWeightsVerifierDescription.Matches`).
The honest provers of a batch prover are those of its tables, under its domain separators (`HonestProvers.labelled`), and a judge model has those of its prover setup (`JudgeProverSetup.provers`). Randomness is drawn for each numbered commitment and for both secrets of each judge model, and is taken over (`drawShared`, `withShared`).
The committer of a reference matrix draws a tape and runs the commit program of its committing proof (`SameWeightsVerifierDescription.format`). The online prover of a same-weights proof draws a further tape, and also uses those of the weights and of the reference matrix (`SameWeightsProverDescription.onlineProver`). -/
def flashProveSystemTranslator :
    SystemTranslator flashProveCompatibilityCheck where
  provers z secrets Fits := {H |
    let data i (c : ℕ) :=
      withCommonTape ((z.batchProver i).proverDescription.programs c)
    ∃ (V : _ → ParsedVerifierDescription) (J : _ → Judge)
      (E : ∀ e, SameWeightsProverDescription (V (z.batchProverOf e))
        (data (z.batchProverOf e) 0))
      (tables : ∀ i, Tables (V i)) (alone scoresToTry : ∀ _, _)
      (setup : ∀ j, JudgeProverSetup (J j)) (place : ∀ _, _)
      (σ : Fin z.references → _) (σ' : Fin z.comparisons → _),
    (∀ e, (⟨_, (E e).sameWeights⟩ : Σ V, SameWeightsVerifierDescription V) ∈
        chosen ((z.comparison e).1.ReadAs
            (z.batchProver (z.batchProverOf e)).description) ∧
      (E e).text = (.replicate 11 0, [0]) ∧
      (E e).own = (z.comparison e).2) ∧
    (∀ i, let description := (z.batchProver i).description
      V i ∈ chosen fun V : ParsedVerifierDescription =>
        V.last = description.last ∧
        ∀ c, (description.raw c).ReadAs (V.variant (.ofNat _ c))) ∧
    (∀ j, J j ∈ (z.judge j).description.judge ∧ (setup j).description =
      (z.judge j).proverDescription.programs 0) ∧
    secrets.Nonempty ∧ (∀ x ∈ secrets, ∃ (own : ∀ i, (V i).iop.Secrets)
        (Fits' : ∀ i, (V i).iop.Provability) (held : ∀ j, (J j).iop.Secrets)
        (master : ∀ j, (E (z.committing j)).sameWeights.iop.Safeguard),
      (∀ i, x.own (.inl i) ≍ own i ∧ Fits (.inl i) ≍ Fits' i ∧
        (tables i).AreWitnesses (data i ·) (own i) fun p texts =>
          (V i).iop.Admitted p (withoutScores texts) ∧
          ((z.batchProver i).isRestricted p.1 → ∃ requests,
            Fits' i (own i) p requests ∧
            texts = requests.map fun r => (r.score :: r.prompt, r.output))) ∧
      (∀ i j g, z.commitmentOf i g = z.commitmentOf j g →
        (tables i).matrix (own i) g = (tables j).matrix (own j) g) ∧
      (∀ j, x.own (.inr j) ≍ held j ∧ (setup j).HaveWitnesses (held j)) ∧
      (∀ j, x.reference j ≍ master j) ∧
      ∀ e, (E e).sameWeights.Matches (own _).1
          (arrayOf (master (z.referenceOf e)).1)) ∧
    let program i g := oneTimeProgramOf ((V i).variant 0) (data i 0) g false
      ((V i).IsWeights, (V i).IsSafeguard)
    let program' j g := oneTimeProgramOf ⟨(J j).contents, none, false⟩
      (setup j).description g false (J j).conditions
    let cells := Finset.univ.sup fun (i, g) =>
      (Sum.elim program program' i g).cells
    let n := z.commitments + z.judges * 2
    let Shared := Fin n → RandomTape × Salts
    let provers i := ((tables i).provers (data i ·) (alone i)
      (scoresToTry i)).labelled (z.batchProver i).separators
    H.Shared = Shared ∧
    H.draw ≍ (inOrder fun _ : Fin n => drawShared cells) ∧
    (∀ i, H.provers (.inl i) ≍ provers i ∧ (H.use · (.inl i)) ≍
      fun shared : Shared => withShared (program i) (V i).format
        fun g => shared ((z.commitmentOf i g).castAdd _)) ∧
    (∀ j, H.provers (.inr j) ≍
        ((setup j).provers (place j)).under (z.judge j).separators ∧
      (H.use · (.inr j)) ≍ fun shared : Shared =>
        withShared (program' j) (J j).format fun g => shared
          (.natAdd _ (finProdFinEquiv (j, finTwoEquiv.symm g)))) ∧
    H.Tape = RandomTape ∧
    (∀ j, let E := E (z.committing j)
      H.committer j ≍ fun m : E.sameWeights.iop.Safeguard => do
        let offline := oneTimeProgramOf E.sameWeights.joint E.joint
          true false ((V (z.batchProverOf (z.committing j))).IsWeights, ⊤)
        let ρ ← RandomTape.sample offline.lines offline.cells
        let M := arrayOf m.1
        let e := z.committing j
        let P := E.sameWeights.iop.under
          ((z.batchProver (z.batchProverOf e)).separators.withReference
            (z.separators e))
        let own := E.sameWeights.format.committer false offline (fun _ => M)
          (fun _ => Function.update (σ j) 5 M) ρ
        pure (({ own with } : Committer P.safeguard), ρ)) ∧
    ∀ e, H.onlineProver e ≍ fun (memory : (provers (z.batchProverOf e)).Memory)
        (m : (E (z.committing (z.referenceOf e))).sameWeights.iop.Safeguard)
        (ρ : RandomTape) => do
      let online := batchProgramOf (E e).sameWeights.joint (E e).joint
      let τ ← RandomTape.sample online.lines online.cells
      pure ((E e).onlineProver memory.1.1 (arrayOf m.1) (σ' e)
        (memory.2.1.1 false) ρ τ)}

end Statements
