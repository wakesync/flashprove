-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.ManyProofs
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.requestInTwoChecks : Prop :=
  ∀ (P : HolographicProtocol) (h : Hash)
    (C C' : Commitment) (r : ProofRequest) (p key)
    (strings : ProofStrings) (opening other : Bytes),
    let x := r.score :: r.prompt
    (decides (P.checkAll C C' r (p, key, strings) opening)).evaluate h ↔
      P.Allows p x ∧ strings.safeguardCommitment = C' ∧
      (P.verify C x r.output (p, key, strings)).evaluate h ∧
      (decides (P.checkWithoutMessages C C'
        ⟨slotNumber strings.slotString, r.bits, opening⟩
        (p, key, { strings with slotString := other }))).evaluate h

def Goal.slotBinds : Prop :=
  ∀ (V : ParsedVerifierDescription) (n : ℕ)
    (adversary : RandomizedAlgorithm ((Commitment × Commitment) ×
      V.iop.Proof × (Bool → ProofRequest × Bytes × Bytes)))
    (few : adversary.QueryBound n),
    Prob (do
        let ((C, C'), (p, key, strings), sent) ← adversary
        let passes i := let (r, slotString, opening) := sent i
          (decides (V.iop.checkAll C C' r
            (p, key, { strings with slotString }) opening)).toRandomized
        let slot i := slotNumber (sent i).2.1
        let rest i := { (sent i).1 with score := 0 }
        pure ((← passes false) ∧ (← passes true) ∧
          slot false = slot true ∧ rest false ≠ rest true))
      {won | won} ≤ fixedBindingError n

def Goal.soundWithSmallerError : Prop :=
  ∀
    (verifierDescription : ParsedVerifierDescription),
    ∃ (extractor :
        Commitment → Trace → Option verifierDescription.iop.Weights)
      (extractor' :
        Commitment → Trace →
          Option verifierDescription.iop.Safeguard),
      (∀ variants, variants = Finset.univ ∨ variants.card = 1 →
        let P := verifierDescription.iopFor variants
        let SoundAt ε := SoundForManyWith P extractor ε ∧
          SoundOnRequests P extractor extractor' ε
        SoundAt (if ∀ i ∈ variants, verifierDescription.HasSmallError i
          then reducedError else soundnessErrorForMany)) ∧
      BindsWith verifierDescription.iop.commit extractor fixedBindingError ∧
      BindsWith verifierDescription.iop.commitSafeguard
        extractor' fixedBindingError

end Statements
