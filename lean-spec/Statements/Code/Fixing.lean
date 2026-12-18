-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Core
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **Binding and soundness with two extractors.** Let $T$ be a translator for a validity checker (`Translator`), and let $\mathcal E$ and $\mathcal E'$ be tensor extractors (`TensorExtractor`), the first for the model and the second for the constraints. FlashProve under $T$ _binds and is sound on tensors_ with $\mathcal E$ and $\mathcal E'$ if the following conditions hold.

- It is binding on digests alone (`BindsDigests`) with the soundness error (`adaptiveSoundnessError`).
- $\mathcal E$ binds openings (`BindsOpenings`) of weights, and $\mathcal E'$ of safeguards, both with the binding error for any verifier description (`bindingErrorForAnyProtocol`).
- $\mathcal E$ and $\mathcal E'$ are sound for any proofs (`SoundForAnyProofs`), for the condition that a request is satisfied on tensors (`SpecOnTensors.IsValid`), with the error for several commitments (`errorForManyCommitments`).
- The map from a digest and a query log to the results of $\mathcal E$ and $\mathcal E'$ is stable (`IsStable`) with the binding error for any verifier description. -/
def BindsAndIsSound (T : Translator K) (E E' : TensorExtractor) : Prop :=
  let b := bindingErrorForAnyProtocol
  BindsDigests T E E' adaptiveSoundnessError ∧
  BindsOpenings T E (·.iop.weights) (ofSafeguard := false)
    (·.translated.weights) b ∧
  BindsOpenings T E' (·.iop.safeguard) (ofSafeguard := true)
    (·.translated.safeguard) b ∧
  SoundForAnyProofs T SpecOnTensors.Holds E E' errorForManyCommitments ∧
  IsStable (fun C Q => (E C Q, E' C Q)) b

/-! **Proofs that meet their score.** Take a tensor extractor $\mathcal E$, a digest $C$ for the model and a query log $Q$. A proof under any parameters (`AnyProof`), with model class on tensors $s$ and request $r$, _meets its score_ if both of the following hold.

- The request $r$ is well formed (`SpecOnTensors.WellFormed`) up to the length bound of the proof's length variant.
- Some weights of the IOP have tensors $W$ such that $\mathcal E(C, Q) = W$ and $r$ meets its score for $W$ (`SpecOnTensors.MeetsScore`). -/
def AnyProof.MeetsScore (E : TensorExtractor) (C : Commitment)
    (Q : Trace) : AnyProof T → Prop
  | ⟨pp, r, proof, _⟩ =>
    pp.onTensors.WellFormed r
      (pp.shapes.longest (pp.iop.indexOf proof.layout)) ∧
    ∃ w, let W := pp.translated.weights w
      W ∈ E C Q ∧ pp.onTensors.MeetsScore W r

end Statements
