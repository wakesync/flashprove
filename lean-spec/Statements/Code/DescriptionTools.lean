-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Executable
import Statements.Code.Framings
import Statements.DescriptionTools
set_option autoImplicit false
namespace Statements
variable {D : Type}

/-! **Pairs of protocol descriptions.** These are pairs of a verifier description and a prover description. -/
abbrev Descriptions (Verifier Prover : Type) : Type := Verifier × Prover
abbrev Descriptions.verifier {V P} : Descriptions V P → V := fun (d, _) => d
abbrev Descriptions.prover {V P} : Descriptions V P → P := fun (_, d) => d

/-! **Protocol validity checkers.** A _protocol validity checker_, or _validity checker_, has the following entries. Definitions take any validity checker $K$, and the theorems are about that of FlashProve (`flashProveChecker`), or of judge models (`judgeModelChecker`).

Types of verifier descriptions and prover descriptions, as they are stored, and of _commit-proof data_. A verifier description has commit-proof data for each secret. They are meant to be what the commit proof of this secret depends on.
Four _validity checks_.

- The _verifier-description check_ tests a verifier description against a model class and protocol parameters.
- The _key-coverage check_ tests, for a model class and protocol parameters, that a verifier description covers their keys.
- The _prover-description check_ tests a prover description against a verifier description, and returns the proof bound (`ProofBound`).
- The _shared-commitment check_ tests several pairs of a verifier description and a prover description on one commitment to weights, each with a number of link proofs.
The domain separators that are written in a verifier description, its _published separators_ (`DomainSeparators`). -/
structure ValidityChecker where
  (VerifierDescription ProverDescription CommitPart : Type)
  commitPart : VerifierDescription → SecretKind → CommitPart
  checkVerifierDescription : Spec → ProtocolParameters →
    VerifierDescription → Bool
  coversKeys : Spec → ProtocolParameters →
    VerifierDescription → Bool
  checkProverDescription : VerifierDescription → ProverDescription →
    Option ProofBound
  checkShared : List (VerifierDescription × ProverDescription × ℕ) → Bool
  publishedSeparators : VerifierDescription → DomainSeparators

/-! **Description-to-IOP translators.** A _description-to-IOP translator_, or _translator_, for the protocol descriptions of a validity checker $K$ has the following entries. Definitions take any translator $T$, and the theorems are about that of FlashProve (`flashProveTranslator`), or of judge models (`judgeModelTranslator`).

Maps from a verifier description to a keyed IOP (`KeyedIOP`) and to the batch shapes of its length variants (`BatchShapes`), and tensor readers (`TensorReaders`).
An oracle algorithm that makes the domain separators of a verifier description, and one that checks given domain separators for a length variant (`BatchShapes`).
For several pairs of a verifier description and a prover description, and a set of joint secrets, a set of joint provers (`JointProvers`). -/
structure Translator (K : ValidityChecker) where
  translate : K.VerifierDescription → KeyedIOP K.ProverDescription
  shapes : K.VerifierDescription → BatchShapes
  read : TensorReaders
  separators : K.VerifierDescription →
    DeterministicAlgorithm DomainSeparators
  checkSeparators : K.VerifierDescription → DomainSeparators → (variant : ℕ) →
    DeterministicAlgorithm Bool
  jointProvers : ∀ {last : ℕ} (member : Fin (last + 1) →
      Descriptions K.VerifierDescription K.ProverDescription),
    let P i := (translate (member i).verifier).iop
    Set (∀ i, (P i).Secrets) → Set (JointProvers P)

end Statements
