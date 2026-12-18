-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Labels.lean. -/
import Statements.Surface.Code.Interpreter
import Statements.Surface.Code.Programs
import Statements.Surface.Code.RustBox
import Statements.Surface.Code.TwinsBoxes

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.labelsContainVerifierDigests : Prop :=
  ∀ (files : AuxiliaryFiles) (n : ProtocolName) (build : ℕ),
    let digit (d : UInt8) := if d < 10 then 48 + d else 87 + d
    let digits (byte : UInt8) := [byte / 16, byte % 16].map digit
    let Holds (label : Bytes) (place : ℕ) (text : Bytes) :=
      (label.drop place).take 64 = (concreteHash text).flatMap digits
    let Names (P : HolographicIOP) (T : VerifierText) :=
      Holds P.weights.proofLabel 64 T.weights ∧
        Holds P.safeguard.proofLabel 64 T.safeguard
    let (L, R) := (verifierProgram files n build, rustVerifier files n)
    (let protocol := publishedProtocols files n
    let P := protocol.iop
    ∀ p, let i := P.indexOf p
      (∃ code ∈ classPrinter protocol.modelClass.definition,
        ∃ rest, L.classText i = "spec 3\n" ++ code ++ rest) ∧
      ((∃ keys file, L.IsKeyCache i keys file) ∨
        (∃ keys layout C C' shared requests bySlot,
          R.batch i keys layout C C' shared requests bySlot) →
      let T := L.text i
      Names P T ∧ (∃ I ∈ P.index p, Holds I.label 64 T.batch) ∧
        explicitVerifier files n i = textInterpreter.verify T (P.labels p) ∧
        textInterpreter.classDigest T = fileDigest (L.classText i))) ∧
    let P := (sameWeightsProtocols files n).iop
    ∀ p, (∃ keys file, L.IsSameWeightsCache keys file) ∨
        (∃ keys C C₀ r shared part, R.sameWeights keys C C₀ r shared part) →
      let T := L.sameWeightsText
      Names P T ∧ Holds (P.batchLabel p) 0 T.batch ∧
        sameWeightsVerifier files n =
          textInterpreter.sameWeights T (P.labels p)

end Statements.Surface
