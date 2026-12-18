-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Protocols

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Verifier texts, labels and their interpreter.** A _verifier text_ $T = (T_b, T_w, T_g)$ consists of three byte strings, which are meant to describe the checks of a batch, and the checks of commit and link proofs for weights and for safeguards.
The _labels_ $\Lambda(\Pi, p)$ of an IOP $\Pi$ at a batch layout $p$ (`HolographicIOP`) are the list of the batch label of $p$, the label of the index of $p$ (`PublicIndex`), and for each of the two encodings (`Encoding`) its commit-key label, its proof label and the label of its index. A missing index has the empty label.
An _interpreter_ is given a verifier text and a list of labels, and neither a name nor auxiliary files. It has a verifier of requests for one length variant, as in `ExplicitVerifier`, and a verifier of same-weights proofs. It also reads a string from a verifier text, its _source-code digest_. -/
structure VerifierText where
  (batch weights safeguard : Bytes)
def HolographicIOP.labels (P : HolographicIOP) (p : P.BatchLayout) :
    List Bytes :=
  let ofIndex (I : Option PublicIndex) := I.elim [] (·.label)
  let ofEncoding {role Secret} (S : Encoding role Secret) :=
    [S.label, S.proofLabel, ofIndex S.index]
  [P.batchLabel p, ofIndex (P.index p)] ++
    ofEncoding P.weights ++ ofEncoding P.safeguard
structure TextInterpreter where
  verify : VerifierText → (labels : List Bytes) →
    (batchLayout : Option Bytes) → IndexKey → (C C' : Commitment) →
    SharedProof → List (ProofRequest × SlotProof) → List SlotRequest →
    List Bool × List Bool
  sameWeights : VerifierText → (labels : List Bytes) →
    (C C₀ : Commitment) → ProofRequest → SharedProof → SlotProof → Bool
  classDigest : VerifierText → String

end Statements.Surface
