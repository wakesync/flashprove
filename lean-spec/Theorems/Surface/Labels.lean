-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Interpreter
import Statements.Surface.Code.Programs
import Statements.Surface.Code.RustBox
import Statements.Surface.Code.TwinsBoxes
import Proofs.Bridge.LabelsFix

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Labels contain digests of the verifiers.** Fix auxiliary files (`AuxiliaryFiles`), a name (`ProtocolName`) and a build of the Lean verifier program ("Lean verifier program on cache files" of STATEMENTS.html, `VerifierProgram`). A label _holds_ a byte string $x$ _at place_ $j \in \mathbb N$ if its bytes $j, \dots, j + 63$ are the concrete hash of $x$ (`concreteHash`) in lower-case hexadecimal digits. An IOP _names_ a verifier text $T = (T_b, T_w, T_g)$ (`VerifierText`) if the proof labels of its encodings hold $T_w$ and $T_g$ at place $64$. Let $\mathcal T$ be the interpreter ("The interpreter of verifier texts (Lean)" of STATEMENTS.html) and $\Lambda$ the labels.
Let $\Pi$ be the IOP of the published protocol ("The published protocols" of STATEMENTS.html), $p$ a batch layout and $i$ its position in the list of indices (`HolographicIOP`), taken as the number of a length variant. The program's class text $u$ for $i$ begins with the line `spec 3` and the source code ("The printer of class definitions (Lean)" of STATEMENTS.html) of the class definition in the protocol's model class (`ModelClass`). Suppose that the program has a key cache for $i$, or that the Rust verifier accepts some batch for $i$ (`RustVerifier`), and let $T$ be the program's verifier text for $i$. Then $\Pi$ names $T$, the label of the index of $p$ holds $T_b$ at place $64$, and the explicit verifier ("The explicit verifiers (Lean)" of STATEMENTS.html) at $i$ is the verifier of $\mathcal T$ on $T$ and $\Lambda(\Pi, p)$. The source-code digest of $T$ is the file digest (`fileDigest`) of $u$.
Let $\Pi$ be the IOP of the same-weights protocol ("The published same-weights protocols" of STATEMENTS.html) and $p$ a batch layout. Suppose that the program has a same-weights cache, or that the Rust verifier accepts some same-weights proof, and let $T$ be the program's verifier text for same-weights proofs. Then $\Pi$ names $T$, the batch label of $p$ holds $T_b$ at place $0$, and the same-weights verifier ("The same-weights verifiers (Lean)" of STATEMENTS.html) is that of $\mathcal T$ on $T$ and $\Lambda(\Pi, p)$. -/
theorem labelsContainVerifierDigests
    (files : AuxiliaryFiles) (n : ProtocolName) (build : ℕ) :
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
          textInterpreter.sameWeights T (P.labels p) := by
  with_reducible_and_instances exact @_root_.Bridge.labelsContainVerifierDigests files n build

end Statements.Surface
