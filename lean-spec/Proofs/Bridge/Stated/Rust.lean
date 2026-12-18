-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/Rust.lean. -/
import Statements.Surface.Code.RustBox
import Statements.Surface.Code.TwinsBoxes

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.rustVerifierAcceptsNoMore : Prop :=
  ∀ (files : AuxiliaryFiles) (n : ProtocolName),
    let R := rustVerifier files n
    let P := (publishedProtocols files n).iop
    ∀ i, ∃ read, ReadsKeyStrings (explicitVerifier files n) i read ∧
      ∀ keys, let (key, weightsKey, safeguardKey) := read keys
      (∀ layout C C' shared requests bySlot,
        R.batch i keys layout C C' shared requests bySlot →
        (bySlot = [] → requests ≠ []) ∧
        ∃ bytes ∈ [layout, some (layout.getD [])],
          explicitVerifier files n i bytes key C C'
              { shared with
                weights.key := weightsKey, safeguard.key := safeguardKey }
              requests bySlot =
            (.replicate requests.length true,
              .replicate bySlot.length true)) ∧
      ∀ C string,
        (R.commit i keys .weights C string →
          (P.acceptsCommitString P.weights C
            (weightsKey, string)).evaluate blake2bHash = true) ∧
        (R.commit i keys .safeguard C string →
          (P.acceptsCommitString P.safeguard C
            (safeguardKey, string)).evaluate blake2bHash = true)

def New.rustVerifierComparesNoMore : Prop :=
  ∀ (files : AuxiliaryFiles) (n : ProtocolName),
    let V := sameWeightsVerifier files n
    ∃ read : Bytes → IndexKey,
      (∀ C C₀ r shared part, V C C₀ r shared part →
        read (keyString {} shared.weights.key {}) = shared.weights.key) ∧
      ∀ keys C C₀ r shared part,
        (rustVerifier files n).sameWeights keys C C₀ r shared part →
        V C C₀ { r with bits := 0 }
          { shared with weights.key := read keys } part

end Statements.Surface
