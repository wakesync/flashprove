-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedGamesRust.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.Code.RustBox
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
namespace Statements

def Stated.rustVerifierAcceptsNoMore : Prop :=
  ∀
    (files : AuxiliaryFiles) (keys : Bytes),
    let R := rustVerifier files
    (∀ n i, ∃ key weightsKey safeguardKey,
      let P := (publishedProtocols files).protocol n |>.iop
      (∀ layout C strings requests bySlot,
        R.batch n i keys layout C strings requests bySlot →
        (bySlot = [] → requests ≠ []) ∧
        ∃ bytes ∈ [layout, some (layout.getD [])],
          explicitSlotVerifier files n (logging := false) i bytes key C
              { strings with
                weights.key := weightsKey, safeguard.key := safeguardKey }
              requests bySlot =
            (.replicate requests.length true,
              .replicate bySlot.length true)) ∧
      ∀ C string,
        (R.commit n i keys (ofSafeguard := false) C string →
          (P.weights.passes (ofSafeguard := false) P.drawString C
            (weightsKey, string)).evaluate blake2bHash = true) ∧
        (R.commit n i keys (ofSafeguard := true) C string →
          (P.safeguard.passes (ofSafeguard := true) P.drawString C
            (safeguardKey, string)).evaluate blake2bHash = true)) ∧
    ∀ n, ∃ key, ∀ C M r strings opening,
      R.sameWeights n keys C M r strings opening →
      sameWeightsVerifier files n (logging := false) C M
        { r with bits := 0 }
        { strings with weights.key := key } opening

end Statements
