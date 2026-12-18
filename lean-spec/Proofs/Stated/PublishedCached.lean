-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems in an earlier form, for the proofs in Proofs/Family. -/
import Statements.Code.CompareBoxes
import Proofs.Earlier.Twins
set_option autoImplicit false
noncomputable section
namespace Statements

def Stated.cachedVerifierAcceptsOnlyWhatPasses : Prop :=
  ∀
    (files : AuxiliaryFiles) (keys : Bytes),
    ∀ name i, ∃ key weightsKey safeguardKey,
      ∀ written read layout C strings requests bySlot,
        (cachedVerifier files).accepts written read name i keys layout C
          strings requests bySlot →
        explicitSlotVerifier files name (logging := false) i layout key C
            { strings with
              weights.key := weightsKey, safeguard.key := safeguardKey }
            requests bySlot =
          (requests.map fun _ => true, bySlot.map fun _ => true) ∨
        written ≠ read ∧ (hash written).evaluate blake2bHash =
          (hash read).evaluate blake2bHash

end Statements
