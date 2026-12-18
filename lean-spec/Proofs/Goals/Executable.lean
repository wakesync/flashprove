-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.Executable
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.executableVerifier_eq_leanVerifier : Prop :=
  ∀ (logging : Bool)
    (d : Delivery) (D : CheckedVariant d.version),
    executableVerifier logging d D =
      leanVerifier D.verifierDescription D.variant D.raw d

def Goal.programChecksDescription : Prop :=
  ∀ (raw : RawVerifierDescription)
    (version : String),
    ((raw.cached version).isSome →
      (raw.Covered → ∃ V : ParsedVerifierDescription,
        V.last = 0 ∧ raw.ReadAs (V.variant 0)) ∧
      ∀ (V : ParsedVerifierDescription) (p : V.iop.BatchLayout),
        raw.ReadAs (V.variant p.1) →
        ∀ check ∈ [V.iop.keyPasses p (raw.key p),
            V.iop.weights.keyPasses (raw.commitKey p false),
            V.iop.safeguard.keyPasses (raw.commitKey p true)],
          check.evaluate blake2bHash = true) ∧
    (raw.cached version = none →
      ∀ spec log (C C' : Commitment) files batchLayout links requests bySlot,
        KL.Entry.verifyFile version spec log C C' files batchLayout links
          (raw.cached version) requests bySlot =
        (requests.map fun _ => false, bySlot.map fun _ => false))

end Statements
