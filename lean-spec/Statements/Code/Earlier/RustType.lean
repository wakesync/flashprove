-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.PlainSlots
import Statements.Code.Earlier.Twins
set_option autoImplicit false
namespace Statements

/-! **The type of the Rust verifier.** Each entry says on which inputs a call of the program ends with a yes. All calls take a string that has the keys.

- A _batch call_ takes a name, the number of a length variant and the further inputs of an explicit verifier with requests by slot (`SlotVerifier`).
- A _commit call_ takes a name, the number of a length variant, the choice of weights or safeguard, a digest and a commit string.
- A _same-weights call_ takes the inputs of a same-weights verifier ("The same-weights verifiers (Lean)" of STATEMENTS.html). -/
structure RustVerifier where
  batch : Published → (variant : ℕ) → (keys : Bytes) →
    (batchLayout : Option Bytes) → Commitment → ProofStrings →
    List (ProofRequest × Bytes × Bytes) → List SlotRequest → Prop
  commit : Published → (variant : ℕ) → (keys : Bytes) →
    (ofSafeguard : Bool) → Commitment → (commitString : Bytes) → Prop
  sameWeights : PublishedSameWeights → (keys : Bytes) →
    (C M : Commitment) → ProofRequest → ProofStrings → (opening : Bytes) →
    Prop

/-! **The type of the verifier on cache files.** The one entry says on which inputs the program ends with a yes. It takes two cache files and the inputs of a batch call (`RustVerifier`). -/
structure CachedVerifier where
  accepts : (written read : Bytes) → Published → (variant : ℕ) →
    (keys : Bytes) → (batchLayout : Option Bytes) → Commitment →
    ProofStrings → List (ProofRequest × Bytes × Bytes) → List SlotRequest →
    Prop

end Statements
