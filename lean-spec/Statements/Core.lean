-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.DescriptionTools
import Statements.PickedDescriptions
import Statements.Repeated
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}

/-! **A check under the published keys.** A check of proofs _passes_ on the number of a length variant, bytes or none, and a proof-string tuple if both of the following hold.

- A batch layout $p$ is read off the number and the bytes (`KeyedIOP`).
- With BLAKE2b (`blake2bHash`), the check decides yes (`decides`) on the proof that consists of $p$, the published index key of $p$ and the proof-string tuple, in which the two published commit keys of $p$ replace the given ones. -/
def KeyedIOP.passes (I : KeyedIOP D) (i : ℕ)
    (batchLayout : Option Bytes) (proof : ProofStrings)
    (check : I.iop.Proof → Check Unit) : Bool :=
  (I.batchLayout i batchLayout).any fun p =>
    (decides (check (p, I.key p, { proof with
      weights.key := I.commitKey p (ofSafeguard := false)
      safeguard.key := I.commitKey p (ofSafeguard := true) }))).evaluate
        blake2bHash

/-! **The full request check with BLAKE2b.** Take a keyed IOP (`KeyedIOP`), the number of a length variant, bytes for a batch layout or none, a digest $C$ for the model, a proof-string tuple (`ProofStrings`), and a list of requests, each with a client string and an opening. The _verifier decision_ on a request says whether the full request check (`HolographicProtocol.checkAll`) passes (`KeyedIOP.passes`) for $C$ and the commitment to the safeguard in the tuple, once the request's client string has replaced the one in the tuple. -/
def KeyedIOP.answer (I : KeyedIOP D) (i : ℕ)
    (batchLayout : Option Bytes) (C : Commitment) (proof : ProofStrings)
    (requests : List (ProofRequest × Bytes × Bytes)) : List Bool :=
  requests.map fun (r, slotString, opening) =>
    I.passes i batchLayout { proof with slotString }
      (I.iop.checkAll C proof.safeguardCommitment r · opening)

/-! **Tensor extractors.** A _tensor extractor_ sees a digest and a query log, and returns tensors or nothing. It depends on no model class, protocol or key. -/
abbrev TensorExtractor : Type :=
  Commitment → Trace → Option Tensors

/-! **The error for several commitments.** The _error for several commitments_ at $l$ commitments, $n$ hash queries and $k$ proofs is the error for many proofs (`errorForAnyProtocol`) plus
$$\left\lfloor \frac{\max(l - 1, 0)}{7} \right\rfloor \cdot \frac{8 (m + 1)(m + 2)}{2^{256}}, \qquad m = n + 2^{49} k.$$ -/
def errorForManyCommitments (l n k : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (n + 2 ^ 49 * k : ℕ)
  errorForAnyProtocol n k +
    ((l - 1) / 7 : ℕ) * (8 * (m + 1) * (m + 2) / 2 ^ 256)

/-! **The soundness error.** The _soundness error_ at $n$ hash queries by the adversary is
$$\varepsilon(n) = \frac{n}{2^{128}} + \frac{1}{2^{115}} + \frac{32 (m + 1)(m + 2)}{2^{256}}, \qquad m = n + 2^{56}.$$ -/
def adaptiveSoundnessError (n : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (n + 2 ^ 56 : ℕ)
  (n : ℝ≥0∞) / 2 ^ 128 + 1 / 2 ^ 115 + 32 * (m + 1) * (m + 2) / 2 ^ 256

end Statements
