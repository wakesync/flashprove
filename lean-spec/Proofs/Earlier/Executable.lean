-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Executable
import Proofs.Earlier.Digests
import Proofs.Earlier.Steps
import Proofs.Earlier.VerifierDescription
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Raw verifier descriptions that this page covers.** A raw verifier description is _covered_ if the length variant that it is read as, should there be one, gives a constrained model (`constrainedModelOf`). The program doesn't require this, but the note of a stored result shows it (`noteShowsModel`). As for a verifier description (`ParsedVerifierDescription`), the parameter `models` may be changed. -/
def RawVerifierDescription.Covered (raw : RawVerifierDescription)
    (models := constrainedModelOf) : Prop :=
  ∀ F, raw.ReadAs F → (models F).isSome

/-! **A proof under the keys of a raw verifier description.** A batch layout and the strings of a proof form a proof with these three keys, which replace those in the strings. -/
def RawVerifierDescription.proof (raw : RawVerifierDescription)
    {P : HolographicProtocol} (p : P.BatchLayout) (files : ProofStrings) :
    P.Proof :=
  (p, raw.key p, { files with
    weights.key := raw.commitKey p false
    safeguard.key := raw.commitKey p true })

/-! **Deliveries.** A version of the program checks a _delivery_. This consists of the version, a commitment to weights, a batch layout as bytes or none, the strings of a proof (`ProofStrings`), a list of requests and a list of requests by slot, both as the program takes them. Each request has a prompt, which begins with the score (`request`), an output, a proof string, which stands in for the client's string of the proof, bits and an opening. -/
structure Delivery where
  version : String
  commitment : Commitment
  batchLayout : Option Bytes
  proof : ProofStrings
  requests : List KL.Klv.Asked
  bySlot : List KL.Klv.Veiled

/-! **Checked length variants.** For a version of the program, a _checked length variant_ is a raw verifier description for which this version stores a result (`RawVerifierDescription.cached`), together with the length variant of a verifier description that it is read as. If the raw verifier description is covered, such a length variant exists (`Proved.programChecksDescription`). -/
structure CheckedVariant (version : String) where
  raw : RawVerifierDescription
  stored : (raw.cached version).isSome
  verifierDescription : ParsedVerifierDescription
  variant : Fin (verifierDescription.last + 1)
  read : raw.ReadAs (verifierDescription.variant variant)

/-! **The executable verifier.** The _verifier program_ is compiled from the implementation. In one of its calls, with or without logging, it reads a raw verifier description and a delivery from files, calls the following function on them and prints the answer: a decision for each request and for each request by slot. The function reads only the raw verifier description and the delivery. How it works need not be read, as `Proved.executableVerifier_eq_leanVerifier` gives its value. -/
def executableVerifier (logging : Bool) (d : Delivery)
    (D : CheckedVariant d.version) : List Bool × List Bool :=
  KL.Entry.verifyFile d.version D.raw.statement logging d.commitment
    d.proof.safeguardCommitment d.proof.shared
    (d.batchLayout.map List.toByteArray) d.proof.links
    (D.raw.cached d.version) d.requests d.bySlot

/-! **Decisions with BLAKE2b.** Take a commitment to weights, a proof, and two lists as in a delivery (`Delivery`). Under the commitment to a safeguard that the proof names, each request gets all checks (`HolographicProtocol.checkAll`), with its own client's string, and each request by slot the check without texts (`HolographicProtocol.checkWithoutMessages`). A request without a score is rejected. Each hash query is answered by the hash function built from BLAKE2b (`blake2bHash`). -/
def HolographicProtocol.decisions (P : HolographicProtocol)
    (C : Commitment) (π : P.Proof) (requests : List KL.Klv.Asked)
    (bySlot : List KL.Klv.Veiled) : List Bool × List Bool :=
  let (p, key, strings) := π
  let C' := strings.safeguardCommitment
  let passes (check : Check Unit) := (decides check).evaluate blake2bHash
  (requests.map fun
    | ⟨([], _), _, _⟩ => false
    | ⟨(score :: prompt, output, file), bits, opening⟩ =>
      passes (P.checkAll C C' ⟨prompt, output, score, bits⟩
        (p, key, { strings with slotString := file.toList }) opening.toList),
  bySlot.map fun ⟨slot, bits, opening⟩ =>
    passes (P.checkWithoutMessages C C' ⟨slot, bits, opening.toList⟩ π))

/-! **The Lean verifier: all checks with BLAKE2b.** The _Lean verifier_ takes a length variant of a verifier description, the index commitments, as part of a raw verifier description, and a delivery. The delivery has to have bytes for a batch layout exactly if the length variant's requests share slots, and these bytes, or the empty string, have to stand for a batch layout (`ParsedVerifierDescription.readBatchLayout`). Otherwise everything is rejected.
At this batch layout and with the keys that the index commitments give (`RawVerifierDescription.proof`), it decides on each request (`HolographicProtocol.decisions`). -/
def leanVerifier {models} (V : ParsedVerifierDescription models)
    (i : Fin (V.last + 1)) (raw : RawVerifierDescription) (d : Delivery) :
    List Bool × List Bool :=
  match if d.batchLayout.isSome = V.sharedSlots i
    then V.readBatchLayout (i, d.batchLayout.getD []) else none with
  | none => (d.requests.map fun _ => false, d.bySlot.map fun _ => false)
  | some p => V.iop.decisions d.commitment (raw.proof p d.proof)
      d.requests d.bySlot

end Statements
