-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The protocol and the verifier of a set of keys, each given as a Room (Emit/Room). -/
import Direct.Written
import Emit.Room
import Proofs.Closed.AnyKeys
namespace Readable
open Statements
variable {last : ℕ} (room : Fin (last + 1) → Room) (files : ℕ → ByteArray)
/-- The first room names the commitments. -/
def writingOf (keys : Fin (last + 1) → Key) (IsSecret : Bool → (List ℕ → Scalar) → Prop) : Writing :=
  let N i := (room i).labels files (keys i); let named g := Named.mk ((N 0).label g) ((N 0).proofLabel g) ((N 0).indexLabel g) (IsSecret g)
  ⟨last, keys, named false, named true, (N · |>.batchLabel), (N · |>.batchIndexLabel), fun _ => files,
    (room 0).setup.laid.headD []⟩
/-- The keys to which the text expands, and what no verifier reads: secrets and provers. -/
structure Expanded where
  keys : Fin (last + 1) → Key
  expands : ∀ i, (room i).key files = .ok (keys i)
  IsSecret : Bool → (List ℕ → Scalar) → Prop
  proving : Proving (iopOf (writingOf room files keys IsSecret).parameters)
/-- **The verifier**, also for requests by slot. -/
def verifierOf (log : Bool) (i : ℕ) (layout : Option Bytes) (key : IndexKey) (C : Commitment) (proof : ProofStrings)
    (requests : List (ProofRequest × Bytes × Bytes)) (bySlot : List SlotRequest) : List Bool × List Bool :=
  let r := room (.ofNat _ i)
  match r.key files, decide (i ≤ last) with
  | .ok K, true => Proofs.Closed.runKeyed (K.kept (r.labels files K) {}) log layout key C proof requests bySlot
  | _, _ => (requests.map fun _ => false, bySlot.map fun _ => false)
variable {room files}
/-- **The protocol.** -/
noncomputable def Expanded.protocol (x : Expanded room files) (claim : ProtocolClaim) : ExplicitProtocol claim :=
  (writingOf room files x.keys x.IsSecret).protocol claim (p := x.proving)
end Readable
