-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same-weights protocol of a room, and its verifier. -/
import Top.TwinIop
import Emit.Room
import Proofs.Closed.TwinKeys
namespace Readable
open Statements
variable (r : Room) (files : ℕ → ByteArray)
/-- The twin's key, with its labels. -/
def Room.twinning : Except String (Key × Labels) := do
  let some R := r.root | throw "no root"
  let K ← r.key files
  let J ← r.twin R K
  pure (J, r.twinLabels files R K J)
/-- Any matrices of the right sizes are secrets. -/
noncomputable def Key.comparison (J : Key) (N : Labels) : HolographicProtocol :=
  let named g := Named.mk (N.label g) (N.proofLabel g) (N.indexLabel g) fun _ => True
  twinIop (J.seen.twinParameters ⟨named false, named true, N.batchLabel, N.batchIndexLabel, N.files, .empty⟩) ()
/-- The key to which the text expands, and what no verifier reads: domain and provers. -/
structure ExpandedTwin where
  (key : Key) (labels : Labels)
  expands : r.twinning files = .ok (key, labels)
  (domain : Set (key.comparison labels).Secrets) (provers : Set (JoiningProvers (key.comparison labels)))
/-- **The verifier.** -/
def twinVerifierOf (log : Bool) (C M : Commitment) (request : ProofRequest) (proof : ProofStrings) (opening : Bytes) : Bool :=
  (r.twinning files).toOption.any fun x => Proofs.ClosedTwin.runTwinKeyed (x.1.kept x.2 {}) log C M request proof opening
end Readable
