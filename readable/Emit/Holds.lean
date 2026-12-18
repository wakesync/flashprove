-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rooms in a closed description. -/
import Emit.Emitted
import Proofs.Closed.Calls
import Proofs.Closed.Twin
namespace Readable
open KL.Klv
/-- Key number i is that of the room. -/
def Room.In (r : Room) (files : ℕ → ByteArray) (c : Proofs.Closed) (i : Fin (c.V.last + 1)) : Prop := c.statement i = r.text ∧ ∃ K H A, r.key files = .ok K ∧ H.batch.watch = (fun _ => []) ∧
  (c.V.contents i).schedules = K.papers (r.labels files K) H A ∧ (c.V.variant i).ahead () = some (K.ready (r.labels files K) H)
/-- The twin is that of the room. -/
def Room.Twins (r : Room) (files : ℕ → ByteArray) {V} (t : Proofs.ClosedTwin V) : Prop :=
  ∀ K K', ∀ R ∈ r.root, r.key files = .ok K → r.twin R K = .ok K' → let T := (V.contents 0).schedules
    ∃ A ∈ t.contents.ahead T (V.contents 0).layout false (), K'.kept (r.twinLabels files R K K') {} = keptOf (t.contents.on T false) A
open Emit KL.Entry in
theorem Room.In.filed {r : Room} {files build twinBuild a b} (emits : r.emitted files build twinBuild = .ok (a, b)) {c i} (h : r.In files c i) : Proofs.Calls.Holds c.V i a ∧ KL.Entry.checked (noteOf a) = label (c.statement i) := by
  obtain ⟨_, u, v, -⟩ := Room.emitted_ok emits; obtain ⟨t, K, H, A, k, w, e, ready⟩ := h; cases k.symm.trans u
  exact ⟨⟨_, ready, by rw [e, Key.kept_eq, Key.kept_picks w]; exact (batchFile_some v).1⟩, t ▸ (batchFile_some v).2.1⟩
end Readable
