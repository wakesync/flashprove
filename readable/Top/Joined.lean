-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A description that conforms to a room decides as the room's verifier. -/
import TopRooms
import Conform.Room
import Direct.Realizes
import Emit.TwinRoom
noncomputable section
open scoped Classical Proofs Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open Statements Proofs Top
theorem Papered.decides (c : Papered) (j : Fin (c.V.last + 1)) (key x y bytes) :
    KeyedIOP.answerWithSlots { c.toClosed.separated with key _ := key, commitKey _ g := bif g then y else x } j bytes = (c.K j).decides (c.N j) key x y bytes := by
  have a (Φ) : ruling Φ = ruling (asRead Φ) := rfl
  have e := congrFun c.parameters_eq j
  rw [Writing.parameters] at e; dsimp only at e; rw [c.named j] at e
  rw [Closed.separated, Core.under_self c.toClosed.protocol.toKeyed c.toClosed.protocol.publishedSeparators (Core.Honest.own_iop c.V)]
  refine (ruling_variant c.V j c.files ..).trans ?_
  rw [a, e, show c.V.sharedSlots j = (c.K j).shared from congrArg (·.shared) (c.is j)]; rfl
variable {S : Roster} {files} (b : S.Built files) (j : Fin (S.last + 1))
attribute [local irreducible] Key.decides KeyedIOP.answerWithSlots Closed.runKeyed in
/-- **The verifier of a room decides as its key.** -/
theorem Roster.Built.decides (log bytes key C π requests bySlot) : verifierOf S.room files log j bytes key C π requests bySlot =
    (b.key j).decides ((S.room j).labels files (b.key j)) key π.weights.key π.safeguard.key bytes C π requests bySlot := by
  obtain ⟨_, kept, e⟩ := b.verifier
  exact (e ..).trans ((if_pos (Nat.le_of_lt_succ j.2)).trans ((Closed.anyKeys (c := b.closed) (i := j) (kept j).1 (kept j).2 ..).trans
    (congrArg (· C π requests bySlot) (b.papered.decides j ..))))
attribute [local irreducible] Statements.decides HolographicProtocol.checkAll ClosedTwin.runTwinKeyed Room.twinLabels Key.kept in
theorem Room.Beside.compares {r : Room} {R K J V H A} (b : r.Beside R files K J V H A) (log) : twinVerifierOf r files log = J.compares (r.twinLabels files R K J) := by
  funext C M x π o; have k := b.kept .empty
  let f (P : HolographicProtocol) := ∀ p, ClosedTwin.runTwinKeyed (J.kept (r.twinLabels files R K J) {}) log C M x π o = (Statements.decides (P.checkAll C M x (p, {}, π) o)).evaluate blake2bHash
  rw [b.verifier]; exact (congrArg (f ·.1) (b.iop_eq .empty ⟨"", 0, fun _ => (b.closed .empty).files.raw, []⟩)).mp (ClosedTwin.anyKeys k.1 k.2 _ log C M x π o) ()

variable (built : ∀ files, S.Built files) {files' K}
include built
attribute [local irreducible] Room.key Room.twin Closed.runKeyed Key.kept
/-- **Where the circuits pass their check, the verifier decides as the key that delegates to them.** It reads no other file but the ends of labels. -/
theorem Roster.decides (passes : (S.room j).checked files = .ok K) (same : (S.room j).Agree files files')
    (log bytes key x y C π requests bySlot) : verifierOf S.room files' log j bytes key C { π with weights.key := x, safeguard.key := y } requests bySlot =
      K.decides ((S.room j).labels files K) key x y bytes C π requests bySlot := by
  have u := Room.checked_ok passes; have v := Room.checked_ok (Room.checked_congr same ▸ passes)
  cases ((built ..).expands j).symm.trans u
  have := (built files).decides j log bytes key C { π with weights.key := x, safeguard.key := y } requests bySlot
  simp only [verifierOf, Fin.ofNat_val_eq_self, u, v, Nat.le_of_lt_succ j.2, decide_true] at this ⊢
  rw [← Room.kept_congr same (Room.checked_lists passes) rfl (Room.labels_files same (Room.checked_lists passes)), this]; rfl
theorem Roster.compares {R J proofs} (root : S.HasRoot R proofs) (passes : (S.room 0).checked files = .ok K) (same : (S.room 0).Agree files files')
    (pair : (S.room 0).twin R K = .ok J) (lists : [J.batch, J.weights.commit, J.safeguard.commit].all (S.room 0).lists) (log) :
    twinVerifierOf (S.room 0) files' log = J.compares ((S.room 0).twinLabels files R K J) := by
  obtain ⟨_, b⟩ := root.beside (built files)
  cases b.key.1.symm.trans (Room.checked_ok passes); cases b.expands.2.1.symm.trans pair
  rw [← b.compares log, b.verifier]; unfold twinVerifierOf
  rw [Room.twinning_ok b.expands.1 (Room.checked_ok (Room.checked_congr same ▸ passes)) pair, Room.kept_congr same lists rfl (Room.twinLabels_files same (Room.checked_lists passes) b.expands.1 lists)]; rfl
end Readable
