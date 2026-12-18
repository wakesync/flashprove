-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The comparison of a description with a closed key. -/
import Conform.Twin
import Top.Room
import KL.BondMain
import KL.KlpRooms
namespace Readable
open KL KL.Klv Conform

/-- A root has no index. -/
def Labels.on (N : Labels) (T : Papers) (root : Bool) : Bool :=
  [N.label false, N.proofLabel false, N.indexLabel false, N.label true, N.proofLabel true, N.batchLabel] =
    [T.model.frame, T.model.bound, T.model.indexFrame, T.guard.frame, T.guard.bound, T.describe] ∧
  (root ∨ [N.indexLabel true, N.batchIndexLabel, N.states] = [T.guard.indexFrame, T.indexFrame, T.states])
namespace Room
variable (r : Room) (files : ℕ → ByteArray) (T : Papers) (L : Bridge.Setup)
/-- The key of a class lacks the outputs of its circuits. -/
@[reducible] def mode : Circuits := ⟨!r.inputs.lineup matches .menu ..⟩
/-- Entries are read by kind, so their order counts within a kind. -/
def laysAs : Bool := let parts (L : Bridge.Setup) :=
    (L.word, L.laid.map fun l => (l.partition (·.n.kind = .weight)).map id (·.partition (·.n.kind = .guard)), Parse.put L.lineup)
  Conform.tell "layout and settings" (parts r.setup = parts L)
def agrees (K : Key) : Bool :=
  (r.laysAs L && (r.mode.compared || (Readable.key r.inputs).toOption.any (whole files T · fun _ => (Conform.prove ·)))) &&
  Conform.tell "labels" ((r.labels files K).on T false) && whole (mode := r.mode) files T K.seen fun _ => (Conform.prove ·)
/-- B has the programs of root and twin, and L' the root's layout. -/
def twinAgrees (B : Papers) (L' : Bridge.Layout) (R : Rooted) (K J : Key) : Bool := let U := Conform.joined T B
  let weights (L : Bridge.Layout) := (L.laid.headD []).filter (·.n.kind = .weight)
  (r.laysAs L && Conform.tell "root's layout" (weights r.setup.toLayout = weights L')) &&
  ([J.batch, J.weights.commit, J.safeguard.commit].all r.lists && J.safeguard.commit.index.isNone) &&
  Conform.tell "labels" ((r.twinLabels files R K J).on U true) && @twinned r.mode (Conform.prove ·) files U J.seen
variable (key : Except String Key) (texts texts' : Main.Sources)
/-- **A key.** -/
def describes : Bool := match Main.papers texts, key with
  | .ok (T, true), .ok K => r.agrees files T (Bridge.laidBy (Main.laidOf texts)) K
  | _, .error why => Conform.tell why false
  | _, _ => false
/-- **Its twin**, given the texts of both. -/
def twinDescribes : Bool := match Main.papers texts, Main.papers texts', r.root, key with
  | .ok (T, true), .ok (B, true), some R, .ok K => (r.twin R K).toOption.any <| r.twinAgrees files T
      (Bridge.laidBy (Main.laidOf texts)) B ((Parse.read _ (Main.laidOf texts').1).toOption.getD ⟨[], []⟩) R K
  | _, _, _, .error why => Conform.tell why false
  | _, _, _, _ => false
end Room
end Readable
