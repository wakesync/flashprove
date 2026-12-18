-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key as a closed term, and the files that emit writes for it. -/
import Direct.Papers
import Direct.Blind
import Direct.CircuitCompiled
import Emit.File
import Top.Room
namespace Readable
open KL KL.Klv KL.Says
/-- Files go by their numbers. -/
def filesOn (given : String → Option ByteArray) (d : ℕ) : ByteArray := (given (toString d)).getD .empty
/-- What a digest hashes reads back. -/
def Key.readsBack (files : ℕ → ByteArray) (K : Key) (states : List UInt8 := []) : Bool := let k := K.unlabelled files states; readKept (writeKept k) = some k
/-- All that labels hash reads back, and the check of a commitment reads its own programs alone. -/
def Key.hashed (K : Key) (N : Labels) : Bool := K.readsBack N.files N.states ∧ ∀ g, (K.side g).alone.readsBack N.files ∧ (K.unlabelled N.files N.states).lone g
namespace Room
variable (r : Room) (files : ℕ → ByteArray)
def key : Except String Key := (Readable.key r.inputs (Program.compiles files)).map r.shown
/-- The key, if it has its circuits and they pass their check. -/
def checked : Except String Key := do
  let K ← Readable.key r.inputs fun _ => true
  if [K.batch, K.weights.commit, K.weights.link, K.safeguard.commit, K.safeguard.link].all fun P => r.lists P && P.compiles files
  then pure (r.shown K) else throw "a circuit fails its check"
/-- The key's file, and its twin's. -/
def emitted (build twinBuild : String) : Except String (ByteArray × Option ByteArray) := do
  let back (a : Option ByteArray) := a.elim (throw "a file doesn't read back, or a label doesn't cover its programs") pure
  let K ← r.checked files
  let N := r.labels files K
  let a ← back ((Emit.batchFile build (K.kept N {}) r.setup r.text).filter fun _ => K.hashed N)
  let some R := r.root | pure (a, none)
  let K' ← r.twin R K
  unless [K'.batch, K'.weights.commit, K'.safeguard.commit].all r.lists do throw "the twin reads another file"
  let N := r.twinLabels files R K K'
  pure (a, ← back ((Emit.twinFile twinBuild (K'.kept N {}) r.setup).filter fun _ => K'.hashed N))
/-- **What emit writes.** -/
def written (given : String → Option ByteArray) := r.emitted (filesOn given)
end Room
end Readable
