-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceForm.lean: the index of a one-time program, its seal, and the key that the seal gives. -/
import KL.PathsSystem
import KL.PathsTest
import KL.PathsOnceCut
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Paths
namespace Programs
variable (S : Programs)
def onceSteps (second : Bool) : Ops := opsOf (S.cfg false) (S.offline second).moves (S.start false)
def onceDefined : Defined := Public.front (S.onceSteps false)
/-- Positions, length and rows of the index. -/
def onceSizes : ℕ × ℕ × ℕ := S.once.near.elim (0, 0, 0) fun x => (x.2.n, x.2.len, x.1)
def onceEnds (second : Bool) : List ℕ := [(S.offline second).z, (S.offline second).ans]
/-- **The form that a seal asks.** -/
def FormedOnce : Prop := Public.fitOnce (S.onceSteps false) (S.onceSteps true) (S.onceEnds false) (S.onceEnds true) S.once.book.base S.once.near
end Programs
namespace System
variable {p : ℕ} [Big p] (S : System p) (frame : Bytes)
/-- **The verifier that holds the index.** Proof and link hash the tag behind their first bytes; its sample gives the points. -/
abbrev tagged (tag : Bytes) : System p := { S with bound := S.bound ++ tag }
/-- The index's leaves at a sample. -/
def onceIndex (sample : Bytes) : Leaves (ZMod p) := Public.lay 0 S.onceDefined (update (update (S.seen false S.onceData 0 0) indexZ (readLeaf [1] sample)) indexErrors 0)
open Classical in
/-- **The check of a seal**: the tag is its ID and sample, and its answers are those of the true rows. -/
noncomputable def unsealsOnce (tag : Tag) (sealed : Bytes) : Check Unit := do
  let rows := S.onceSizes.2.2; let sample := (sealed.drop 32).take 32
  _root_.guard (64 ≤ sealed.length)
  let id ← idOf frame sealed
  let point ← sampleOf frame (sealed.take 32)
  _root_.guard (id = tag.1.take 32 ∧ point = sample)
  _root_.guard (tag.1.drop 32 = sample ∧ sealed.length = 64 + 32 * rows ∧ readLeaf [1, rows - 1] (sealed.drop 64) = S.onceIndex sample indexAns)
/-- The steps under a seal, from these leaves: the answers are the seal's, and the index's columns are opened. -/
noncomputable def onceFrom (sealed : Bytes) (second : Bool) (start : Leaves (ZMod p)) : Rounds ℕ Bytes :=
  (Public.keyed S.onceSizes.1 S.onceSizes.2.2 (answersIn S.onceSizes.2.2 sealed) (S.onceSteps second)).elim .reject fun steps =>
    (steps.verifier S.toGround (fun σ _ => S.index (S.offline second) σ) start 0).dress (S.layoutOf false (S.offline second).moves) 0 0 0
/-- **The one-time proof under a seal.** -/
noncomputable def onceRounds (sealed options : Bytes) : Rounds ℕ Bytes := if options.getD 0 0 = 0 then .query [dom] [0] false fun found => let leaf := found.flatten.flatten
  S.onceFrom sealed (Iop.isSecond options) (S.seen false S.onceData (samplePoints p ((leaf.drop 32).take 32)) (readLeaf [1, S.rows - 1] (leaf.drop 64))) else .reject
/-- **The indexer.** -/
noncomputable def indexerOnce : DeterministicOracleAlgorithm (Paths.Indexed Tag) := do
  let rows := S.onceSizes.2.2
  let word := column rows (S.onceIndex [] indexWord)
  let tree ← Paths.treeOf (indexShape S.onceSizes.1 rows) word
  let sample ← sampleOf frame tree.root
  let sealed := tree.root ++ sample ++ writeLeaf [1, rows - 1] (S.onceIndex sample indexAns)
  let id ← idOf frame sealed
  pure ⟨⟨(id ++ sample).takeD 64 0, List.takeD_length ..⟩, sealed, word, tree⟩
/-- The key of a seal, and the direct rounds at its tag. The data may follow the string: R gives the system at each. -/
noncomputable def onceKey (R : List Bytes → System p) (tag sealed : Bytes) : Once ℕ :=
  ⟨indexWord, indexShape S.onceSizes.1 S.onceSizes.2.2, sealed.take 32, S.bound ++ tag ++ S.frame, fun s => ((R s).tagged tag).onceRounds sealed,
    fun s => let A := (R s).tagged tag; A.scheme.rounds A.schemeLayout true s⟩
noncomputable def onceDirect (R : List Bytes → System p) (tag : Bytes) : Direct ℕ :=
  ⟨S.bound ++ tag ++ S.frame, fun s => let A := (R s).tagged tag; (A.scheme.dress A.schemeLayout).rounds s, fun s => let A := (R s).tagged tag; A.scheme.rounds A.schemeLayout true s⟩
end System
namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p)
/-- The one-time side of model or safeguard, and the same at a string. -/
def stack (guard : Bool) : System p := bif guard then S.safe else S.model
def stackAt (guard : Bool) (string : List Bytes) : System p := bif guard then (S.at string).safe else S.model
/-- The system with these bytes behind the first bytes of the one-time programs. -/
abbrev onceTagged (tags : Bool → Bytes) : Guarded p := { S with bound := S.bound ++ tags false, guard := { S.guard with bound := S.guard.bound ++ tags true } }
/-- Each one-time program with an index has the form, and the safeguard's reads nothing of the string. -/
def FormedOnce : Prop := (∀ guard, (S.stack guard).once.near.isSome → (S.stack guard).FormedOnce) ∧ ∀ i ∈ S.guard.once.book.base, i ∉ S.index.made.map (·.1)
end Guarded
end KL
