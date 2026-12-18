-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSystem.lean: the seal of a batch's index, its check, and the key that it gives. -/
import KL.PathsModes
import KL.PathsForm
import KL.PublicKeys
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Paths
def sampleOf (frame root : Bytes) : DeterministicOracleAlgorithm Bytes := do (Cell.coin 0).value (← chain (littleEndian 32 0) "sample3" (root ++ frame)).state
def idOf (frame sealed : Bytes) : DeterministicOracleAlgorithm Bytes := do Compiler.hash (tagged 7 (frame ++ (← Compiler.hash (tagged 9 sealed))))
namespace Pair
variable (S : Pair)
def steps (second : Bool) : Ops := opsOf S.config (S.online second) S.begin
def defined : Defined := Public.front (S.steps false)
/-- Positions, length and rows of the index. -/
def indexSizes : ℕ × ℕ × ℕ := (Public.sizes S.defined).getD (0, 0, 0)
end Pair
namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p) (front : ℕ) (frame : Bytes)
/-- **The verifier that holds the index.** A batch hashes the tag behind so many of its first bytes, and the points are the tag's sample. -/
abbrev tagged : Guarded p := S.pointed Tag (fun m => (S.describe m.1).take front ++ m.2.1 ++ (S.describe m.1).drop front) fun tag => readLeaf [1] (tag.1.drop 32)
/-- The index's leaves at a string and a sample. -/
def indexAt (string : List Bytes) (mode : S.Mode) (sample : Bytes) : Leaves (ZMod p) :=
  Public.lay 0 S.defined (S.seen true (S.feed string (update (S.batchData mode) indexZ (readLeaf [1] sample))) 0 0)
open Classical in
/-- **The check of a seal**: the tag is its ID and sample, and its answers are those of the true rows. -/
noncomputable def unseals (m : S.Mode × Tag) (sealed : Bytes) : Check Unit := do
  let rows := S.indexSizes.2.2; let sample := (sealed.drop 32).take 32
  _root_.guard (64 ≤ sealed.length)
  let id ← idOf frame sealed
  let point ← sampleOf frame (sealed.take 32)
  _root_.guard (id = m.2.1.take 32 ∧ point = sample)
  let string ← drawString S.index.pieces
  _root_.guard (m.2.1.drop 32 = sample ∧ sealed.length = 64 + 32 * rows ∧ readLeaf [1, rows - 1] (sealed.drop 64) = S.indexAt string m.1 sample indexAns)
/-- **The rounds under a seal**, from these leaves: the answers are the seal's, and the index's columns are opened. -/
noncomputable def roundsFrom (sealed : Bytes) (second : Bool) (start : Leaves (ZMod p)) : Rounds ℕ (System.Outcome p) :=
  (Public.keyed S.indexSizes.1 S.indexSizes.2.2 (answersIn S.indexSizes.2.2 sealed) (S.steps second)).elim .reject fun steps =>
    (steps.verifier S.toGround (fun σ ρ => (second, σ, ρ)) start 0).dress (S.batchLayout second) 0 0 0
/-- **The indexer.** -/
noncomputable def indexer (mode : S.Mode) : DeterministicOracleAlgorithm (Paths.Indexed Tag) := do
  let rows := S.indexSizes.2.2
  let string ← drawString S.index.pieces
  let word := column rows (S.indexAt string mode [] indexWord)
  let tree ← Paths.treeOf (indexShape S.indexSizes.1 rows) word
  let sample ← sampleOf frame tree.root
  let sealed := tree.root ++ sample ++ writeLeaf [1, rows - 1] (S.indexAt string mode sample indexAns)
  let id ← idOf frame sealed
  pure ⟨⟨(id ++ sample).takeD 64 0, List.takeD_length ..⟩, sealed, word, tree⟩
variable (U : ServiceTypes) (proof : U.Package → ProofFiles)
noncomputable abbrev taggedModes := Iop.Family.modes (T := (S.tagged front).kinds U proof) (S.tagged front).strings (S.tagged front).spun
noncomputable def key (m : S.Mode × Tag) (sealed : Bytes) : Key ((S.taggedModes front U proof).at m) :=
  ⟨indexWord, indexShape S.indexSizes.1 S.indexSizes.2.2, sealed.take 32,
    fun string options data data' => S.roundsFrom sealed (Iop.isSecond options) (((S.tagged front).at string).seenBoth m data.1 data'.1)⟩
noncomputable def sealing : Sealing (S.taggedModes front U proof) := ⟨S.key front U proof, S.unseals frame, S.indexer frame⟩
end Guarded
end KL
