-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/TreeExtractor.lean: the oracle that a committer's hash queries put under a commitment, and the errors of the compiled protocol.
The extractor is straight-line: it follows the committer's logged queries from the commitment down to the leaves and asks nothing.
-/
import Face.RoundForm

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Compiler
open VerifiableInference

/-- The first logged query of whole bytes whose answer is the digest, given as a number. A repeated query counts with its first answer. -/
def preimage (log : QueryLog) (digest : ℕ) : Option Bytes :=
  (log.find? fun entry => 8 ∣ entry.1.length ∧ Nat.ofBits entry.2 = digest ∧ log.lookup entry.1 = some entry.2).map fun entry =>
    (List.range (entry.1.length / 8)).map fun i => (Nat.ofBits fun j : Fin 8 => entry.1.getD (8 * i + j) false).toUInt8

def digestAt (input : Bytes) (offset : ℕ) : ℕ := number ((input.drop offset).take 32)

variable (preimage : ℕ → Option Bytes)

/-- The digest at a place of a level of the given width, so many levels below the root. -/
def nodeBelow (root : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => some root
  | depth + 1, width, place => (nodeBelow root depth ((width + 1) / 2) (place / 2)).bind fun above =>
    if 2 * (place / 2) + 1 < width then (preimage above).map (digestAt · (32 * (place % 2))) else some above

/-- The digest of the leaf at a place. -/
def TreeShape.leafBelow (shape : TreeShape) (root place : ℕ) : Option ℕ :=
  if shape.InFours then
    ((nodeBelow preimage root (Nat.clog 2 (shape.leaves / 4)) (shape.leaves / 4) (place / 4)).bind preimage).map (digestAt · (32 * (place % 4)))
  else nodeBelow preimage root (Nat.clog 2 shape.leaves) shape.leaves place

/-- The oracle under a root. A leaf is cut or filled with zero bytes to its length; what the log does not hold, a leaf or a part, counts
as empty. Tags, salts and places are not tested. -/
def TreeShape.oracle (shape : TreeShape) (root : ℕ) : Oracle :=
  (List.range shape.leaves).map fun place =>
    let input := (shape.leafBelow preimage root place).bind preimage
    let content := match shape.rule with
      | .parts count => input.map fun digests => (List.range count).flatMap fun i =>
        ((preimage (digestAt digests (32 * i))).getD []).take (shape.leafLength / count)
      | _ => input
    (content.getD []).takeD shape.leafLength 0

/-- **The extractor**: from the commitment to its input, from the root in it to the seal's leaf, from the root in that to the anchor.
It hands on point and answer as they stand in the leaf and does not test the point, which the verifier does. Without a leaf in the log the
sample is empty. It finds one secret for each commitment, not for each anchor root. -/
def Committed.extractor {Name Secret Found : Type} (part : Committed Name Secret) (extract : Oracle → Option Found)
    (commitment : Commitment) (log : QueryLog) : Option Found :=
  (Compiler.preimage log (Nat.ofBits commitment)).bind fun input =>
    let sealed := (Compiler.preimage log (digestAt input (part.frame.length + 32 * part.publicFiles.length))).getD []
    extract (sampled ((sealed.drop 32).take (32 + part.answerLength)) (part.anchor.2.oracle (Compiler.preimage log) (digestAt sealed 0)))

/-- A bound on the probability that among n queries an answer meets an earlier answer, a commitment, the zero state, or a digest at
one of a few fixed places of an input so far. Only the Lean proofs of the compiler's theorems state these events. -/
def collisionError (n : ℕ) : ℝ≥0∞ := 8 * (n + 1) * (n + 2) / 2 ^ 256

/-- The error after q queries of the adversary, if the verifier makes at most so many of its own. -/
def Errors.compiled (error : Errors) (verifierQueries q : ℕ) : ℝ≥0∞ :=
  q * error.round + error.total + error.string + collisionError (q + verifierQueries)

end FlashProve.Compiler
