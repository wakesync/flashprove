-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerTrees.lean: the first part of the compiler. Byte strings, the one call of the hash function, the reading of a file,
and Merkle trees.
-/
import VerifiableInference.Statements

set_option autoImplicit false

namespace VerifiableInference

def DeterministicOracleAlgorithm.bind {α β : Type} :
    DeterministicOracleAlgorithm α → (α → DeterministicOracleAlgorithm β) → DeterministicOracleAlgorithm β
  | .done result, rest => rest result
  | .query input next, rest => .query input fun answer => (next answer).bind rest

instance : Monad DeterministicOracleAlgorithm where
  pure := .done
  bind := .bind

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference

/-! ## 1. Bytes and the hash function -/

abbrev Bytes : Type := List UInt8

/-- The number n in so many bytes, the lowest first. -/
def littleEndian (length n : ℕ) : Bytes := (List.range length).map fun i => (n >>> (8 * i)).toUInt8

/-- The number that bytes spell, the lowest first. -/
def number (bytes : Bytes) : ℕ := bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

def digestBytes (digest : Digest) : Bytes := littleEndian 32 (Nat.ofBits digest)

/-- The only query to the hash function in the compiler. Each byte gives its bits, the lowest first. -/
def digestOf (input : Bytes) : DeterministicOracleAlgorithm Digest :=
  .query (input.flatMap fun byte => (List.range 8).map byte.toNat.testBit) .done

def hash (input : Bytes) : DeterministicOracleAlgorithm Bytes := do pure (digestBytes (← digestOf input))

/-- Domain separation: the input followed by the number of its use. The result has odd length. -/
def tagged (use : ℕ) (input : Bytes) : Bytes :=
  if input.length % 2 = 0 then input ++ [use.toUInt8] else input ++ [0, (use + 128).toUInt8]

/-! ## 2. Checks and files -/

/-- An algorithm that may reject. -/
abbrev Check : Type → Type := OptionT DeterministicOracleAlgorithm

/-- A check that reads a file from the front. -/
abbrev Reading : Type → Type := StateT Bytes Check

def read (length : ℕ) : Reading Bytes := fun file =>
  if length ≤ file.length then pure (file.take length, file.drop length) else failure

/-- The reading of a file, which must leave no byte. -/
def Reading.whole {α : Type} (file : Bytes) (reading : Reading α) : Check α := do
  let (result, rest) ← reading.run file
  guard (rest = [])
  pure result

/-! ## 3. Merkle trees -/

/-- How a leaf is hashed: with a salt, its place and a number of the tree; or as it is; or in equal parts. -/
inductive LeafRule
  | salted (tree : ℕ) (padded : Bool)
  | whole
  | parts (count : ℕ)

structure TreeShape where
  leaves : ℕ
  leafLength : ℕ
  rule : LeafRule
  /-- Whether the lowest nodes stand over four leaves; read only if the number of leaves is a positive multiple of four (InFours). -/
  fours : Bool := false

/-- The lowest nodes of the tree stand over four leaves each. -/
def TreeShape.InFours (shape : TreeShape) : Prop := shape.fours = true ∧ 4 ∣ shape.leaves ∧ 0 < shape.leaves

instance (shape : TreeShape) : Decidable shape.InFours := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def LeafRule.saltLength : LeafRule → ℕ
  | .salted _ _ => 32
  | _ => 0

/-- A leaf's two last bytes: the tree's number, and the place's run of 2 ^ 32 places. -/
def leafMark (tree place : ℕ) : ℕ := tree % 256 + 256 * (place / 2 ^ 32)

def LeafRule.hash (rule : LeafRule) (place : ℕ) (salt content : Bytes) : DeterministicOracleAlgorithm Bytes :=
  match rule with
  | .salted tree padded =>
    let padding := if padded then List.replicate ((64 - content.length % 64) % 64) 0 else []
    Compiler.hash (tagged 1 (content ++ padding ++ salt ++ littleEndian 4 place ++ littleEndian 2 (leafMark tree place)))
  | .whole => Compiler.hash content
  | .parts count => do
    let length := content.length / count
    let digests ← (List.range count).mapM fun i =>
      let part := (content.drop (length * i)).take length
      Compiler.hash (if part.length = 128 then part else tagged 16 part)
    Compiler.hash (if count = 8 then digests.flatten else tagged 18 digests.flatten)

/-- The level above. A last node without a neighbour moves up unchanged. -/
def levelAbove : List Bytes → DeterministicOracleAlgorithm (List Bytes)
  | left :: right :: rest => do pure ((← hash (left ++ right)) :: (← levelAbove rest))
  | rest => pure rest

def rootAbove : ℕ → List Bytes → DeterministicOracleAlgorithm Bytes
  | 0, level => pure (level.headD (littleEndian 32 0))
  | height + 1, level => do rootAbove height (← levelAbove level)

/-- One node over each four digests; it is used only where four divides their number. Its input of 128 bytes has no tag, as a part of
128 bytes has none: the place in the tree, not the length, tells them apart. -/
def levelOfFours : List Bytes → DeterministicOracleAlgorithm (List Bytes)
  | a :: b :: c :: d :: rest => do pure ((← hash (a ++ b ++ c ++ d)) :: (← levelOfFours rest))
  | _ => pure []

/-- The root of the tree with a salt and a content at each place. -/
def TreeShape.root (shape : TreeShape) (leaf : ℕ → Bytes × Bytes) : DeterministicOracleAlgorithm Bytes := do
  let digests ← (List.range shape.leaves).mapM fun place => shape.rule.hash place (leaf place).1 (leaf place).2
  if shape.InFours then rootAbove (Nat.clog 2 (shape.leaves / 4)) (← levelOfFours digests)
  else rootAbove (Nat.clog 2 shape.leaves) digests

/-- From known nodes of a level of the given width up so many levels. The file gives the neighbours that are not known. -/
def climb : ℕ → ℕ → List (ℕ × Bytes) → Reading (List (ℕ × Bytes))
  | 0, _, known => pure known
  | height + 1, width, known => do
    let places := known.map (·.1)
    let missing := (places.map (· ^^^ 1)).filter fun place => place < width ∧ place ∉ places
    let neighbours ← missing.mapM fun place => do pure (place, ← read 32)
    let node (place : ℕ) : Bytes := ((known ++ neighbours).lookup place).getD (littleEndian 32 0)
    let above ← (places.map (· / 2)).eraseDups.mapM fun place =>
      if 2 * place + 1 < width then do pure (place, ← hash (node (2 * place) ++ node (2 * place + 1)))
      else pure (place, node (2 * place))
    climb height ((width + 1) / 2) above

/-- The digests stand at their places under the root, if no place repeats. -/
def checkPaths (leaves : ℕ) (root : Bytes) (digests : List (ℕ × Bytes)) : Reading Unit := do
  guard (∀ digest ∈ digests, digest.1 < leaves)
  let top ← climb (Nat.clog 2 leaves) leaves digests
  guard (∀ node ∈ top, node.2 = root)

/-- The nodes over four leaves that hold one of the places, and the other places under them. -/
def foursAbove (places : List ℕ) : List ℕ := (places.map (· / 4)).eraseDups
def besideInFours (places : List ℕ) : List ℕ :=
  (foursAbove places).flatMap fun i => [4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3].filter (· ∉ places)

/-- From known leaves to the nodes over four leaves. The file gives the digests of the other leaves under these nodes. -/
def climbFours (known : List (ℕ × Bytes)) : Reading (List (ℕ × Bytes)) := do
  let places := known.map (·.1)
  let beside ← (besideInFours places).mapM fun place => do pure (place, ← read 32)
  let node (place : ℕ) : Bytes := ((known ++ beside).lookup place).getD (littleEndian 32 0)
  (foursAbove places).mapM fun i => do pure (i, ← hash (node (4 * i) ++ node (4 * i + 1) ++ node (4 * i + 2) ++ node (4 * i + 3)))

/-- The leaves' digests stand at their places under the root, if no place repeats. -/
def TreeShape.checkLeaves (shape : TreeShape) (root : Bytes) (digests : List (ℕ × Bytes)) : Reading Unit :=
  if shape.InFours then do checkPaths (shape.leaves / 4) root (← climbFours digests) else checkPaths shape.leaves root digests

/-- An opening: the contents of the leaves at the places. -/
def TreeShape.opening (shape : TreeShape) (root : Bytes) (places : List ℕ) : Reading (List Bytes) := do
  let leaves ← places.mapM fun place => do
    let salt ← read shape.rule.saltLength
    let content ← read shape.leafLength
    pure (content, place, ← shape.rule.hash place salt content)
  shape.checkLeaves root (leaves.map (·.2))
  pure (leaves.map (·.1))

end FlashProve.Compiler
