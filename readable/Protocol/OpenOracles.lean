-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What waits for an opening: the state of Sheet, Stack, Opening and Last. -/
import Protocol.Oracle
import Protocol.Hiding.Tiling
namespace Readable
open KL List

/-- Arrays side by side, on (card, i). Once committed, each card has rows x columns entries. -/
structure SheetState where
  name : String
  all : Secret
  (size : ℕ := 0) (grain : ℕ := 1) (columns : ℕ := 0)
  /-- Arrays that the cards share: each card's area holds its run. -/
  dealt : List (Secret × Secret) := []
  /-- The powers up to which its weights are masked operands; how many holders still have terms to come. -/
  (maskedWeights : ℕ := 0) (held : ℕ := 0)
  /-- The answers of a last oracle are kept apart. -/
  (oracle : Oracle := default) (answers : Sealed := default) (last : Bool := false)
deriving Inhabited
structure Sheet where
  number : ℕ
deriving Inhabited, BEq
structure Pool where
  sheet : Sheet
  masks : Secret
  used : ℕ := 0
/-- Masks of a pool that are taken, but used in a later stage. Their sheet stays open. -/
structure Lasting where
  (sheet key first size : ℕ)
deriving Inhabited, DecidableEq

/-- Committed words on (card, place, word). A row has a run of places, from column first on. key is for proofs. -/
structure Words where
  (number places width rows run first key : ℕ)
deriving Inhabited, DecidableEq
structure WordTerm where
  (onPlace onWord : Leaf)
  onCard : Option Leaf
deriving Inhabited

/-- An oracle whose terms have the form onCard x (weights on rows) x b, where b is on the columns of a card's row. -/
structure Opening where
  oracle : Oracle
  /-- The rows' values under b on (card, row), and the rest on (point, row). -/
  (values : Secret) (rest : Option Secret)
  (onCard : Ix → Ex := default) (b : (Ix → Ex) → Ex := default) (onRows : List (ℕ × (Ix → Ex)) := [])
  /-- The row weights, the folded rows on (column, fold), and the opened columns. -/
  (mix : Coin := default) (folded : Secret := default) (columns : Option Columns := none)
deriving Inhabited
/-- Numbers on (card, left, k) that are said to have so many bits, with their sign. -/
structure Bounded where
  (sheet : Sheet) (numbers : Secret) (width : ℕ) (bits : Option Secret := none)

/-- A tensor lies in a part, from its entry first on. Each card has so many rows, which are padded to the pitch. -/
structure Placement where
  (part first rows pitch : ℕ)
deriving Inhabited
/-- A kept oracle: cards x rows rows of a stack, from row first on. Each has a run of entries from every card.
A card's runs hold its parts (rows, columns), one after the other. Run rows x k + r lies in row first + cards x r + k. -/
structure Kept where
  (stack first rows : ℕ)
  parts : List (ℕ × ℕ) := []
  tensors : List Placement := []
  tiling : Option (List Area) := none
deriving Inhabited
/-- The term a x b x tensor, with a on (card, line) and b on the entries of a line. Lines cut the padded rows. -/
structure RowClaim where
  /-- The kept oracle's stack, first row, rows and parts. -/
  (place : ℕ × ℕ × ℕ × List (ℕ × ℕ)) (tensor : Placement)
  (a b : Arr)
  /-- On the limbs of an entry. Integers lie in the first. -/
  onLimb : Ix → Ex
/-- A stack, and its running fold F on (fold, card, limb, place, word), on which the claim has the term
onFold x onRun x onLimb x onWord x F. -/
structure Stack where
  oracle : Oracle
  (width : ℕ) (limbs : ℕ := 1)
  (blocks : List Block := []) (valued : List (Kept × Secret) := [])
  /-- Rows' values that are still to be committed, with their weights. -/
  promised : List (Kept × Secret × Leaf) := []
  (onFold : Option (Ix → Ex) := none) (onRun : Ix → Ix → Ex := default) (onLimb onWord : Ix → Ex := default)
  /-- The committed fold on (column, fold) with its entries on (card, fold, i); shares of its value. -/
  (laid : Option (Secret × Secret) := none) (share : Option Secret := none) (tested : Bool := false)
deriving Inhabited
/-- The pads of a copy, two points, and the answers of the copy's rows there. -/
structure Tie where
  (pads : Words) (points : TiedLeaf) (answers : Leaf) (rows : CopyRows)

structure Oracles where
  /-- Weights, safeguards and index. -/
  stack : Array Stack := #[]
  sheets : Array SheetState := #[]
  /-- By number, the terms on words, and whether no more will come. -/
  words : Array (Array WordTerm × Bool) := #[]
  (pool spare : Option Pool := none)
  /-- What waits for the first step of an opening, for the values' commitment, for the second and for the third. -/
  (openSheets : List Sheet := []) (openWords : List (Oracle × List Words) := []) (closing : List Kept := [])
  (promised valued folded : List Opening := [])
  /-- The claims on kept oracles, the last first. -/
  (rowClaims : List RowClaim := []) (tileClaims : List TileClaim := [])
  bounded : List Bounded := []
  tie : Option Tie := none
  /-- Whether the running folds are to be committed. -/
  ending : Bool := false
  lasting : List Lasting := []
def Oracles.empty (s : Oracles) : Bool :=
  s.openSheets.isEmpty ∧ s.openWords.isEmpty ∧ s.closing.isEmpty ∧ (s.promised ++ s.valued ++ s.folded).isEmpty ∧
  s.rowClaims.isEmpty ∧
  s.tileClaims.isEmpty ∧ s.bounded.isEmpty ∧ s.stack.all fun x => x.blocks.isEmpty ∧ x.valued.isEmpty ∧ x.promised.isEmpty ∧
    x.onFold.isNone ∧ x.share.isNone ∧ (x.tested ∨ x.oracle.rows = 0)
abbrev O := StateT Oracles P
end Readable
