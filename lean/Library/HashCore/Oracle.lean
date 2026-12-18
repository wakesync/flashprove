-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Oracle.lean: the inputs of the uses of the oracle. Programs ask HB on the byte strings made here.
-/
import HashCore.Cells
namespace HashCore

/-! ## Inputs -/

/-- The input of HB that H(u, x) hashes: an even x gets the byte u, an odd x the bytes 0 and u + 128. -/
def hInput (u : Nat) (x : Bytes) : Bytes :=
  if x.length % 2 = 0 then x ++ [u.toUInt8] else x ++ [0, (u + 128).toUInt8]

/-- The bytes of a label. -/
def lbl (s : String) : Bytes := s.toList.map fun c => c.toNat.toUInt8

/-- A node. -/
def nodeInput (l r : Dig) : Bytes := l.bytes ++ r.bytes
/-- Use 2: an absorb. -/
def absorbInput (h : Dig) (label data : Bytes) : Bytes :=
  hInput 2 (h.bytes ++ le 4 label.length ++ label ++ data)
/-- Use 3: a coin. -/
def coinInput (h : Dig) (c : Nat) : Bytes := hInput 3 (h.bytes ++ le 8 c)
/-- Use 5: digest n of the bytes with tag j or c. -/
def byteInput (h : Dig) (tag n : Nat) : Bytes := hInput 5 (h.bytes ++ le 8 ((tag <<< 32) + n))
/-- Use 8: digest n of the places. -/
def placeInput (h : Dig) (n : Nat) : Bytes := hInput 8 (h.bytes ++ le 8 n)
/-- Use 12: digest n of the bits with number which. -/
def bitsInput (h : Dig) (which n : Nat) : Bytes := hInput 12 (h.bytes ++ le 4 which ++ le 8 n)

/-- The input of a cell of a draw from the state h. -/
def cellInput (k : DrawKind) (h : Dig) (tag n : Nat) : Bytes :=
  match k with
  | .cphi | .mask | .q | .items0 | .items | .qbytes | .flips | .short | .mat => bitsInput h tag n
  | .places | .ends | .wplaces | .wplacesS | .leaves | .names => placeInput h n
  | .bytes | .residues => byteInput h tag n

/-- Use 44: the test of the number c at the state h. -/
def workInput (h : Dig) (c : Nat) : Bytes := hInput 44 (h.bytes ++ le 8 c)
/-- The low b bits of the digest, as an LE integer, are 0. -/
def passes (b : Nat) (d : Dig) : Bool := d.toNat % 2 ^ b == 0
/-- The size of the level above a level of m entries. -/
def halfUp (m : Nat) : Nat := (m + 1) / 2

end HashCore
