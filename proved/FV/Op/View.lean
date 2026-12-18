-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Conversions between bytes and the two fields: the meaning of the instructions of op_view.rs. -/
import FV.Val
namespace FV.Op.View
open FlashProve.Compiler (Bytes number littleEndian)

/-- Number j, of so many bytes. -/
def entry (b : Bytes) (width j : ℕ) : ℕ := number ((b.drop (width * j)).take width)
def bytesOf (a : KL.E) : Bytes := littleEndian 8 a.c0.toNat ++ littleEndian 8 a.c1.toNat
/-- Views 1 and 0 of KL.ints. -/
def integer (odd : Bool) (a : Z) : ℤ := if odd then (2 * (a.val % 2 ^ 126 / 2) + 1 : ℕ) else a.valMinAbs
def digits (v : Val) (n width count : ℕ) (signed odd : Bool) : Val :=
  .table .F (n * count) fun i => (KL.digitOf (integer odd (v.f (i / count))) width count signed (i % count) : Z)

/-- Each but the last has one argument, and its first word counts the entries. -/
noncomputable def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val := let v := x.getD 0 .none; let n := w.getD 0 0
  match code with
  | 0 => .table .F n fun j => (entry v.bytes (w.getD 1 0) j : Z)
  | 1 => .table .E n fun j => KL.Bin.word (entry v.bytes 8 j)
  | 2 => .table .E n fun j => KL.Bin.word (entry v.bytes 8 (2 * j)) + KL.Bin.y * KL.Bin.word (entry v.bytes 8 (2 * j + 1))
  | 3 => .table .E n fun j => KL.Bin.coinE 128 fun k => (number v.bytes).testBit (KL.lane k j)
  | 4 => .ofBytes ((List.range n).flatMap fun j => bytesOf (v.e j))
  | 5 => digits v n (w.getD 1 0) (w.getD 2 0) (w.getD 3 0 != 0) (w.getD 4 0 != 0)
  | 6 => .ofBytes (w.map .ofNat)
  | 7 => .ofBytes ((v.bytes.drop (w.getD 1 0)).take n)
  | _ => .none
end FV.Op.View
