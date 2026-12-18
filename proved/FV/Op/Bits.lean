-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums of the entries that bits or bytes pick: the meaning of the instructions of op_bits.rs.
   Row i of the data has len bytes, from byte first + stride * i on. -/
import FV.Val
namespace FV.Op.Bits
open Finset (range)

/-- For each row, the sum of the weights at its set bits. -/
def weigh (data weights : Val) (first stride rows len : ℕ) : Val :=
  .table .F rows fun i => ∑ b ∈ range (8 * len), (data.bit (8 * (first + stride * i) + b) : Z) * weights.f b
/-- For each row, the sum of the entries that its bytes pick, each from a table of its own. -/
def picks (data tables : Val) (first stride rows len size start : ℕ) : Val :=
  .table .F rows fun i => ∑ k ∈ range len, tables.f (start + size * k + data.byte (first + stride * i + k) % size)
/-- The same in any ring. -/
noncomputable def picksIn (R : Base) (data tables : Val) (first stride rows len size start : ℕ) : Val :=
  .table R rows fun i => ∑ k ∈ range len, tables.tab R (start + size * k + data.byte (first + stride * i + k) % size)
/-- Bits as elements. -/
noncomputable def spread (R : Base) (data : Val) (first n : ℕ) : Val := .table R n fun i => (data.bit (first + i) : ℕ)

noncomputable def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val :=
  let data := x.getD 0 .none
  match code with
  | 0 => weigh data (x.getD 1 .none) (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0)
  | 1 => picks data (x.getD 1 .none) (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0) (w.getD 4 0) (w.getD 5 0)
  | 2 => spread .F data (w.getD 0 0) (w.getD 1 0)
  | _ => spread .E data (w.getD 0 0) (w.getD 1 0)
end FV.Op.Bits
