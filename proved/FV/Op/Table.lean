-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of products over bits, of powers and of points: the meaning of the instructions of op_table.rs. -/
import FV.Op.Halves
import FV.Op.Points
namespace FV.Op.Table

noncomputable def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val := match code with
  | 0 => Points.eval x w
  | 1 => halve .F x w
  | 2 => halve .E x w
  | 3 => raise .F x w
  | 4 => raise .E x w
  | _ => .none
end FV.Op.Table
