-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Powers of T. The largest table of exponents is a product b[i, j] * c[j, x] with short c, for which there is a faster instruction. -/
import FV.Lower.Monad
namespace FV.Low
namespace Exp

/-- The instruction that wrote r. Nothing is proved of it. -/
def peek (r : Reg) : M Instr := fun s => .ok (s.code.getD (r - s.inputs) default) s fun _ h => h
/-- The words of the sum that lays such a product. -/
def productWords (I J X : ℕ) : List ℕ := [I * J * X, 1, 13, 0, 0, 0, I, J * X, J, 0, J, X, 1, X, X, 1, 0, 1]
end Exp

open Exp in
/-- T to the first n entries of logs. An equal instruction gets the same register, which is how the product is recognized. -/
def exponentiated (logs : Reg) (n : ℕ) : M Reg := do
  let i ← peek logs
  let (I, J, X, b, c) := (i.words.getD 6 0, i.words.getD 10 0, i.words.getD 14 0, i.args.getD 0 0, i.args.getD 1 0)
  if i.words = productWords I J X ∧ 32 ≤ X ∧ n = I * J * X then
    let same ← emit .far 17 [b, c] (productWords I J X)
    need (same = logs) "exp: the product has another register"
    emit .far 45 [b, c] [I * J, X, J]
  else emit .far 38 [logs] [n]
end FV.Low
