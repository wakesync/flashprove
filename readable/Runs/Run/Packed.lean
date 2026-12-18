-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Protocol.Program
/- Choices as terms: each line is one number, in base 10 ^ 19 under a leading 1. -/
namespace Readable
def unpackLine : (fuel n : ℕ) → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n ≤ 1 then [] else n % 10 ^ 19 :: unpackLine fuel (n / 10 ^ 19)
def unpack (all : List (String × List ℕ)) : Choices := ⟨all.map fun (name, lines) => (name, lines.map fun n => unpackLine n n)⟩
open Lean Elab Term in
/-- The choices in a file. A line has a name and numbers. -/
elab "choices% " file:str : term => do
  let all := (← IO.FS.lines file.getString).foldr (init := ({} : Assoc String (List ℕ))) fun l m =>
    let (name, numbers) := ((l.splitOn " ").filter (· ≠ "")).span (!·.isNat)
    m.alter (" ".intercalate name) fun old => numbers.foldr (·.toNat! + 10 ^ 19 * ·) 1 :: old.getD []
  pure (mkApp (mkConst ``unpack) (toExpr all.1))
end Readable
