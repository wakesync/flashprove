-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Cells.lean: the kinds of draw that read cells of a state, their uses, and the numbers a work may take.
-/
import ThirdParty.BoringSSL.Bin
namespace HashCore

/-- The kinds of draw. -/
inductive DrawKind where
  /-- C and phi; the mask state; Q1 and Q2 (use 12). -/
  | cphi | mask | q
  /-- Places of lists, of the plain stages and the last, places of weights in a batch and in a setup (labels
  for the ledger: the same cells), leaves of a tree, naming points (use 8). -/
  | places | ends | wplaces | wplacesS | leaves | names
  /-- Signed bytes, and residues mod q' (use 5). -/
  | bytes | residues
  /-- The streams of use 12: psi0 and C0 (which 9, 10);
  psi, C2, C3, CA, CV (which 0, 1, 6, 7, 8); the bytes of Q (which 2); the flips
  (which 4, at the mask state); short coins, items of one stream read as z mod 2 ^ 132. -/
  | items0 | items | qbytes | flips | short
  /-- The flips with the matrix beside them. -/
  | mat
  deriving DecidableEq, Repr, Inhabited

/-- The use that a kind of draw asks. -/
def DrawKind.use : DrawKind → Nat
  | .cphi | .mask | .q | .items0 | .items | .qbytes | .flips | .short | .mat => 12
  | .places | .ends | .wplaces | .wplacesS | .leaves | .names => 8
  | .bytes | .residues => 5
/-- The numbers that a work of b bits may take. -/
def workCap (b : Nat) : Nat := 2 ^ (b + 9)

end HashCore
