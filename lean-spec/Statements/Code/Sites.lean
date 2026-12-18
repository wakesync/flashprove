-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Statements.Code.QueryCounts
import Statements.Together
import KL.FreeSigns
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The randomness of a commitment.** The _randomness of a commitment_ consists of a tape of one line (`RandomTape.sample`), with a given number of cells, and a table of salts (`drawSalts`). -/
def drawShared (cells : ℕ) :
    RandomizedAlgorithm (RandomTape × Salts) := do
  pure (← RandomTape.sample 1 cells, ← drawSalts 32)

/-! **Taking over shared randomness.** Let each secret have a commit program, a commitment format, and the randomness of a commitment. A provider _takes over_ this randomness by writing it over the following parts of its own tapes and salts, which are all the randomness that a commitment depends on (`Encoding.commitOutput`).

- Line $0$ of the secret's tape, in the cells that its prover program has.
- The salts of the word's symbols and of the salted commitment. These lie in group $0$ for the weights, and in group $4$ for the safeguard (`HonestProvers.commitOutputs`). -/
def withShared (program : Bool → ProverProgram)
    (format : Bool → CommitmentFormat)
    (shared : Bool → RandomTape × Salts)
    (own : (Bool → RandomTape) × Salts) : (Bool → RandomTape) × Salts :=
  (fun g line cell =>
    if line = 0 ∧ line < (program g).lines ∧ cell < (program g).cells
    then (shared g).1 0 cell else own.1 g line cell,
  fun (group, tree, leaf) =>
    let g : Bool := group = 4
    if (group = 0 ∨ g) ∧
      (tree = 0 ∧ leaf < (format g).symbols ∨ tree = 1 ∧ leaf = 0)
    then (shared g).2 (0, tree, leaf) else own.2 (group, tree, leaf))

end Statements
