-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerComplete.lean: what it means that the verifier of an interactive oracle proof accepts a strategy at all coins.
No hash function occurs.
-/
import Face.CompilerProver

set_option autoImplicit false
namespace FlashProve.Compiler
variable {Name Secret Weights Safeguard Verdict α β : Type} [DecidableEq Name]

def Coins (count : ℕ) (coins : List Bytes) : Prop := coins.length = count ∧ ∀ coin ∈ coins, coin.length = 32

/-- The property holds of the result at all coins. -/
def Strategy.Always (property : β → Prop) : Strategy Name β → Prop
  | .done result => property result
  | .message _ next | .oracle _ _ _ next | .answer _ _ _ next => next.Always property
  | .coins count next => ∀ coins, Coins count coins → (next coins).Always property
  | .draw cells next => ∀ coins, Coins cells.length coins → (next coins).Always property
  | .work _ next => ∀ found, (next found).Always property

variable (dropped : β → Prop) (agree : β → α → Prop) in
/-- At all coins, the strategy ends in a dropped result, or the rounds follow its schedule and accept with a result that agrees.
A proof of work has at most 55 bits, so that its number fits eight bytes; after a search that finds nothing the result is dropped. -/
def Rounds.Accepts (rounds : Rounds Name α) (strategy : Strategy Name β) (oracles : List (Name × TreeShape × Leaves)) : Prop :=
  strategy.Always dropped ∨ match strategy with
  | .done result => ∃ outcome, rounds = .accept outcome ∧ agree result outcome
  | .message bytes next => ∃ rest, rounds = .message bytes.length rest ∧ (rest bytes).Accepts next oracles
  | .oracle name shape leaves next => ∃ rest, rounds = .oracle name shape rest ∧ rest.Accepts next ((name, shape, leaves) :: oracles)
  | .coins count next => ∃ rest, rounds = .coins count rest ∧ ∀ coins, Coins count coins → (rest coins).Accepts (next coins) oracles
  | .draw cells next => ∃ rest, rounds = .draw cells rest ∧ ∀ coins, Coins cells.length coins → (rest coins).Accepts (next coins) oracles
  | .answer names places marked next => ∃ rest, ∃ opened : List (TreeShape × Leaves), rounds = .query names places marked rest ∧
      names.map (oracles.lookup ·) = opened.map some ∧ (∀ oracle ∈ opened, ∀ place ∈ places, place < oracle.1.leaves ∧
        (oracle.2 place).2.length = oracle.1.leafLength ∧ (oracle.1.rule.saltLength = 0 ∨ (oracle.2 place).1.length = 32)) ∧
      (rest (opened.map fun oracle => places.map fun place => (oracle.2 place).2)).Accepts next oracles
  | .work bits next => ∃ rest, rounds = .work bits rest ∧ bits ≤ 55 ∧ rest.Accepts (next true) oracles ∧ (next false).Always dropped
end FlashProve.Compiler
