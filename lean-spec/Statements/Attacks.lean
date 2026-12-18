-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.HonestService
import Statements.Integers
import Statements.Placements
import KL.FinalSystem
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **State-extending queries.** A hash query is _state-extending_ if it consists of an odd number of bytes, of which the last is $2$ or $130$. The queries that extend a transcript state (`chain`) are of this form, and the queries that check a proof of work (`search`) are not. -/
def ExtendsState (input : BitString) : Prop :=
  ∃ bytes, digestOf bytes = .query input .done ∧
    bytes.length % 2 = 1 ∧ (bytes.getLastD 0).toNat % 128 = 2

/-! **State-extending queries of an algorithm.** An algorithm _makes at most $s$ state-extending queries_ (`ExtendsState`) if no path of its tree has more than $s$ of them. -/
def RandomizedAlgorithm.ExtensionBound {α : Type} :
    RandomizedAlgorithm α → ℕ → Prop
  | .done _, _ => True
  | .query input next, s => ∃ t ≤ s, (ExtendsState input → t < s) ∧
      ∀ x, (next x).ExtensionBound t
  | .sample _ next, s => ∀ x, (next x).ExtensionBound s

/-! **State-extending queries of an adaptive adversary.** The same is said of an adaptive adversary (`AdaptiveAdversary`). -/
def AdaptiveAdversary.ExtensionBound {Message Reply : Type} :
    AdaptiveAdversary Message Reply → ℕ → Prop
  | .stop, _ => True
  | .query input next, s => ∃ t ≤ s, (ExtendsState input → t < s) ∧
      ∀ x, (next x).ExtensionBound t
  | .sample _ next, s => ∀ x, (next x).ExtensionBound s
  | .send _ next, s => ∀ x, (next x).ExtensionBound s

end Statements
