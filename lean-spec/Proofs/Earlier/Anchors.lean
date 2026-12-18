-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Language.Regex
import Mathlib.Data.Set.Insert
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Nat
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
namespace Statements

/-! **Anchors.** Seven _anchors_ are conditions on a place between symbols: the start or the end of the text, the start or a place after the symbol $256$, the start of a word, the end of a word, either of these two, or neither. Words consist of ASCII letters, digits and underscores. -/
def AnchorHolds (text : List ℕ) (i : ℕ) :
    StatementLanguage.Anchor → Prop :=
  let before := if i = 0 then none else text[i - 1]?
  let after := text[i]?
  let W (symbol : Option ℕ) : Prop := ∃ s ∈ symbol,
    s ∈ Set.Icc 48 57 ∪ Set.Icc 65 90 ∪ {95} ∪ Set.Icc 97 122
  fun
  | .textStart => before = none
  | .textEnd => after = none
  | .pieceStart => before = none ∨ before = some 256
  | .wordStart => ¬ W before ∧ W after
  | .wordEnd => W before ∧ ¬ W after
  | .wordBoundary => ¬ (W before ↔ W after)
  | .notWordBoundary => W before ↔ W after

end Statements
