-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Regex.lean: regular expressions over symbols, which are the bytes 0 to 255 and the symbol 256 for a control token: syntax,
meaning, and a program that decides whether an expression occurs in a text. The file imports nothing.
-/
set_option autoImplicit false

namespace StatementLanguage

/-- What stands beside a place of a text: nothing, a control token, a word byte (letter, digit, underscore) or another byte. -/
inductive Neighbour | edge | control | word | other
  deriving DecidableEq, Repr, Inhabited

def Neighbour.of : Option Nat → Neighbour
  | none => .edge
  | some s =>
    if s = 256 then .control
    else if (48 ≤ s ∧ s ≤ 57) ∨ (65 ≤ s ∧ s ≤ 90) ∨ s = 95 ∨ (97 ≤ s ∧ s ≤ 122) then .word else .other

/-- Conditions on a place. At `pieceStart`, the start of the text or the place after a control token. -/
inductive Anchor | textStart | textEnd | pieceStart | wordStart | wordEnd | wordBoundary | notWordBoundary
  deriving DecidableEq, Repr, Inhabited

def Anchor.holds : Anchor → (before after : Neighbour) → Bool
  | .textStart, before, _ => before == .edge
  | .textEnd, _, after => after == .edge
  | .pieceStart, before, _ => before == .edge || before == .control
  | .wordStart, before, after => before != .word && after == .word
  | .wordEnd, before, after => before == .word && after != .word
  | .wordBoundary, before, after => (before == .word) != (after == .word)
  | .notWordBoundary, before, after => (before == .word) == (after == .word)

inductive Regex
  /-- The empty word. -/
  | empty
  /-- One symbol that lies in one of the closed intervals. -/
  | symbols (ranges : List (Nat × Nat))
  /-- The empty word, at a place that meets the condition. -/
  | anchor (condition : Anchor)
  | sequence (first second : Regex)
  | choice (first second : Regex)
  /-- From `least` to `most` repetitions; none: no upper bound. -/
  | repeated (body : Regex) (least : Nat) (most : Option Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Regex

def inRanges (ranges : List (Nat × Nat)) (s : Nat) : Bool := ranges.any fun (low, high) => low ≤ s && s ≤ high

/-- k steps of a relation lead from i to j. -/
def Steps (step : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => i = j
  | k + 1, i, j => ∃ x, step i x ∧ Steps step k x j

/-- The symbol before place i. -/
def before (text : List Nat) : Nat → Option Nat
  | 0 => none
  | i + 1 => text[i]?

/-- **The expression matches the text from place i up to place j.** -/
def Matches (text : List Nat) : Regex → Nat → Nat → Prop
  | .empty, i, j => i = j
  | .symbols ranges, i, j => j = i + 1 ∧ ∃ s, text[i]? = some s ∧ inRanges ranges s = true
  | .anchor condition, i, j => i = j ∧ condition.holds (.of (before text i)) (.of text[i]?) = true
  | .sequence first second, i, j => ∃ x, Matches text first i x ∧ Matches text second x j
  | .choice first second, i, j => Matches text first i j ∨ Matches text second i j
  | .repeated body least most, i, j => ∃ k, least ≤ k ∧ (∀ n, most = some n → k ≤ n) ∧ Steps (Matches text body) k i j

/-- **The expression occurs in the text**: it matches some piece of it. -/
def OccursIn (expression : Regex) (text : List Nat) : Prop := ∃ i j, i ≤ text.length ∧ Matches text expression i j

/-! The decision procedure, by partial derivatives. That it decides OccursIn: Language/RegexFacts.lean. -/

/-- Whether the expression matches the empty piece at a place with these neighbours. -/
def nullable (before after : Neighbour) : Regex → Bool
  | .empty => true
  | .symbols _ => false
  | .anchor condition => condition.holds before after
  | .sequence first second => first.nullable before after && second.nullable before after
  | .choice first second => first.nullable before after || second.nullable before after
  | .repeated body least most => most.all (least ≤ ·) && (least == 0 || body.nullable before after)

def andThen (first second : Regex) : Regex := if first = .empty then second else .sequence first second

/-- What remains to be matched after the symbol s. -/
def derivatives (before : Neighbour) (s : Nat) : Regex → List Regex
  | .empty => []
  | .symbols ranges => if inRanges ranges s then [.empty] else []
  | .anchor _ => []
  | .sequence first second =>
    (first.derivatives before s).map (andThen · second) ++
      if first.nullable before (.of (some s)) then second.derivatives before s else []
  | .choice first second => first.derivatives before s ++ second.derivatives before s
  | .repeated body least most =>
    if most.all fun n => least ≤ n && 0 < n then
      (body.derivatives before s).map
        (andThen · (.repeated body (if body.nullable before (.of (some s)) then 0 else least - 1) (most.map (· - 1))))
    else []

/-- The search: the remainders of the matches begun so far, then the rest of the text. -/
def search (expression : Regex) (before : Neighbour) (begun : List Regex) : List Nat → Bool
  | [] => (expression :: begun).any (nullable before .edge)
  | s :: rest =>
    (expression :: begun).any (nullable before (.of (some s))) ||
      search expression (.of (some s)) ((expression :: begun).flatMap (derivatives before s)).eraseDups rest

def occursIn (expression : Regex) (text : List Nat) : Bool := search expression .edge [] text

end Regex
end StatementLanguage
