-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Narrow.lean: further words and rules of a commit program, as lines (statement/narrow.py). KL/NarrowRun makes them from a spec. -/
import KL.SpecCut
import KL.IntsBounds
namespace KL.Narrow
open Spec
/-- A number that the words give, with its printed name. -/
structure Word where
  (shown : String) (ex : Ex)
deriving DecidableEq
def Word.val (x : Word) (w : Tensors) : ℤ := x.ex.val (ofWeights w) 0
def Word.on (x : Word) (w : Tensors) : Bool := x.val w = 1
def Word.not (x : Word) : Word := ⟨"!" ++ x.shown, 1 - x.ex⟩
/-- A word of the spec. -/
def own (name : String) : Word := ⟨name, Menu.word 0 name⟩
def product (l : List Word) : Ex := l.foldr (·.ex * ·) 1
def times (l : List Ex) (a : Ex) : Ex := l.foldr (· * ·) a
/-- A number times words. -/
structure Size where
  (unit : ℕ) (words : List Word)
deriving DecidableEq
def Size.ex (x : Size) : Ex := .num x.unit * product x.words
def Size.val (x : Size) (w : Tensors) : ℤ := x.unit * (x.words.map (·.val w)).prod
/-- Layer 0 has the places of the model. -/
structure Place where
  (layer : ℕ) (key : String)
deriving DecidableEq
def Place.shown (p : Place) : String := if p.layer = 0 then p.key else s!"layer{p.layer - 1}/{p.key}"
/-- Rules that hold committed numbers to public ones, under a gate. The number tells a class's levers apart. -/
structure Lever where
  name : String
  rules : ℕ → Place → List ℤ → (gate : Ex) → Rules
  data : ℕ → Place → List ℤ → Data
  /-- Untrusted. -/
  naming : Naming := {}
  /-- Untrusted: the weights that it fixes. -/
  sample : Place → List ℤ → List (Nm × (List ℕ → ℤ))
  Means : Place → List ℤ → Tensors → Prop
/-- **What a lever owes.** -/
def Lever.Sound (L : Lever) : Prop := ∀ k p s gate W, Based (L.data k p s) W → (L.rules k p s gate).Hold W → (∀ e, gate.val W e = 1) → L.Means p s W.weights
def top : String := "model/spec"
def ranged (q : String × ℕ × ℕ) : Nm × List Ix × ℤ × ℤ := (⟨.weight, 0, q.1⟩, [.on [⟨0, 90⟩]], q.2.1, q.2.2)
def Means (levers : List Lever) (w : Tensors) (name : String) (p : Place) (s : List ℤ) : Prop := ∃ L ∈ levers.find? (·.name = name), L.Means p s w
abbrev Gate := List Word
inductive Line
  | word (name : String) (low high : ℕ) | off (g : Gate) | one (g : Gate) (picks : List String) | same (g : Gate) (a b : Size) | most (g : Gate) (high : ℕ) (a : Size) | lever (name : String) (p : Place) (g : Gate) (value : List ℤ)
deriving DecidableEq
def Line.shown : Line → String := let gate (g : Gate) := "[" ++ " ".intercalate (g.map (·.shown)) ++ "]"; let size (x : Size) := "*".intercalate (toString x.unit :: x.words.map (·.shown)); fun
  | .word name low high => s!"word {name} {low} {high}" | .off g => s!"off {gate g}" | .one g picks => " ".intercalate ("one" :: gate g :: picks)
  | .same g a b => s!"same {gate g} {size a} {size b}" | .most g high a => s!"most {gate g} {high} {size a}" | .lever name p g s => s!"lever {name} {p.shown} {gate g} {",".intercalate (s.map toString)}"
/-- What a lever's line gives; without a lever of that name its rules can't hold. -/
def Line.by {α} (levers : List Lever) (f : Lever → Place → List ℤ → Gate → α) (none : α) : Line → α
  | .lever name p g s => (levers.find? (·.name = name)).elim none (f · p s g) | _ => none
def limbs (k : ℕ) : String := s!"spec/most{k}"
def Line.rules (levers : List Lever) (k : ℕ) : Line → Rules
  | .word name low high => { within := [ranged (name, low, high)] } | .off g => { zero := [product g] } | .one g picks => { zero := [product g - .total (picks.map (own · |>.ex))] }
  | .same g a b => { zero := [product g * (a.ex - b.ex)] } | .most g high a => (Ints.atMost (limbs k) [] 0 (product g * (.num high - a.ex)) high.size).rules 0
  | x => x.by levers (fun L p s g => L.rules k p s (product g)) { zero := [1] }
/-- Lines with their numbers among the levers, or among the bounds. -/
def tagged : List Line → ℕ → ℕ → List (Line × ℕ)
  | [], _, _ => [] | x :: l, k, n => if x matches .most .. then (x, n) :: tagged l k (n + 1) else (x, k) :: tagged l (if x matches .lever .. then k + 1 else k) n
/-- Further one-time rules, with their public data and the keys of their advice. -/
structure More where
  (rules : Rules := {}) (data : Data := []) (keys : List String := []) (naming : List Naming := []) (sample fill : World → List (Nm × (List ℕ → ℤ)) := fun _ => [])
  /-- What isn't laid. -/
  cut : Cut := {}
def more (levers : List Lever) (lines : List Line) : More := let l := tagged lines 0 0
  { rules := .all (l.map fun q => q.1.rules levers q.2), data := l.flatMap fun q => q.1.by levers (fun L p s _ => L.data q.2 p s) [], naming := if lines = [] then [] else levers.map (·.naming)
    keys := l.filterMap fun q => if q.1 matches .most .. then some (limbs q.2) else none
    sample W := l.flatMap fun q => q.1.by levers (fun L p s g => if (product g).val W 0 = 1 then L.sample p s else []) [] }
end KL.Narrow
