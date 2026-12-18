-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NarrowNeat.lean: tests on views, lines and texts, under which each member has words and advice. -/
import KL.NarrowRun
import KL.BridgeOnto
import KL.SpecCousins
namespace KL.Narrow
open Spec
open Dsl (Value Model)
/-- Levers, and a test of the values at which they are used. -/
structure Tools where
  (all : List Lever) (fine : String → Place → List ℤ → Bool)
def Line.found (levers : Tools) : Line → Bool | .lever name p _ s => (levers.all.find? (·.name = name)).isSome ∧ levers.fine name p s | _ => true
/-- Public data that a world can hold. -/
def More.held (X : More) : Bool := (X.data.map (·.1)).Nodup ∧ ∀ q ∈ X.data, q.1.kind = .data ∧ Bridge.allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126
def names (l : List Line) : List String := l.filterMap fun | .word name .. => some name | _ => none
/-- Not the word of a variable. -/
def pathy (name : String) : Bool := name.toList[11]?.any (· ≠ 'v')
def wordy (l : List Line) : Bool := ((names l).filter pathy).Nodup ∧ l.all fun | .word name low high => name.startsWith top ∧ low ≤ high ∧ high < 2 ^ 48 | _ => true
def View.subs : View → List View | .node _ l => l.map (·.2) | .list l => l | .cases l => l.map (·.2) | .once _ v => [v] | _ => []
def View.every (p : View → Bool) : ℕ → View → Bool | 0, _ => false | d + 1, v => p v ∧ v.subs.all (every p d)
def Word.hosted (x : Word) : Bool := ∀ n ∈ x.ex.names, Spec.hosted n.key
def leaves (p : Value) : List Value := p.parts.filter (!· matches .list _)
/-- No array in it has equal entries alone. -/
def rigid (t : Value) : Bool := t.parts.all fun
  | .atom _ | .node .. => true | p@(.list _) => let l := leaves p; l.any fun x => !x matches .int _ || l.any (x ≠ ·) | _ => false
def stays (x : Word) : Bool := x.shown.startsWith top ∨ x.shown.endsWith "/state_space" ∨ x.shown.endsWith "/through"
def Word.key (x : Word) : String := match x.ex with | .leaf n _ => n.key | _ => ""
def Word.switch (x : Word) : Bool := x.key.startsWith "mask/"
def Word.leads (x : Word) : Bool := x.key ∈ ["mask/super/state_space", "mask/super/through"]
def View.plain : View → Bool
  | .atom t => rigid t | .cases l => ∀ q ∈ l, q.1.hosted ∧ (q.1.shown.startsWith "mask/" → q.1.switch) ∧ (q.1.leads → stays q.1) | .count c => (c.most < 2 ^ 40 ∧ c.size.words.all (·.hosted)) ∧ c.bit.all fun b => (List.range (c.most / c.size.unit + 1)).all (b · |>.hosted) | _ => true
def Host.view (H : Host) : View := .list (.cases H.places :: H.ends.map (·.2))
def layerAt (s : Value) (i : ℕ) : Value := (match s with | .list l => l.getD i default | .times _ _ _ _ x => x | x => x).inLayer i
/-- **A test in the walk**: views read no word of the spec, and words, data and advice don't clash. -/
def tidy (levers : Tools) (hosts : List Host) (families : List Model) : Bool := (hosts.all fun H => H.on.hosted ∧ H.view.every (·.plain) 32) ∧
  (rawLines hosts families).toOption.any fun raw => wordy raw ∧ raw.all (·.found levers) ∧ (more levers.all raw.eraseDups).keys.Nodup
/-- All blocks that a layer's text offers. -/
def blocksOf (s : Value) : List Value := s.alternatives.flatMap (·.items.flatMap (·.alternatives))
/-- A choice of lists, each of choices of blocks that pass the test. -/
def layered (p : Value → Bool) (s : Value) : Bool := s.alternatives.all (· matches .list _) ∧ (blocksOf s).all fun b => (b matches .node ..) ∧ p b
/-- From 1 to so many layers, each so. -/
def piles (most : ℕ) (p : Value → Bool) (m : Model) : Bool := m.layers.alternatives.all fun s =>
  (match s with | .list l => l ≠ [] | .times _ low .. => 0 < low | _ => false : Bool) ∧ s.most ≤ most ∧ (List.range s.most).all fun i => layered p (layerAt s i)
/-- All sizes that it admits are multiples of the step, in this range. -/
def among (low high step : ℕ) : Value → Bool
  | .int n => low ≤ n ∧ n ≤ high ∧ step ∣ n.toNat | .upTo a b g | .size _ a b g => low ≤ a ∧ b ≤ high ∧ step ∣ g
  | .once _ x => among low high step x | .choice x y => among low high step x ∧ among low high step y | _ => false
def vars (l : List Value) : List String := l.filterMap fun | .size x .. | .once x _ => some x | _ => none
end KL.Narrow
