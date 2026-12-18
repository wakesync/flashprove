-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a key owes, so that its papers have the text's IOP. -/
import Direct.Papers
namespace Readable
open KL
/-- Each definition reads shown arrays only, or rests on a secret one; no array is both. -/
def Sees : List Step → List Toss → (shown secret : List ℕ) → Prop
  | [], _, _, _ | .draw :: _, [], _, _ => True
  | .draw :: l, t :: ts, a, b => let new := t.made.toList.map (·.1); new.Disjoint b ∧ Sees l ts (new ++ a) b
  | .send id _ :: l, ts, a, b => id ∉ b ∧ Sees l ts (id :: a) b
  | .commit .. :: l, ts, a, b => Sees l ts a b
  | .query id f M .. :: l, ts, a, b => (f = indexWord → [M, f] ⊆ a) ∧ id ∉ b ∧ Sees l ts (id :: a) b
  | .define id _ body :: l, ts, a, b => if (ids body).any (· ∈ b) then id ∉ indexColumns :: a ∧ Sees l ts a (id :: b) else ids body ⊆ a ∧ id ∉ b ∧ Sees l ts (id :: a) b
  | x@(.ghost id g) :: l, ts, a, b => if x.hides || g.ids.any (· ∈ b) then id ∉ indexColumns :: a ∧ Sees l ts a (id :: b)
      else ((Fact.is id g).told (· ⊆ a)).isSome ∧ id ∉ b ∧ Sees l ts (id :: a) b
namespace Program
variable (P : Program)
def secret : List ℕ := (P.circuit.bind (·.words)).toList
/-- The index's definitions, word and answers. -/
def front : List Step := { P with steps := [] }.lines
def Sees (shown : List ℕ) : Prop := (indexColumns :: shown).Disjoint P.secret ∧ (∀ x ∈ P.front, ∃ id vs body, x = .define id vs body ∧ (ids body).Disjoint P.secret) ∧
  Readable.Sees (P.front ++ P.steps) P.tosses shown P.secret
def rules : List ℕ := P.steps.filterMap fun | .commit _ _ _ rule => some rule | _ => none
end Program
structure Key.Sees (K : Key) (N : Labels) : Prop where
  once : ∀ g l, let P := (K.side g).program l; P.Sees (((K.slim N).pair.side g).start false).shown ∧ ∀ r ∈ P.rules, r = 0
  batch : K.batch.Sees (K.slim N).pair.begin.shown ∧ 99 ∉ K.batch.rules
  data : ∀ g, let P := (K.side g).commit; P.drawn = [] ∧ P.lists = [] ∧ (P.data.map (·.1)).Nodup ∧ ∀ x ∈ P.near, x.2.exact
  unfed : (K.safeguard.commit.data.map (·.1)).Disjoint (K.batch.drawn.map (·.1))
  apart : (K.slim N).part.book.base.Nodup ∧ 2 ^ 40 ∉ (K.slim N).part.book.base
  spans : K.weights.spare = 0 ∧ K.spans ≠ 0 ∧ (K.batch.lists = [] → K.spans = 1) ∧ (K.terms.prompted.isSome → K.batch.lists = [])
end Readable
