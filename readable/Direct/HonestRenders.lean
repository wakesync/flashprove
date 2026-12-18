-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How the moves of a finished program stand to the last script of its run. -/
import Direct.HonestPathStep
import Direct.HonestFormed
noncomputable section
namespace Readable.Direct
open KL Function
variable (P : Play) (last : Script) (f : KL.Name → KL.Name) (inputs : List Var × List KL.Term) (first : List (ℕ × Covered))

def Play.shows (a : List Move) : List ℕ := P.start ++ a.flatMap showsOf
/-- Coins are renamed by f, the inputs are defined at the delegation point, and the index's word, answers and columns are defined.
first has the covers of arrays at the start. -/
structure RendersText : Prop where
  keeps : ∀ k, (f k).1 = k.1
  send : ∀ id shape, .send id shape ∈ P.moves ↔ .send id shape ∈ last.loud
  commit : ∀ id n rows, .commit id n rows ∈ P.moves → ∃ rule, .commit id n rows rule ∈ last.loud
  query : ∀ id o M s i r, .query id o M s i r ∈ last.loud → o ≠ indexWord → .query id o M ⟨s, 0⟩ ⟨i, 1⟩ ⟨r, 2⟩ ∈ P.moves
  queried : ∀ id o M s i r, .query id o M s i r ∈ P.moves → .query id o M s.top i.top r.top ∈ last.loud
  order : ∀ a m b id shape, P.moves = a ++ m :: b → m.takes = some (id, some shape) → ∃ a' s b', last.loud = a' ++ s :: b' ∧ s.takes = some (id, shape) ∧
    draws a' ≤ rounds a ∧ a'.filterMap Step.told ⊆ P.shows a ∧ (∀ i ∈ [indexWord, indexAns], i ∈ P.shows P.moves → i ∈ P.shows a) ∧
    ∀ q ∈ last.delegated, (last.ahead q.1).length ≤ a'.length → q.2.inputs.head! ∈ P.shows a
  /-- The index stands ahead of all messages, and the inputs behind those ahead of the delegation point. -/
  front : ∃ a, a <+: P.moves ∧ (∀ m ∈ a, m matches .define ..) ∧ ∀ i ∈ [indexWord, indexAns], i ∈ P.shows P.moves → i ∈ P.shows a
  handed : ∀ q ∈ last.delegated, ∃ a, a <+: P.moves ∧ q.2.inputs.head! ∈ P.shows a ∧ ∀ m ∈ a, (m matches .send .. | .query ..) →
    showsOf m ⊆ (last.ahead q.1).filterMap Step.told
  defined : ∀ x, P.Fits x → ∀ id vs body, .define id vs body ∈ last.all ∨ (∃ q ∈ last.delegated, id = q.2.inputs.head!) ∧ (vs, body) = inputs →
    x.τ id = bodyVal x.τ (x.ρ ∘ f) vs [] body
  ghosts : ∀ id g, .ghost id g ∈ last.all → g.plain → .ghost (.is id g) ∈ P.moves
  made : ∀ x, P.Fits x → ∀ r : ℕ, ∀ t ∈ last.tosses[r]?, ∀ q ∈ t.made.toList, x.τ q.1 = q.2.2.val 0 (x.raw r (f (r, q.2.1)).2)
  columns : ∀ x, P.Fits x → ∀ id M s i r, .query id indexWord M s i r ∈ last.loud → clip [s, r] (x.τ id) = x.τ id ∧
    ((∃ y, x.τ M = (Made.spots (i + 1) (s + 1)).val 0 y) → last.Indexed (i + 1) (r + 1) → x.τ id = opened (x.τ indexWord) (x.τ M) s i r)
  index : ∀ x, P.Fits x → ∀ length rows body, last.indexSteps.back? = some (.define indexRows [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩] body) →
    0 < last.positions ∧ 0 < length ∧ 0 < rows → x.τ indexWord = coded last.positions length rows (x.τ 0) (x.τ indexRows) (x.τ indexErrors) ∧
      x.τ indexAns = coded 2 length rows (x.τ indexZ) (x.τ indexRows) 0
  checks : ∀ c ∈ last.checks.toList, (∀ i ∈ ids c.terms, i ∉ P.own) → ∃ c' ∈ P.shared, ∀ (τ : Leaves F) ρ, c'.check τ ρ = c.check τ (ρ ∘ f)
  checked : ∀ c' ∈ P.shared ++ P.reads, ∃ c ∈ last.checks.toList, ∀ (τ : Leaves F) ρ, c'.check τ ρ = c.check τ (ρ ∘ f)
  covers : P.covers = first ++ last.covers.toList
end Readable.Direct
