-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a comparison of two programs shows. Left is the description, right the text. -/
import KL.Ops
import KL.GhostRun
namespace Readable.Conform
open KL FlashProve HashCore.F128
abbrev Z := ZMod p128
abbrev Held := Leaves Z × Coins Z

/-- The same moves and related results. The list has both names of each oracle so far, the latest first. -/
inductive Alike {α β : Type} (R : α → β → Prop) : List (ℕ × ℕ) → Iop.Verifier ℕ α → Iop.Verifier ℕ β → Prop
  | accept {N a b} : R a b → Alike R N (.accept a) (.accept b)
  | reject {N} : Alike R N .reject .reject
  | message {N n u v} : (∀ x, Alike R N (u x) (v x)) → Alike R N (.message n u) (.message n v)
  | oracle {N a b s u v} : Alike R ((a, b) :: N) u v → Alike R N (.oracle a s u) (.oracle b s v)
  | toss {N n u v} : (∀ x, Alike R N (u x) (v x)) → Alike R N (.toss n u) (.toss n v)
  | query {N a b places u v} : (N.map (·.1)).idxOf a = (N.map (·.2)).idxOf b → (∀ x, Alike R N (u x) (v x)) →
      Alike R N (.query [a] places u) (.query [b] places v)

/-- Both programs end in an empty check; their checks are listed apart. -/
structure Job where
  (left right : Ops)
  /-- These arrays are equal at the start. -/
  given : ℕ → ℕ → Bool
  /-- For the search alone: such arrays have the same number here (true for right). -/
  print : Bool → ℕ → UInt64 := fun _ _ => 0
  oracles : List (ℕ × ℕ) := []
  /-- To show at the end: equal arrays, equivalent checks, and claims that hold on the left. -/
  equal : List (ℕ × ℕ) := []
  checks : List Claim × List Claim := ([], [])
  facts : List Claim := []
  /-- A reader puts any arrays of its own in these places, and its checks are equivalent too. -/
  own : List (ℕ × ℕ) := []
  reads : List Claim × List Claim := ([], [])
structure Job.Ends (J : Job) (a b : Held) : Prop where
  coins : a.2 = b.2
  equal : ∀ q ∈ J.equal, a.1 q.1 = b.1 q.2
  checks : J.checks.1.all (·.check a.1 a.2) = J.checks.2.all (·.check b.1 b.2)
  facts : ∀ c ∈ J.facts, c.check a.1 a.2
  reads : ∀ σ τ : Leaves Z, (∀ i ∉ J.own.map (·.1), σ i = a.1 i) → (∀ j ∉ J.own.map (·.2), τ j = b.1 j) →
    (∀ q ∈ J.own, σ q.1 = τ q.2) → J.reads.1.all (·.check σ a.2) = J.reads.2.all (·.check τ b.2)
def Job.Done (J : Job) : Prop := ∀ (G : Ground p128) (σ τ : Leaves Z), (∀ i j, J.given i j → σ i = τ j) →
  Alike J.Ends J.oracles (J.left.verifier G (·, ·) σ 0) (J.right.verifier G (·, ·) τ 0)
end Readable.Conform
