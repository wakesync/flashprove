-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where several values serve, the witness picks one, by an array that nothing else reads. -/
import Direct.World
noncomputable section
namespace Readable.Direct.Offer
open KL
/-- The entries at up to 64 indices below 2 ^ 64. -/
def Indices := {l : List (Fin (2 ^ 64)) // l.length ≤ 64}
instance : Finite Indices := List.finite_length_le _ 64
def entries (x : Values) (l : Indices) : F := x (l.1.map (↑))
/-- The array has entries for each set of values. -/
def array : ℕ × List ℕ := (2 ^ 24 + 14, [Nat.card (Set (Indices → F)), Nat.card Indices])
def picked (x : Values) (all : Set (Indices → F)) (l : Indices) : F := x [Finite.equivFin _ all, Finite.equivFin _ l]
/-- Tables as one array. -/
def joined (θ : ℕ → Values) (l : List ℕ) : F := θ l.head! l.tail
variable {α : Type} [Nonempty α] (σ : Leaves F) (view : α → Values) (P : α → Prop)
/-- A value with P, which has the picked entries if some such value has. -/
def pick : α := let all := (entries <| view ·) '' {a | P a}; let x := picked (σ array.1) all
  Classical.epsilon fun a => P a ∧ (x ∈ all → entries (view a) = x)
end Readable.Direct.Offer
