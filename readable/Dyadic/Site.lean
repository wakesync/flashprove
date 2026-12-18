-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What sites mean (KL.Bf16.Entry). -/
import Dyadic.Twins.Site
import Dyadic.TensorAlgebra
import KL.Bf16Fill
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16
def Bit (x : Dya) : Prop := x = 0 ∨ x = 1
/-- 0 modulo the prime. -/
def Vanishes (x : Dya) : Prop := Dya.into Direct.F x = 0
variable [Setting] (θ θ' : Tabs F) (η : Place)
def Tensor.V.rat (a : Tensor.V) (θ : Tabs F) (η : Place) : ℚ := (a.val θ η).rat
def Grid.V.Whole (t : Grid.V) (θ : Tabs F) (η : Place) : Prop := ∀ k < t.table.width, ∃ z : ℤ, t.at θ η k = z
namespace Bfloat.Site.V
variable (x : Bfloat.Site.V)
abbrev id : ℕ := x.table.table.id
abbrev hashed : Bool := x.table.table.hashed
def bits (k : ℕ) : ℤ := ⌊(x.table.at θ η (x.first + k)).rat⌋
def outputs : List Atom.V := [x.value, x.highest, x.masked]
/-- The tensor lies on the table's axes, and has these values of the planes. -/
def Reads (a : Tensor.V) (f : (ℕ → ℤ) → ℚ) : Prop :=
  a.Good ∧ (∀ i ∈ Tensor.reads.V a, i = x.id) ∧ a.axes ⊆ Grid.axes.V x.table ∧ ∀ θ η, InRange η → x.table.Whole θ η → a.rat θ η = f (x.bits θ η)
/-- What sitesOn makes. -/
structure Laid : Prop where
  table : Proper (Grid.axes.V x.table) ∧ (∀ m ∈ x.table.masks, m = []) ∧ x.first + x.entry.width ≤ x.table.table.width
  value : x.Reads x.value fun b => if x.entry.shape = .whole then x.entry.cell.size.val b else (x.entry.part b 0 "value").2
  (highest : x.Reads x.highest (x.entry.cell.highest.val ·)) (masked : x.Reads x.masked (x.entry.cell.masked.val ·))
  (boundary : x.Reads x.boundary x.entry.boundary) (D : x.Reads x.D (x.entry.D.val ·))
  B : x.Reads x.B fun b => 2 ^ x.entry.first * x.entry.B1.val b * x.entry.B2.val b
  axes : ∀ a ∈ x.outputs, a.axes = Grid.axes.V x.table
/-- With its sum. -/
structure Good : Prop extends x.Laid where
  entry : x.entry ∈ entries ++ entries.map (·.second)
  (S : x.S.Good ∧ ∀ v ∈ x.S.axes, v.size ≠ 1 → v ∈ Grid.axes.V x.table) (mask : ∀ a ∈ x.mask, a.Good)
  psi : x.psi.Good ∧ x.psi.axes = Grid.axes.V x.table ∧
    ∀ θ η, InRange η → x.table.Whole θ η → x.psi.rat θ η = x.entry.phi (x.bits θ η) (x.S.rat θ η) - 1 / 2
def Gridded : Prop := Bf16.Grid x.entry.point (x.S.rat θ η)
def Masked : Prop := ∀ a ∈ x.mask, (x.masked : Tensor.V).val θ η = a.val θ η
/-- What an honest prover keeps. -/
def _root_.KL.Bf16.Entry.Firm (E : Entry) (hashed : Bool) (b : ℕ → ℤ) (S : ℚ) : Prop :=
  |2 * E.phi b S - 1| ≤ 1 ∧ (E.shape = .store → |E.value b| ≤ 2 ^ 128) ∧ (hashed = false → E.Strict b S)
/-- **What is asked of a site** beside its entry constraints. -/
def At (honest : Bool) (η : Place) : Prop :=
  |x.psi.rat θ η| ≤ 32 ∧ x.Masked θ η ∧ (honest → x.entry.Firm x.hashed (x.bits θ η) (x.S.rat θ η))
def Loose : Prop := x.entry.Loose (x.bits θ η) (x.S.rat θ η) ∧ x.Masked θ η
def Strict : Prop := x.entry.Strict (x.bits θ η) (x.S.rat θ η) ∧ x.Masked θ η
end Bfloat.Site.V
/-- The tables are the same, but for prescribed ones, which have the same outputs. -/
def Akin (all : List Bfloat.Site.V) (θ θ' : Tabs F) : Prop := (∀ i, (∀ x ∈ all, x.id = i → x.hashed) → θ i = θ' i) ∧
  ∀ x ∈ all, ∀ a ∈ x.outputs, ∀ η, InRange η → (a : Tensor.V).val θ η = (a : Tensor.V).val θ' η
end Readable.Direct.Dy
