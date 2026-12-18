-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Box.lean: a finite set of addresses of the start: all whose numbers lie below a bound.
-/
import Hide.Twin2.Release

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2

/-- All numbers of the address lie below N. -/
def AdBelow (N : ℕ) : Ad → Prop
  | .leaf tree place => tree < N ∧ place < N
  | .part tree place index => tree < N ∧ place < N ∧ index < N
  | .four tree index => tree < N ∧ index < N
  | .node tree height index => tree < N ∧ height < N ∧ index < N
  | .state index => index < N
  | .cell toss index => toss < N ∧ index < N
  | .try work number => work < N ∧ number < N

def adBox (N : ℕ) : Finset Ad :=
  ((Finset.range N ×ˢ Finset.range N).image fun x => Ad.leaf x.1 x.2) ∪
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).image fun x => Ad.part x.1 x.2.1 x.2.2) ∪
  ((Finset.range N ×ˢ Finset.range N).image fun x => Ad.four x.1 x.2) ∪
  ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).image fun x => Ad.node x.1 x.2.1 x.2.2) ∪
  ((Finset.range N).image Ad.state) ∪
  ((Finset.range N ×ˢ Finset.range N).image fun x => Ad.cell x.1 x.2) ∪
  ((Finset.range N ×ˢ Finset.range N).image fun x => Ad.try x.1 x.2)

theorem mem_adBox {N : ℕ} {a : Ad} (below : AdBelow N a) : a ∈ adBox N := by
  cases a <;> simp only [AdBelow] at below <;> simp [adBox, below]

/-- All numbers of the address lie below N. -/
def AtBelow (N : ℕ) : At → Prop
  | .anchor secret a | .roots secret a | .sample secret a | .seal secret a | .proof secret _ a => secret < N ∧ AdBelow N a
  | .copy secret copy a => secret < N ∧ copy < N ∧ AdBelow N a
  | .root secret copy => secret < N ∧ copy < N
  | .commitment secret => secret < N

/-- **The addresses below N.** -/
def box (N : ℕ) : Finset At :=
  ((Finset.range N ×ˢ adBox N).image fun x => At.anchor x.1 x.2) ∪
  ((Finset.range N ×ˢ Finset.range N ×ˢ adBox N).image fun x => At.copy x.1 x.2.1 x.2.2) ∪
  ((Finset.range N ×ˢ Finset.range N).image fun x => At.root x.1 x.2) ∪
  ((Finset.range N ×ˢ adBox N).image fun x => At.roots x.1 x.2) ∪
  ((Finset.range N ×ˢ adBox N).image fun x => At.sample x.1 x.2) ∪
  ((Finset.range N ×ˢ adBox N).image fun x => At.seal x.1 x.2) ∪
  ((Finset.range N).image At.commitment) ∪
  ((Finset.range N ×ˢ (Finset.univ : Finset Bool) ×ˢ adBox N).image fun x => At.proof x.1 x.2.1 x.2.2)

theorem mem_box {N : ℕ} {a : At} (below : AtBelow N a) : a ∈ box N := by
  cases a <;> simp only [AtBelow] at below <;> simp [box, below, mem_adBox]

theorem AdBelow.mono {N M : ℕ} (le : N ≤ M) {a : Ad} (below : AdBelow N a) : AdBelow M a := by
  cases a <;> simp only [AdBelow] at below ⊢ <;> omega

theorem AtBelow.mono {N M : ℕ} (le : N ≤ M) {a : At} (below : AtBelow N a) : AtBelow M a := by
  cases a <;> simp only [AtBelow] at below ⊢
  all_goals first | omega | exact ⟨by omega, below.2.mono le⟩ | exact ⟨by omega, by omega, below.2.2.mono le⟩

attribute [irreducible] box adBox

end FlashProve.Compiler.Twin2
