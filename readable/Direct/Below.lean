-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The layers I and B, as the stages see them. -/
import Direct.FingerprintFacts
import Direct.IndexLayer
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
variable [Setting]
namespace Stand
def IFine (i : IndexState.V) (_ : Meanings) (o : Oracles.V) (s : State) : Prop := i.Fine s ∧ i.Laid o
def Iowed (i : IndexState.V) (μ : Meanings) : F := i.owed μ
def IDebts (i : IndexState.V) (μ : Meanings) : Prop := i.Debts μ
def BFine (b : Binary.V) (Ω : Hashes) (_ : Meanings) (s : State) : Prop := b.Fine Ω s
def BDebts (b : Binary.V) (Ω : Hashes) (μ : Meanings) : Prop := b.Debts μ Ω
/-- The polynomials are drawn for the tables θ, and the fingerprint's tests will give P. -/
def WillShow (f : Option Fingerprint.V) (θ : Tabs F) (Ω : Hashes) (b : Binary.V) (P : Prop) : Prop := (∀ g ∈ f, g.Drawn Ω (g.shown θ) b False ∧ g.Roomy ∧ g.Codes θ (g.shown θ)) ∧
  ((∀ g ∈ f, (∀ t ∈ g.slabs, t.Bits cardCount (g.shown θ)) → ∀ t ∈ g.tables, t.Agrees Ω (g.shown θ)) → P)
end Stand
open Stand
variable {μ μ' : Meanings} {o o' : Oracles.V} {s s' : State} {i : IndexState.V} {b b' : Binary.V} {Ω Ω' : Hashes}
theorem Hashes.bits_congr {h} (e : Ω' h = Ω h) : Ω'.bits h = Ω.bits h := by rw [Hashes.bits, e, Hashes.bits]
theorem Stand.WillShow.later {f θ P} (h : WillShow f θ Ω b P) (l : b.Later Ω b' Ω') : WillShow f θ Ω' b' P :=
  ⟨fun g m => (h.1 g m).imp_left (·.later l), fun a => h.2 fun g m bits t u => by
    have := a g m bits t u; unfold Printed.V.Agrees at *; rwa [(h.1 g m).1.1.target l t u] at this⟩
theorem Stand.WillShow.mono {f θ P P'} (h : WillShow f θ Ω b P) (g : P → P') : WillShow f θ Ω b P' := h.imp_right (g ∘ ·)
theorem index_stable (h : IFine i μ o s) (k : Keeps μ s μ' s')
    (stack : o'.stack.map (fun z => (z.oracle, z.width, z.limbs)) = o.stack.map fun z => (z.oracle, z.width, z.limbs)) :
    IFine i μ' o' s' ∧ Iowed i μ' = Iowed i μ ∧ (IDebts i μ' ↔ IDebts i μ) ∧ ∀ q ∈ i.signs, s.Fixed q.2.key :=
  let ⟨a, _, d, e⟩ := IndexState.V.stable h.1 fun key _ => k key; ⟨⟨a, h.2.later stack⟩, d, e, fun q m => (h.1.signs q m).2.1⟩
theorem binary_stable (h : BFine b Ω μ s) (k : Keeps μ s μ' s') (count : s.count ≤ s'.count) :
    BFine b Ω μ' s' ∧ (BDebts b Ω μ' ↔ BDebts b Ω μ) := Binary.V.stable h fun key _ => k key
theorem binary_start {n} : BFine ⟨[], [], #[], [], [], [], [], [], [], n⟩ Ω μ s := ⟨⟨nofun, nofun, nofun, nofun, .nil⟩, nofun, nofun⟩
theorem binary_empty (h : Binary.empty.V b) : BDebts b Ω μ := .of_empty h
end Readable.Direct
