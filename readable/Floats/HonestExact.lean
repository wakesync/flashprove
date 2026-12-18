-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage with exact constraints, for the honest prover. -/
import Floats.WideHonest
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open List
variable [Setting] [Unclassed] {A : Aim} {a : Spot'} {g : Aside} {lo : ℕ → Prop} {named : List Dy.Atom.V} {s : Floats.V} {d : Descent.V}
/-- **A stage.** -/
theorem Poised.stage (h : Poised A lo named s d a g) {x : Due.V} {after} (fine : x.Fine lo d a.w) (kept : x.Kept lo named a)
    {G : _ → Ledger → Prop} (mono : ∀ b L L', L ≤ L' → G b L → G b L') (step : ∀ b g d₁ d w, a.Far b → Afoot A b g d₁ d w →
      A.Goes after d w fun y d' w' => Afoot A b g d₁ d' w' ∧ G y w'.2) :
    hp A (exactPlain.V x after () []) (s, d, a.w) a.L fun y p L => ∃ ν g', let b : Spot' := ⟨p.2.2, L, ν⟩
      a.Far b ∧ Poised A lo named p.1 p.2.1 b g' ∧ p.2.1.commitments = d.commitments ∧ G y.2.1.1 L ∧
      y.1 = p.2.2.1.copies.filter (·.source.isSome) ∧ ∀ k ∈ y.1, ∀ t ∈ k.source, ∀ u ∈ x.closing, u.id = t.id → u = t ∧ b.Sheer k.whole.id := by
  let _ := A.judge; let _ := A.walk; let _ := checks
  refine hp_mono (Poised.wide (s := s) (g := g) (G := G) (v := 0) (r := 0) (by rwa [add_zero]) { fine with held := rfl } { kept with closing := nofun }
    (fun t m => (kept.closing t m).imp_right .inl) (fine.held ▸ nofun) (h.riders ▸ Ledger.lasting_nil) (fun _ _ _ k => mono _ _ _ k.le) (fun b _ k u => (step b _ _ _ _ k u.2).mono
      fun _ _ _ q => let ⟨ν, e⟩ := Amidst.afoot u.1 q.1; ⟨ν, e.1, e.2, (near_same q.1.near).1, q.2⟩) (does_plain ()) fun _ _ => kept_none rfl nofun fun _ _ => nofun) ?_
  rintro ⟨_, ⟨_, z⟩, _⟩ _ _ ⟨ν, g', _, k, told, u, -⟩
  refine ⟨ν, g', k.far, ?_, k.same, told, k.copies⟩
  convert u using 2; rcases z with _ | z; · simp
  simp [LateSum.V.pending, show z.1.cells = [] from (k.late z rfl).1.1]
end Readable.Direct
