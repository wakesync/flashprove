-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Settings
import Consts.Ten
open KL KL.Dsl KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec KL.Eval.Int Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
namespace Fastest
theorem walked {ls bs n} (h : List.Forall₂ (fun q b => walks q.2 q.1 b) (List.zipIdx ls n) bs) : (ls.zipIdx n).map (fun q => q.1.inLayer q.2) = ls ∧
    (∀ l ∈ (ls.zip ((ls.map reading).map fun l => .list [l.1.written, l.2.written])).zipIdx n, Walk.admit false s!"layer {l.2}" l.1.1 l.1.2 = .ok ()) ∧
    (ls.map reading).map (fun l => Eval.Int.block l.1 l.2) = bs.map (·.bare) := by
  induction ls generalizing bs n with
  | nil => cases h; exact ⟨rfl, List.forall_mem_nil _, rfl⟩
  | cons l ls ih => cases h with | cons a b => have := ih b; exact ⟨congrArg₂ _ a.1 this.1, List.forall_mem_cons.2 ⟨a.2.1, this.2.1⟩, congrArg₂ _ a.2.2 this.2.2⟩
attribute [local irreducible] layers blocks angles
theorem sizes : numbers.base = 500000 ∧ numbers.amplitude = 2048 ∧ numbers.rows = 8192 := by kern
theorem settings_eq : numbers.settings Z.dims = Z.bare := by
  unfold Numbers.settings Numbers.turns; rw [sizes.1, sizes.2.1, sizes.2.2, show numbers.layers = layers.map reading from rfl, (walked each.2.2.2).2.2, show numbers.longer = longer by swift]
  unfold Settings.bare; rw [show Z.layers = blocks.toArray from rfl, List.map_toArray]; kern
theorem walk {spec : Dsl.Spec} (one : spec.families = [model]) (form : spec.folded ∧ spec.requires = []) : spec.walk = .ok (.ten Z.bare) := have w := walked each.2.2.2
  walk_of (m := model) (x := numbers) one ⟨rfl, form.1, form.2 ▸ rfl, by clear * -; kern⟩ (numbers_of (ls := layers) (n := 48) (by kern) (by kern) w.1 ⟨rfl, rfl⟩ rfl ends w.2.1 rules) (by kern) settings_eq
    (by unfold Numbers.rounded; rw [sizes.1, sizes.2.1, sizes.2.2]; exact decide_eq_true ⟨turns.near, turns.first, turns.size⟩)
/-- The settings can be computed from the walk. -/
theorem dressed : dress Z.bare widths = Z := by unfold dress Settings.bare; rw [show Z.layers = blocks.toArray from rfl, List.map_toArray]; kern
end Fastest
