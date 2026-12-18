-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The oracle of the bits closes, for the honest prover. -/
import Mixed.HonestLater
import Mixed.Twins.Housed
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Stand
variable [Setting] [Unclassed] {A : Aim} {a : Spot'} {g : Aside} {σ : Hid → Sides} {l : Lodging.V} {d : Descent.V} {r : Hid → F}
local notation "c" => cardCount
theorem hp_closeBits (st : a.Stands g r) (k : a.Keyed σ l) (supplied : ∀ q ∈ l.bits, ∀ y ∈ d.commitments[q.1]?,
    Supplies' A (a.θ · q.1) y a) (pos : 0 < c) : hp A Housed.closeBits.V (l, d, a.w) a.L fun _ p L =>
    (p.1 = l ∨ p.1 = { l with bits := none, sides := [] } ∧ l.owed = []) ∧ p.2.1 = d ∧ ∃ o s, p.2.2 = (a.below o s L).w ∧ a.Till g (a.below o s L) g r := by
  let _ := A.judge
  obtain ⟨⟨S, B, q, i, o, s⟩, L, ν⟩ := a; obtain ⟨_, _, fine⟩ := st.1.sure.shape
  unfold Housed.closeBits.V; hp_step
  rcases bits : l.bits with _ | ⟨oracle, part⟩; · exact hp_pure ⟨.inl rfl, rfl, _, _, rfl, st.till⟩
  rcases waits : l.waits; · exact hp_pure ⟨.inl rfl, rfl, _, _, rfl, st.till⟩
  rcases owed : l.owed with _ | _; swap; · exact hp_pure ⟨.inl rfl, rfl, _, _, rfl, st.till⟩
  dsimp only [Option.elim, cond]
  hp_sure wp_weightsOn fine.state.1; rintro W s₁ ⟨shape, gain, -, dot⟩
  hp_step; rename_i w ws hw
  refine hp_wp (wp_constants fun y _ hy => ?_)
  let z h : F := overAll l.b.shape fun j => W j * (σ h).val (j.getD 0 0) 0
  have t₁ := st.gains (r' := fun h => r h + z h) gain (fun _ _ _ => rfl) fun h D μ _ m _ => by
    obtain ⟨n, -, -, box⟩ := (k.keys h D μ m).b (by simp [bits])
    simp only [pow_one, box _, z, ← dot]; ring
  unfold claimRows.V closeRows.V; hp_step
  rcases e : d.commitments[oracle]? with _ | x; · dsimp only [Option.elim]; hp_step
  dsimp only [Option.elim]; hp_step
  refine ((supplied _ bits _ e).take _ _ _ t₁.1.since part _ _ _ 1 rfl rfl).use t₁.2.1.sure fun _ o₂ s₂ L₂ went _ => ?_
  have t₂ := t₁.trans (t₁.2.went (r' := r) went (fun _ _ _ => rfl) fun h D μ _ m v => by
    obtain ⟨_, ⟨n, rfl⟩, ⟨-, -, -, sh⟩, -⟩ := (k.keys h D μ (t₁.1.means m)).b (by simp [bits])
    have spelled := k.spelled h (t₁.1.grown.le.path m.1.path) _ bits
    have size : w.shape.prod / Setting.parameters.cards = n := by rw [ws, shape, sh]; exact (congrArg (· / c) (mul_one _)).trans (Nat.mul_div_cancel_left _ pos)
    rw [size, show (0 : Unit → Hid → Meanings → F) _ h μ = 0 from rfl, add_zero]
    simp only [z, sh, overAll_cons, overAll_nil, sum_range_one, onFirst_cons, onNone_nil, one_mul, mul_one, add_zero, List.getD_cons_zero]
    rw [sum_digits]
    refine congrArg _ (sum_congr rfl fun card hc => sum_congr rfl fun j hj => ?_)
    have lt := (digits_lt (mem_range.1 hc) (mem_range.1 hj))
    rw [hw _ (by rw [shape, sh]; exact .cons lt .nil), ← spelled _ (by simpa [sh] using lt)]
    rw [limbed, Option.elim_some]; refine congrArg _ (sum_congr rfl fun k u => ?_)
    rw [hy k (by simpa using u)]; simp)
  hp_step; rw [e, Option.bind_some]; have S := supplied _ bits _ e
  rcases u : Registered.kept.V x with _ | x <;> rw [Supplies', u] at S <;> dsimp only [Option.elim]; · hp_step
  repeat refine hp_lift ?_
  refine (S.close _ _ _ t₂.1.since).use t₂.2.1.sure fun _ o₃ s₃ L₃ went _ => ?_
  hp_step
  exact ⟨.inr ⟨by rw [owed, waits], rfl⟩, rfl, _, _, rfl, t₂.trans (t₂.2.went went (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)⟩
end Readable.Direct
