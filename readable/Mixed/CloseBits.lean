-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The terms on b become a claim on the limbs of the bits. -/
import Mixed.Later
import Mixed.Twins.Housed
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {d : Descent.V} {γ : Ghost} {w : All} {r : F}
local notation "c" => cardCount
/-- What the claim on the limbs is worth. -/
theorem bits_worth {θ n q} {W w unit : Values} (bits : q ∈ l.bits) (shape : l.b.shape = [n]) (whole : c ∣ n) (spelled : l.Spelled σ θ)
    (hw : ∀ i, InBox i [n] → w i = W i) (hu : ∀ k < 4, unit [k] = (fraction (2 ^ (64 * k)) (2 ^ 133) : ℤ)) :
    ∑ card ∈ range c, ∑ i ∈ range (n / c), ∑ j ∈ range 1, w [n / c * card + i] * 1 * limbed (some ⟨[4], unit⟩) (θ q.1) q.2 (1 * (n / c * card + i) + j) =
      overAll [n] fun i => W i * σ.val (i.getD 0 0) 0 := by
  obtain ⟨k, rfl⟩ := whole
  obtain e | pos := Nat.eq_zero_or_pos c; · simp [e]
  simp only [Nat.mul_div_cancel_left _ pos, overAll_cons, overAll_nil, sum_range_mul, sum_range_one, one_mul, mul_one, add_zero, List.getD_cons_zero]
  refine sum_congr rfl fun card a => sum_congr rfl fun i b => ?_
  have lt := digits_lt (mem_range.1 a) (mem_range.1 b)
  rw [hw _ (.cons lt .nil), ← spelled q bits _ (by simpa [shape] using lt)]
  unfold limbed; exact congrArg _ (sum_congr rfl fun k m => by rw [← hu k (mem_range.1 m)])
theorem wp_closeBits (fine : γ.Fine w) (keys : l.Keys σ γ.μ w.1.before.u w.2.s) (served : ∀ n, ∀ q ∈ d.commitments n, Serves' (γ.θ n) q γ.μ γ.Ω w.2) :
    wp Housed.closeBits.V (l, d, w) fun _ p => (p.1 = l ∨ l.owed = [] ∧ p.1 = { l with bits := none, sides := [] }) ∧ p.2.1 = d ∧ p.2.2.1 = w.1 ∧
      ∃ γ' taken, γ.Step w (r + taken) γ' p.2.2 r ∧ (l.Spelled σ γ.θ → taken = 0) := by
  have skip : (l = l ∨ l.owed = [] ∧ l = { l with bits := none, sides := [] }) ∧ d = d ∧ w.1 = w.1 ∧ ∃ γ' taken, γ.Step w (r + taken) γ' w r ∧
    (l.Spelled σ γ.θ → taken = 0) := ⟨.inl rfl, rfl, rfl, γ, 0, (add_zero r).symm ▸ .refl fine, fun _ => rfl⟩
  unfold Housed.closeBits.V
  wp_step
  refine wp_elim (fun _ => wp_pure skip) fun q bits => ?_
  refine (Bool.cond_eq_ite ..).symm ▸ wp_ite (fun _ => ?_) fun _ => wp_pure skip
  refine wp_listCases (fun owed => ?_) fun _ _ _ => wp_pure skip
  obtain ⟨n, whole, ⟨-, -, -, shape⟩, boxed⟩ := keys.b (by simp [bits])
  wp_use wp_weightsOn fine.low.o.state.1; rintro W s ⟨shaped, gain, -, terms⟩
  wp_step; refine wp_define fun v vs hv => ?_
  wp_step; refine wp_constants fun unit us hu => ?_
  refine wp_bind (wp_lift (wp_bind (wp_get (wp_elim (fun _ => by wp_step) fun y e => ?_))))
  have S := served _ _ e
  have one taken := fine.gains gain (r + taken)
  refine wp_lift (wp_mono ((one 0).fine.spec (S.take _ _ _ (one 0).later.low.past _ _ _ _ _ rfl rfl) r) ?_)
  rintro _ _ ⟨μ, o, s, rfl, -, two⟩
  refine wp_bind (wp_lift (wp_bind (wp_get (wp_elim (fun _ => by wp_step) fun y' e' => ?_))))
  rw [e, Option.bind_some] at e'; rw [Serves', e'] at S
  refine wp_lift (wp_mono (two.fine.spec (S.close _ _ _ ((one 0).later.trans two.later).low.past) r) ?_)
  rintro _ _ ⟨μ', o', s', rfl, -, three⟩
  simp only [Pi.zero_apply, add_zero] at two three
  have all := ((one _).trans two).trans three
  refine wp_modifyGet ⟨.inr ⟨owed, rfl⟩, rfl, rfl, _, _, ⟨all.later, all.fine, fun k => ⟨add_assoc r _ _ ▸ (all.holds k).1, trivial⟩⟩, fun spelled => ?_⟩
  simp only [shaped, shape, pow_one] at vs hv terms
  simp only [vs, List.prod_singleton, us, pow_one]
  refine add_neg_eq_zero.2 ((bits_worth bits shape whole spelled hv fun k lt => (hu k (by simpa)).trans (by simp)).trans ((terms _).symm.trans ?_))
  exact congrArg _ (funext fun i => ((boxed i).trans (by rw [shape])).symm)
end Readable.Direct
