-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test that words are bits (Protocol/Stage). -/
import Direct.Twins.Stage
import Direct.Move
import Direct.Batching
import Direct.StageWeighMath
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {w : Words}
local notation "c" => cardCount
/-- The words under a weight for each of card, row, place in the row and word. -/
def weighWords (w : Words) (a : List ArrV) (x : Values) : F := ∑ j ∈ range w.width, a[3]! [j] * ∑ i ∈ range w.run, a[2]! [i] *
  ∑ row ∈ range w.rows, a[1]! [row] * ∑ card ∈ range c, a[0]! [card] * x [card, w.run * row + i, j]
theorem weighWords_eq (a : List ArrV) (x : Values) : weighWords w a x = ∑ card ∈ range c, ∑ row ∈ range w.rows, ∑ i ∈ range w.run,
    ∑ j ∈ range w.width, a[0]! [card] * a[1]! [row] * a[2]! [i] * a[3]! [j] * x [card, w.run * row + i, j] := by
  simp only [weighWords, mul_sum]
  rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm, sum_comm,
    sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem weighWords_claim (a : List ArrV) (x : Values) (coef : F) : ∑ card ∈ range c, ∑ p ∈ range (w.rows * w.run), ∑ j ∈ range w.width,
    (∑ row ∈ range w.rows, ∑ i ∈ range w.run, (if p = w.run * row + i then (1 : F) else 0) * coef * a[1]! [row] * a[2]! [i]) *
      a[0]! [card] * a[3]! [j] * x [card, p, j] = coef * weighWords w a x := by
  simp only [weighWords_eq, sum_pieces w.rows, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun row hr => sum_congr rfl fun i hi => sum_congr rfl fun _ _ => ?_
  have same {a d} (y : d ∈ range w.run) : w.run * row + i = w.run * a + d ↔ row = a ∧ i = d := digit_eq (mem_range.1 hi) (mem_range.1 y)
  simp +contextual only [same]
  simp only [ite_and, ite_mul, zero_mul, one_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, hr, hi, if_true]; ring
def squares (w : Words) (a : List ArrV) : Summand.V :=
  { dims := stacked [c, w.rows, w.run, w.width], known := (a.map (·.entry)).mapIdx fun i w => ([i], w), unknown := [([0, 1, 2, 3], 2)]
    kept := false, lanes := none, byCard := true }
def byRow (w : Words) (x : Values) (l : List ℕ) : F := x [l[0]!, w.run * l[1]! + l[2]!, l[3]!]
theorem squares_value (a b d e : ArrV) (x : Values) : (squares w [a, b, d, e]).value (fun _ => byRow w x) = weighWords w [a, b, d, e] (x * x) := by
  simp [Summand.V.value, squares, stacked, overAll, weighWords_eq, byRow, sq, mul_assoc]
theorem squares_owed (a) (x : Values) (r : Reduced.V) : r.owed (squares w a) (fun _ => byRow w x) = Reduced.coef.V r 0 * weighWords w r.weights x := by
  simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, squares, stacked, overAll, weighWords_eq, byRow, Reduced.eq.V, mul_assoc, mul_comm (x _)]
theorem weighWords_sub (a) (x y : Values) : weighWords w a (x - y) = weighWords w a x - weighWords w a y := by
  simp only [weighWords_eq, Pi.sub_apply, mul_sub, sum_sub_distrib]
def _root_.Readable.Words.Bits (w : Words) (x : Values) : Prop := ∀ card < c, ∀ p < w.rows * w.run, ∀ j < w.width, Bit (x [card, p, j])
theorem bits_iff {x : Values} : w.Bits x ↔ ∀ card < c, ∀ row < w.rows, ∀ i < w.run, ∀ j < w.width, (x * x - x) [card, w.run * row + i, j] = 0 := by
  have e (y : F) : y * y - y = 0 ↔ Bit y := by rw [← mul_sub_one, mul_eq_zero, sub_eq_zero]; rfl
  refine ⟨fun h _ a _ b _ d _ g => (e _).2 (h _ a _ (by nlinarith) _ g), fun h _ a p b _ g => ?_⟩
  have := h _ a _ (Nat.div_lt_of_lt_mul (mul_comm w.rows _ ▸ b)) _ (Nat.mod_lt p (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt b))) _ g
  rw [Nat.div_add_mod] at this; exact (e _).1 this
theorem _root_.Readable.Words.Bits.weigh {x} (h : w.Bits x) (a) : weighWords w a (x * x - x) = 0 := by
  rw [weighWords_eq]
  exact sum_eq_zero fun _ a => sum_eq_zero fun _ b => sum_eq_zero fun _ d => sum_eq_zero fun _ e => by
    rw [bits_iff.1 h _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d) _ (mem_range.1 e), mul_zero]

theorem spec_closeAsBits (fixed : s.Fixed w.key) : Spec (Words.closeAsBits.V w) μ o s 0 0 (fun _ _ _ _ => True) fun _ _ => w.Bits (μ w.key) := by
  intro r fine
  let x := μ w.key; let E := x * x - x; let t := s.worth μ + o.worth μ + r
  unfold Words.closeAsBits.V coinsByCard.V
  refine wp_bind (wp_lift (wp_pure (wp_bind (wp_lift (wp_bind (wp_pure (wp_coinArray (fun _ => 0)
    (fun (q : Fin w.rows × Fin w.run × Fin w.width) card => E [card, w.run * q.1 + q.2.1, q.2.2]) fun a _ _ ha la => ?_)))))))
  refine wp_bind (wp_lift (wp_coinArray (fun _ => t) (fun (q : Fin w.run × Fin w.width) row =>
    ∑ card ∈ range c, a [card] * E [card, w.run * row + q.1, q.2]) fun b _ _ _ lb => ?_))
  refine wp_bind (wp_lift (wp_eqCoins (fun _ => t) (fun (j : Fin w.width) i => ∑ row ∈ range w.rows, b [row] *
    ∑ card ∈ range c, a [card] * E [card, w.run * row + i, j]) fun d _ _ _ _ ld => ?_))
  refine wp_bind (wp_lift (wp_eqCoins (fun _ : Unit => t) (fun _ j => ∑ i ∈ range w.run, d [i] * ∑ row ∈ range w.rows, b [row] *
    ∑ card ∈ range c, a [card] * E [card, w.run * row + i, j]) fun e _ u v he le => ?_))
  have luck (z : t + weighWords w [a, b, d, e] E = 0) : w.Bits x := bits_iff.2 fun card hc row hr i hi j hj =>
    (la (fun q => (zero_add _).trans ((lb (fun q => ld (fun j => le (fun _ => z) () j j.2) q.2 q.1 q.1.2) q.2).2 q.1 q.1.2))
      (⟨row, hr⟩, ⟨i, hi⟩, ⟨j, hj⟩)).2 card hc
  obtain ⟨fine', later⟩ := fine_gains fine ((Gains.refl fine.state.1).to_at u v)
  refine wp_bind (wp_lift (wp_ghost ?_))
  refine wp_then (spec_move (ss := [squares w [a, b, d, e]]) (fun _ _ => byRow w x)
    (r - weighWords w [a, b, d, e] x) fine') ?_
  rintro out ⟨o₁, s₁⟩ ⟨μ₁, l₁, f₁, ⟨-, -, moved⟩, h₁⟩
  refine wp_listCases (fun _ => wp_lift wp_fail) fun y _ e₁ => wp_listCases (fun e₂ => ?_) fun _ _ _ => wp_lift wp_fail
  subst e₂
  have left := moved.left; rw [e₁, List.forall₂_cons] at left
  have shape (i : ℕ) (lt : i < 4) : y.weights[i]!.shape = [(squares w [a, b, d, e]).dims[i]!.size] := by
    rw [← placed_size lt]; exact (left.1.1.weights i lt).1
  have kept : μ₁ w.key = x := (l₁.keeps _ fixed).2
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  refine wp_then (spec_claimWords (by simp) (by simpa using ha) (by simp [he]) (r + Reduced.coef.V y 0 * weighWords w y.weights x) f₁) ?_
  rintro _ ⟨o₂, s₂⟩ ⟨_, l₂, f₂, ⟨rfl, -⟩, h₂⟩
  refine wp_then (spec_claimWords (by simp) (by rintro _ ⟨⟩; exact shape 0 (by omega)) (by rw [shape 3 (by omega)]; rfl) r f₂) ?_
  rintro _ ⟨o₃, s₃⟩ ⟨_, l₃, f₃, ⟨rfl, -⟩, h₃⟩
  refine wp_mono (spec_closeWords r f₃) ?_
  rintro _ ⟨o₄, s₄⟩ ⟨_, l₄, f₄, ⟨rfl, -⟩, h₄⟩
  refine ⟨_, later_trans later (later_trans l₁ (later_trans l₂ (later_trans l₃ l₄))), f₄, trivial, fun z => ?_⟩
  simp only [List.length_singleton, Nat.sub_self, List.take_zero, List.nil_append, onFirst, onNone, Option.elim, kept, Pi.zero_apply, add_zero,
    show ∀ n : ℕ, [n].getLast! = n from fun _ => rfl, weighWords_claim] at h₂ h₃ h₄ z ⊢
  simp only [valueAll, owedAll, List.length_singleton, range_one, sum_singleton, e₁, List.getElem!_cons_zero, squares_value, squares_owed] at h₁
  obtain ⟨⟨z, owes⟩, -⟩ := h₁ (by convert (h₂ (h₃ (h₄ z).1).1).1 using 1; ring)
  replace z : t + weighWords w [a, b, d, e] E = 0 := by rw [weighWords_sub, ← z]; simp only [State.worth_at, t]; ring
  have bits := luck z
  rw [bits.weigh, add_zero] at z
  exact ⟨⟨z, ⟨owes.1, owes.2, owes.3⟩⟩, bits⟩
end Readable.Direct
