-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tenants' masked weights on u and its squares, and the step from s to the bits. -/
import Mixed.Later
import Mixed.Twins.Housed
import Direct.HonestMove
import Direct.StageRingEnd
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
variable [Setting] [Unclassed] {u : SecretV} {left : List Reduced.V} {y : Values} {p : ℕ}
local notation "c" => cardCount
theorem linear_box {φ : Values → F} (lin : IsLinearMap F φ) {n} (reach : ∀ y z : Values, (∀ card < c, ∀ i < n, y [card, i] = z [card, i]) → φ y = φ z) (y : Values) :
    ∑ card ∈ range c, ∑ i ∈ range n, y [card, i] * φ (V.sameAll [card, i]) = φ y := by
  have : lin.mk' φ (∑ card ∈ range c, ∑ i ∈ range n, y [card, i] • V.sameAll [card, i]) = ∑ card ∈ range c, ∑ i ∈ range n, y [card, i] * φ (V.sameAll [card, i]) := by
    simp only [map_sum, map_smul, IsLinearMap.mk'_apply, smul_eq_mul]
  exact this.symm.trans (reach _ _ fun card a i b => by simp [V.sameAll, ite_and, a, b])
def spans (q : Reduced.V) : ℕ := Arr.size.V q.weights[1]! * Arr.size.V q.weights[2]!
theorem net_at (q : Reduced.V) {φ : Values → F} (lin : IsLinearMap F φ)
    (reach : ∀ y z : Values, (∀ card < c, ∀ i < spans q, y [card, i] = z [card, i]) → φ y = φ z) : ∃ z, pointOn.V u q = u.entry z ∧ ∀ (a : F) (y : Values),
    let n := Arr.size.V q.weights[2]!
    ∑ card ∈ range c, ∑ row ∈ range (Arr.size.V q.weights[1]!), ∑ i ∈ range n, (Reduced.coef.V q 1 * Reduced.eq.V q 0 card * Reduced.eq.V q 1 row *
      Reduced.eq.V q 2 i - y [card, n * row + i]) * (a * φ (V.sameAll [card, n * row + i])) = a * (φ z - φ y) := by
  refine ⟨_, rfl, fun a y => ?_⟩
  rw [← lin.map_sub, ← linear_box lin reach, mul_sum]
  refine sum_congr rfl fun card _ => ?_
  rw [spans, sum_pieces, mul_sum]
  refine sum_congr rfl fun row k => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i m => ?_
  rw [Pi.sub_apply, sum_eq_single_of_mem row k fun j _ ne => sum_eq_zero fun x v => ?_, sum_eq_single_of_mem i m fun x v ne => ?_]
  · simp; ring
  all_goals rw [if_neg fun e => ?_]; · simp
  all_goals have := (digit_eq (mem_range.1 v) (mem_range.1 m)).1 e; omega
/-- The form is linear, and reads u's places and the squares under upTo. -/
def _root_.Readable.Veiled.V.Reads (v : Veiled.V) (u : SecretV) : Prop := (IsLinearMap F fun p : Values × Values => v.form (u.entry p.1) (u.entry p.2)) ∧
  ∀ y y' z z' : Values, (∀ card < c, ∀ i < v.upTo, y [card, i] = y' [card, i]) → (∀ card < c, ∀ i < u.shape.tail.prod, z [card, i] = z' [card, i]) →
    v.form (u.entry y) (u.entry z) = v.form (u.entry y') (u.entry z')
def veilOn (u : SecretV) (vs : List Veiled.V) (a : Veiled.V → F) (n : ℕ) : Values := fun i =>
  (vs.map fun v => a v * if n = 0 then v.form (u.entry 0) (u.entry (V.sameAll i)) else v.form (u.entry (V.sameAll i)) (u.entry 0)).sum
/-- **What the tenants' weights leave.** -/
theorem net_veiled {vs : List Veiled.V} (a : Veiled.V → F) (H : ℕ → Values) (room : u.shape.tail.prod ≤ spans left[0]!)
    (h : ∀ v ∈ vs, v.Reads u ∧ p = 2 ∧ 1 < left.length ∧ v.upTo ≤ spans left[1]!) :
    hiddenNet (fun n i => H n i + veilOn u vs a n i) y p left = hiddenNet H y p left +
      (vs.map fun v => a v * (v.form (pointOn.V u left[1]!) (pointOn.V u left[0]!) - v.form (u.entry (y · ^ 2)) (u.entry (y · ^ 1)))).sum := by
  induction vs generalizing H with
  | nil => simp [veilOn]
  | cons v vs ih =>
    obtain ⟨⟨⟨lin, reach⟩, rfl, long, le⟩, h⟩ := List.forall_mem_cons.1 h
    replace ih H := ih H h
    simp only [veilOn, List.map_cons, List.sum_cons, ← add_assoc] at ih ⊢
    rw [ih]; congr 1
    obtain ⟨z₀, e₀, n₀⟩ := net_at (u := u) left[0]! (φ := fun z => v.form (u.entry 0) (u.entry z))
      ⟨fun a b => by simpa using lin.1 (0, a) (0, b), fun k a => by simpa using lin.2 k (0, a)⟩ fun _ _ e => reach _ _ _ _ (fun _ _ _ _ => rfl) fun k a i b => e k a i (by omega)
    obtain ⟨z₁, e₁, n₁⟩ := net_at (u := u) left[1]! (φ := fun z => v.form (u.entry z) (u.entry 0))
      ⟨fun a b => by simpa using lin.1 (a, 0) (b, 0), fun k a => by simpa using lin.2 k (a, 0)⟩ fun _ _ e => reach _ _ _ _ (fun k a i b => e k a i (by omega)) fun _ _ _ _ => rfl
    have split a b : v.form (u.entry a) (u.entry b) = v.form (u.entry a) (u.entry 0) + v.form (u.entry 0) (u.entry b) := by simpa using lin.1 (a, 0) (0, b)
    rw [e₀, e₁, split z₁, split (y · ^ 2)]
    simp only [hiddenNet, show min 2 left.length = 2 by omega, sum_range_succ, sum_range_zero, mul_add, sum_add_distrib, if_true, one_ne_zero, if_false] at n₀ n₁ ⊢
    linear_combination n₀ (a v) (y · ^ 1) + n₁ (a v) (y · ^ 2)
theorem HandedFor.room {z} (h : HandedFor z (some u) left) (pos : 0 < z.maskedWeights) : u.shape.tail.prod ≤ spans left[0]! := by
  obtain ⟨ne, -, a, b, -⟩ := h.point pos
  obtain ⟨⟨_, ⟨⟩, -, room⟩, -⟩ := h
  obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  simpa [spans, Arr.size.V, show r.weights[1]! = (r :: l).head!.weights[1]! from rfl, show r.weights[2]! = (r :: l).head!.weights[2]! from rfl, a, b,
    -List.getElem!_eq_getElem?_getD] using room

/-! ## From s to b -/
variable {σ : Sides} {bits : List ℕ} {w : LeafV} {n first : ℕ}
theorem val_one (j) : σ.val j 1 = 1 - σ.val j 0 := by unfold Sides.val Sides.at; cases σ j <;> simp
theorem settle_value (shape : w.shape = [n, 2]) (Y : ℕ → ℕ → Values) :
    valueAll [plain w.toArrV] Y = ∑ i ∈ range n, ∑ side ∈ range 2, w [i, side] * Y 0 0 [i, side] := by
  simp [valueAll, Summand.V.value, plain, Summand.dense.V, stacked, shape, overAll, List.range_succ]
theorem settle_owed (shape : w.shape = [n, 2]) (Y : ℕ → ℕ → Values) (r : Reduced.V) : owedAll [plain w.toArrV] Y [r] =
    ∑ i ∈ range n, ∑ side ∈ range 2, Reduced.coef.V r 0 * Reduced.eq.V r 0 i * Reduced.eq.V r 1 side * Y 0 0 [i, side] := by
  simp [owedAll, Reduced.V.owed, Summand.V.under, Summand.V.sizes, plain, Summand.dense.V, stacked, shape, overAll, List.range_succ, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
abbrev onSides (σ : Sides) (first : ℕ) (_ _ : ℕ) : Values := fun i => σ.val (first + i.getD 0 0) (i.getD 1 0)
variable {x b : SecretV} {s : State} {o : Oracles.V} {μ : Meanings} {L : Ledger} {A : Aim}
/-- What settle asks of s and b. -/
def SettlesBits (σ : Sides) (x b : SecretV) (bits : List ℕ) (μ : Meanings) : Prop :=
  (Boxed μ x fun i => if bits.min?.get! ≤ i.getD 0 0 then σ.val (i.getD 0 0) (i.getD 1 0) else 0) ∧ Boxed μ b fun i => σ.val (i.getD 0 0) 0
theorem least_of (ne : bits ≠ []) : bits.min?.get! ≤ largest bits := by
  cases e : bits.min? with
  | none => exact absurd (List.min?_eq_none_iff.1 e) ne
  | some m => exact Ring.le_largest (List.min?_mem e)
variable (ne : bits ≠ []) (shape : x.shape = [largest bits + 1, 2]) (own : b.entry = id ∧ ∃ n, b.shape = [n])
include shape ne in
theorem settle_taken {W : ArrV} {t : Values → F} (e : ∀ y : Values, t (fun l => if List.Forall₂ (· < ·) l x.shape then y l else 0) = overAll x.shape fun l => W l * y l)
    (size : w.shape = [largest bits + 1 - bits.min?.get!, 2]) (is : ∀ i < largest bits + 1 - bits.min?.get!, ∀ j < 2, w [i, j] = W [bits.min?.get! + i, j])
    (h : SettlesBits σ x b bits μ) : t (μ x.key · ^ 1) = valueAll [plain w.toArrV] (onSides σ bits.min?.get!) := by
  simp only [pow_one, h.1 _]
  rw [e, settle_value size, shape]
  have := least_of ne; generalize bits.min?.get! = first at *
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le (show first ≤ largest bits + 1 by omega)
  simp only [overAll, e, Nat.add_sub_cancel_left, sum_range_add] at is ⊢
  rw [sum_eq_zero fun i m => by simp [(mem_range.1 m).not_ge], zero_add]
  exact sum_congr rfl fun i m => sum_congr rfl fun j k => by simp [is i (mem_range.1 m) j (mem_range.1 k), onSides]
include own in
theorem wp_settled [Judge] (fine : s.Fine) (size : w.shape = [n, 2]) (room : first + n ≤ b.shape.prod) (r : Reduced.V) :
    wp (StateT.lift (V.claim b (fun b => ∑ i ∈ range n, Reduced.coef.V r 0 * Reduced.eq.V r 0 i * (Reduced.eq.V r 1 0 - Reduced.eq.V r 1 1) * b [first + i]) 1) >>= fun _ =>
      StateT.lift (V.addKnown (∑ i ∈ range n, Reduced.coef.V r 0 * Reduced.eq.V r 0 i * Reduced.eq.V r 1 1))) (o, s) fun _ p => ∃ s' δ, p = (o, s') ∧ Gains s s' δ ∧
      ∀ σ x bits μ, SettlesBits σ x b bits μ → δ μ = owedAll [plain w.toArrV] (onSides σ first) [r] := by
  obtain ⟨entry, m, shape⟩ := own
  refine wp_bind (wp_lift (wp_mono (wp_claim fine (by rw [entry]; dsimp only [id]; linear)) fun _ _ g => wp_lift (wp_mono (wp_addKnown g.1.fine) fun _ _ g' =>
    ⟨_, _, rfl, g.1.trans g', fun σ x bits μ h => ?_⟩)))
  rw [settle_owed size, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i k => ?_
  have : first + i < m := by have := mem_range.1 k; simp [shape] at room; omega
  simp [SecretV.at, entry, h.2 _, shape, this, sum_range_succ, onSides, val_one]; ring
include ne shape own
theorem spec_settle (fixed : s.Fixed x.key ∧ s.Fixed b.key) (h : SettlesBits σ x b bits μ) : Spec (settle.V x b bits) μ o s 0 0 fun _ _ _ _ => True := fun r fine => by
  refine wp_bind (wp_lift (wp_mono (wp_weightsOn fine.state.1) fun W s₁ ⟨_, g, _, e⟩ => wp_bind (wp_lift (wp_require fun room => wp_bind (wp_lift (wp_define
    fun w size is => wp_bind ((spec_move (onSides σ bits.min?.get!)).use r (fine_gains fine g).1 fun out μ' o' s₂ l f _ back =>
      wp_listCases (fun _ => wp_lift wp_fail) fun q _ u => wp_listCases (fun u' => ?_) fun _ _ _ => wp_lift wp_fail)))))))
  refine wp_mono (wp_settled own f.state.1 size (of_decide_eq_true room) q) ?_
  rintro _ _ ⟨s₃, δ, rfl, g', owed⟩
  have l₁ := later_trans (fine_gains fine g).2 l
  have h' : SettlesBits σ x b bits μ' := ⟨fun i => (l₁.keeps _ fixed.1).2 ▸ h.1 i, fun i => (l₁.keeps _ fixed.2).2 ▸ h.2 i⟩
  refine ⟨μ', later_trans l₁ (fine_gains f g').2, (fine_gains f g').1, trivial, fun k => ⟨?_, trivial⟩⟩
  have := (holds_gains fine g).1 (back (by rw [u, u']; exact owed σ x bits μ' h' ▸ (holds_gains f g').1 (by simpa using k))).1
  rw [settle_taken ne shape e size (fun i a j b => is _ (.cons a (.cons b .nil))) h] at this
  exact (add_zero r).symm ▸ add_neg_cancel_right r _ ▸ this
theorem hp_settleBits {τ : Hid → Sides} (sure : o.Sure s L) (ops : ∀ h, (L.mind.operand · · h) = onSides (τ h) bits.min?.get!) (known : L.Settled τ) :
    hp A (settle.V x b bits) (o, s) L fun _ p L' => p.1.Sure p.2 L' ∧ o.After s L p.1 p.2 L' ∧ o.Frame L p.1 p.2 L' ∧
      ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → SettlesBits (τ h) x b bits μ → ∀ r, o.Holds μ s r → p.1.Holds μ p.2 r := by
  let _ := A.judge
  obtain ⟨_, _, fine⟩ := sure.shape
  unfold settle.V; hp_sure wp_weightsOn fine.state.1
  rintro W s₁ ⟨_, g, _, e⟩
  obtain ⟨sure₁, a₁, f₁, -⟩ := sure_gains sure g
  refine hp_bind (hp_lift (hp_wp (wp_require fun room => hp_bind (hp_lift (hp_wp (wp_define fun w size is => hp_bind ((serves_move fun h h' e n _ i _ l _ => ?_).use sure₁
    fun out o' s₂ L₂ went _ => hp_listCases (fun _ => by hp_step) fun q _ u => hp_listCases (fun u' => ?_) fun _ _ _ => by hp_step)))))))
  · rw [congrFun₂ (ops h), congrFun₂ (ops h'), known h h' e]
  obtain ⟨_, _, f⟩ := went.sure.shape
  refine hp_of (wp_settled own f.state.1 size (of_decide_eq_true room) q) ?_
  rintro _ _ ⟨s₃, δ, rfl, g', owed⟩
  obtain ⟨sure₃, a₃, f₃, -⟩ := sure_gains went.sure g'
  refine ⟨sure₃, after_trans (after_trans a₁ went.after) a₃, frame_trans (after_trans a₁ went.after) a₃ (frame_trans a₁ went.after f₁ went.frame) f₃,
    fun h D μ m v k r holds => (holds_gains (went.sure.fine _ _ _ m).1 g').2 ?_⟩
  have := went.holds h D μ m v r ((holds_gains (sure.fine _ _ _ (went.after.allows _ _ _ m).1).1 g).2 (by
    rw [settle_taken ne shape e size (fun i a j b => is _ (.cons a (.cons b .nil))) k, ops]; exact (add_neg_cancel_right r _).symm ▸ holds))
  rw [u, u', ops] at this; exact owed _ x bits μ k ▸ this
end Readable.Direct
