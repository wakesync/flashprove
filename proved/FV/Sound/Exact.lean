-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Exact.lean is sound. -/
import FV.Lower.Exact
import FV.Sound.Terms
namespace FV.Low
open KL (Var Term Head Env sumOver prodF sumT clip ints In flat volume)
open HashCore.F128 (p128)
open Op.View (integer)
variable {ν : Values} {k : Known} {σ : KL.Leaves Z} {ρ : KL.Coins Z}

namespace Exact

/-- The rational and the element are one integer, of at most this size. -/
def Small (q : ℚ) (a : Z) (b : ℕ) : Prop := ∃ n : ℤ, q = n ∧ a = n ∧ n.natAbs ≤ b

section
variable {q r : ℚ} {a c : Z} {b d : ℕ}
theorem Small.zero : Small 0 0 b := ⟨0, by simp⟩
theorem Small.one : Small 1 1 1 := ⟨1, by simp⟩
theorem Small.add : Small q a b → Small r c d → Small (q + r) (a + c) (b + d) := by
  rintro ⟨n, rfl, rfl, h⟩ ⟨m, rfl, rfl, g⟩; exact ⟨n + m, by simp, by simp, by omega⟩
theorem Small.mul : Small q a b → Small r c d → Small (q * r) (a * c) (b * d) := by
  rintro ⟨n, rfl, rfl, h⟩ ⟨m, rfl, rfl, g⟩; exact ⟨n * m, by simp, by simp, Int.natAbs_mul n m ▸ Nat.mul_le_mul h g⟩
theorem Small.eq (h : Small q a b) (fits : b ≤ half) : q = a.valMinAbs := by
  obtain ⟨n, rfl, rfl, h⟩ := h
  have := HashCore.F128.p128_eq
  rw [(ZMod.valMinAbs_spec _ n).2 ⟨rfl, by unfold half at fits; constructor <;> omega⟩]
end

theorem Small.sumOver {f : Env → ℚ} {g : Env → Z} {b} (h : ∀ e, Small (f e) (g e) b) : ∀ vs e, Small (sumOver vs f e) (sumOver vs g e) (vol vs * b)
  | [], e => by simpa [vol, volume, KL.tops] using h e
  | v :: vs, e => by
    rw [KL.sumOver_cons, KL.sumOver_cons, show vol (v :: vs) = (v.top + 1) * vol vs from rfl, mul_assoc]
    induction v.top + 1 with
    | zero => exact .zero
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_one_mul]; exact ih.add (Small.sumOver h vs _)

theorem le_half (a : Z) : a.valMinAbs.natAbs ≤ half := (ZMod.natAbs_valMinAbs_le a).trans (by have := HashCore.F128.p128_eq; unfold half; omega)
theorem cast_le (n : ℤ) : (n : Z).valMinAbs.natAbs ≤ n.natAbs :=
  ZMod.natAbs_min_of_le_div_two p128 _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

theorem leafBound_ok {leaf : Leaf} {x} (h : leaf.Is ν x) (l) : (x l).valMinAbs.natAbs ≤ leafBound leaf := by
  have one : (1 : Z).valMinAbs.natAbs ≤ 1 := by simpa using cast_le 1
  unfold leafBound; split
  · rename_i shape a
    rw [show x = _ from h, clip]; split_ifs; swap; simp
    refine (cast_le _).trans ?_
    obtain ⟨a⟩ := a
    simp only [List.foldr_toArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    generalize flat shape l = i
    clear * -
    induction a generalizing i with
    | nil => simp
    | cons y a ih => cases i <;> simp [ih]
  · rw [show x = _ from h, clip]; split_ifs <;> simp [one]
  · rcases h.2 l with e | e <;> simp [e, one]
  · exact le_half _

theorem head_small (h : k.Holds ν σ ρ) (τ) {f : Head} (w : whole f) (l) : Small (f.val (ints σ (2⁻¹ : ℚ)) τ l) ((f.reid (· / 8)).val σ ρ l) (headBound k f) := by
  cases f <;> simp only [whole, decide_eq_true_eq, Bool.false_eq_true] at w
  · rename_i i
    refine ⟨(σ (i / 8) l).valMinAbs, by simp only [Head.val, ints, w], (ZMod.coe_valMinAbs _).symm, ?_⟩
    rw [headBound]; cases known : k.leaves[i / 8]?
    exacts [le_half _, leafBound_ok (h.leaves known) l]
  · simp only [Head.reid, Head.val]; split_ifs; exacts [.one, .zero]

theorem sum_small (h : k.Holds ν σ ρ) (τ e) {body : List Term} (w : ∀ t ∈ body, ∀ f ∈ t.fs, whole f.1) :
    Small (sumT (ints σ (2⁻¹ : ℚ)) e body τ) (sumT σ e (body.map (Term.reid (· / 8))) ρ) (body.map (termBound k)).sum := by
  induction body with
  | nil => exact .zero
  | cons t body ih =>
    rw [List.forall_mem_cons] at w
    refine Small.add (Small.mul ⟨t.coef, rfl, rfl, le_rfl⟩ (Small.sumOver (fun e => ?_) _ _)) (ih w.2)
    obtain ⟨c, bound, fs⟩ := t
    replace w := w.1
    simp only [Term.reid] at w ⊢
    induction fs with
    | nil => exact .one
    | cons f fs ih => rw [List.forall_mem_cons] at w; exact (head_small h τ w.1 _).mul (ih w.2)

theorem sum_eq (h : k.Holds ν σ ρ) (τ e) {body : List Term} (fits : isModulus body ∨ (∀ t ∈ body, ∀ f ∈ t.fs, whole f.1) ∧ (body.map (termBound k)).sum ≤ half) :
    sumT (ints σ (2⁻¹ : ℚ)) e body τ = integer (isModulus body) (sumT σ e (body.map (Term.reid (· / 8))) ρ) := by
  unfold integer; split_ifs with odd
  · unfold isModulus at odd; split at odd; swap; cases odd
    obtain ⟨rfl, view⟩ := of_decide_eq_true odd
    rw [← KL.oddPart]
    simp [sumT, Term.val, prodF, Head.val, Term.reid, Head.reid, ints, view]
  · obtain ⟨w, b⟩ := fits.resolve_left odd
    exact (sum_small h τ e w).eq b

theorem flat_last {shape l : List ℕ} (h : In l shape) (top j) : flat (shape ++ [top]) (l ++ [j]) = (top + 1) * flat shape l + j := by
  induction h with
  | nil => simp [flat, volume]
  | cons _ _ ih => simp only [List.cons_append, flat, ih, volume, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]; ring
end Exact

open Exact in
theorem exactDigits_ok (h : k.Holds ν σ ρ) {params body shift width count signed} :
    (exactDigits k params body shift width count signed).Post ν (·.Is ν ((KL.Ghost.digits params body shift width count signed).val σ)) := by
  mb need_ok => _ ⟨rfl, some⟩
  mb need_ok => _ fits
  mb (define_ok h).bind (fun _ => dense_ok) => ⟨shape, sums⟩ laid
  mb need_ok => _ (rfl : shape = _)
  refine .map (emit_ok.mono fun r made => KL.clip_congr fun l hl => ?_)
  obtain ⟨top, rfl⟩ : ∃ top, count = top + 1 := ⟨count - 1, by omega⟩
  obtain ⟨l, j, rfl, hl, hj⟩ : ∃ m j, l = m ++ [j] ∧ In m (KL.tops params) ∧ j < top + 1 := by
    obtain ⟨j, m, hj, hm, e⟩ := List.forall₂_cons_right_iff.1 (List.forall₂_drop_append _ _ _ hl)
    cases hm
    exact ⟨_, j, by rw [← e, List.take_append_drop], List.forall₂_take_append _ _ _ hl, by omega⟩
  have entry := congrFun laid l
  have lt := KL.flat_lt hl
  simp only [KL.bodyVal, clip, if_pos hl, KL.cube] at entry
  simp only [List.dropLast_concat, List.getLastD_concat, KL.bodyVal, clip, if_pos hl, KL.cube, sum_eq h _ _ fits, entry, pow_zero, mul_one, Int.floor_intCast,
    Nat.add_sub_cancel, flat_last hl]
  rw [made]
  refine Eq.trans ?_ (Val.f_table _ (show _ < vol params * (top + 1) by unfold vol; nlinarith)).symm
  have flag (b : Bool) : (b.toNat != 0) = b := by cases b <;> rfl
  simp [flag, Nat.mul_add_div, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
end FV.Low
