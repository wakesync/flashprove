-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatBits.lean: eval's integer devices are those of the functions. -/
import KL.EvalBits
import KL.MenuTurns
import KL.IntsRange
namespace KL.Eval
open Finset KL.Ints
theorem round_eq (x k) : round x (k + 1) = Ints.round x (k + 1) := by rw [round, Ints.round, pow_succ, Int.mul_ediv_cancel _ two_ne_zero]; rfl
theorem bitOf_eq : bitOf = Spec.bit := rfl
theorem clamp_eq (y k n) : clampHigh y k n = clamp y k n := add_comm ..
theorem first_eq (f) : ∀ n, firstMaximum f n = first f n | 0 => rfl | n + 1 => by simp only [firstMaximum, first, first_eq f n]
theorem largest_eq (f) : ∀ n, largest f n = Ints.largest f n
  | 0 => rfl
  | n + 1 => by rw [largest, largest_eq f n]; simp only [Ints.largest, first]; split <;> omega
theorem weigh_eq (x : ℕ → ℤ) : ∀ (l : List ℤ) k, (l.mapIdx fun i a => a * x (k + i)).sum = Spec.weigh x k l
  | [], _ => rfl
  | a :: l, k => by rw [List.mapIdx_cons, List.sum_cons, Spec.weigh, ← weigh_eq x l (k + 1)]; simp only [add_assoc, add_comm 1]; rfl
theorem bytes_at (code : Code) (d n k) : bytesOf code d n k = code.feature (n (k % d)) (k / d) := by
  have := weigh_eq (Spec.bit (n (k % d))) (code.getD (k / d) default).2 0; simp only [zero_add] at this
  simp only [bytesOf, vec_get, Code.feature, ← this]; rfl
theorem split (a b : ℕ) (f : ℕ → ℕ → ℤ) : ∑ n ∈ range (a * b), f (n / b) (n % b) = ∑ i ∈ range a, ∑ j ∈ range b, f i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    exact congrArg _ (sum_congr rfl fun j m => by have := mem_range.1 m; rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; rfl)
theorem dot_bytes (code : Code) (d n) (w : ℕ → ℕ → ℤ) : dot (code.length * d) (bytesOf code d n) (fun k => w (k / d) (k % d)) = ∑ j ∈ range code.length, ∑ c ∈ range d, code.feature (n c) j * w j c := by
  simp only [dot, bytes_at]; exact split _ _ fun j c => code.feature (n c) j * w j c
theorem curve_eq (C : Curve) (f x) : curveAt C f x = C.value f x := by
  unfold curveAt Curve.value; generalize x + C.offset = y
  have p : (0 : ℤ) < 2 ^ C.low := by positivity
  have sum (a : Array ℤ) (f : Form) : (f.1 + (f.2.map fun (plane, factor) => factor * match plane with
      | .low i => bitOf y i | .above => if 2 ^ C.low ≤ y then 1 else 0 | .below => if y < 0 then 1 else 0 | .gate i => a.getD i 0).sum : ℤ) = f.val (C.plane y (a.getD · 0)) := by
    refine congrArg (_ + List.sum ·) (List.map_congr_left fun ⟨q, k⟩ _ => congrArg (k * ·) ?_)
    cases q <;> simp only [Curve.plane]; · rfl
    · exact if_congr (by rw [← Int.add_one_le_iff, zero_add, Int.le_ediv_iff_mul_le p, one_mul]) rfl rfl
    · exact if_congr (by rw [Int.ediv_lt_iff_lt_mul p, zero_mul]) rfl rfl
  refine (sum _ f).trans ?_
  have all (n) (h : n ≤ C.gates.length) : let a := (C.gates.take n).foldl (fun (a : Array ℤ) f => a.push (f.val (C.plane y (a.getD · 0)) / 2)) #[]; a.size = n ∧ (a.getD · 0) = C.gate y n := by
    induction n with
    | zero => exact ⟨rfl, funext fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨s, e⟩ := ih (by omega); rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, e]
      generalize List.foldl _ _ _ = a at s e
      refine ⟨by simp [s], funext fun i => ?_⟩
      rw [Curve.gate, List.getD_eq_getElem _ _ h, Function.update_apply, ← e]; simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, s]; split <;> rfl
  rw [← (all _ le_rfl).2, List.take_length]
  exact congrArg (fun g => f.val (C.plane y ((C.gates.foldl g #[]).getD · 0))) (funext₂ fun a f => congrArg (fun s => a.push (s / 2)) (sum a f))
theorem steps_eq : ∀ (l : List (ℕ × ℕ)) z, (takeSteps l z).2 = left l z ∧ (takeSteps l z).1.length = (l.map (·.1)).sum ∧ ∀ k, (takeSteps l z).1.getD k 0 = stepBit l z k
  | [], _ => ⟨rfl, rfl, fun _ => rfl⟩
  | (n, s) :: l, z => by
    obtain ⟨a, b, c⟩ := steps_eq l (z - 2 ^ s * taken n s z)
    refine ⟨a, by simp [takeSteps, ← b, taken], fun k => ?_⟩
    simp only [takeSteps, stepBit, ← c]; split <;> rename_i h
    · rw [List.getD_append _ _ _ _ (by simpa)]; simp [h, taken, bitOf_eq]
    · rw [List.getD_append_right _ _ _ _ (by simpa using h)]; simp [taken]
theorem planes_eq {l} (n : (l.map (·.1)).sum = 14) (x) : (stepBits l 27 x).length = 42 ∧ ∀ k < 42, (stepBits l 27 x).getD k 0 = stepPlane l x k := by
  have size (z) : let p := (List.range 27).map (bitOf (takeSteps l z).2) ++ 0 :: (takeSteps l z).1; p.length = 42 ∧ ∀ k, p.getD k 0 = sizePlane l z k := by
    obtain ⟨a, b, c⟩ := steps_eq l z; refine ⟨by simp [b, n], fun k => ?_⟩
    unfold sizePlane; split_ifs with u v
    · rw [List.getD_append _ _ _ _ (by simpa)]; simp [u, a, bitOf_eq]
    · rw [List.getD_append_right _ _ _ _ (by simp [v])]; simp [v]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), ← c, List.length_map, List.length_range, show k - 27 = k - 28 + 1 by omega]; rfl
  unfold stepBits stepPlane; split_ifs; swap; · exact ⟨(size x).1, fun k _ => (size x).2 k⟩
  refine ⟨(List.length_map _).trans (size _).1, fun k h => ?_⟩
  rw [← (size _).2, List.getD_eq_getElem _ _ (((List.length_map _).trans (size _).1).symm ▸ h), List.getElem_map, List.getD_eq_getElem]
theorem piecewise_eq {l} (n : (l.map (·.1)).sum = 14) (c : Mat ℤ) (x) : let form f := c f 0 + ∑ k ∈ range 42, c f (k + 1) * stepPlane l x k; piecewiseBits l c x = form 0 * form 1 + form 2 := by
  obtain ⟨a, b⟩ := planes_eq n x
  have k (f) : dot (1 :: stepBits l 27 x).toArray.size ((1 :: stepBits l 27 x).toArray.getD · 0) (c f) = c f 0 + ∑ k ∈ range 42, c f (k + 1) * stepPlane l x k := by
    rw [dot, List.size_toArray, List.length_cons, a, sum_range_succ', add_comm]
    exact congrArg₂ _ (by simp) (sum_congr rfl fun k m => by rw [← b k (mem_range.1 m), mul_comm]; simp)
  simp only [piecewiseBits, k]
theorem angles_eq (n z a t) : angles n z a t = if z = 0 then 0 else Menu.turnAt a z t := by
  have p (k) : roundedProduct (k + 1) = Menu.spin (k + 1) := funext₂ fun _ _ => Prod.ext (round_eq ..) (round_eq ..)
  unfold angles; rw [p 45, p 76]; split
  · have B (u) : walk (0 : ℤ × ℤ) (fun _ b => Menu.spin 46 b z) u = 0 := by induction u <;> simp only [walk, *]; simp [Menu.spin, Ints.round]
    simp only [scan, vec_get, B]; simp [Menu.spin, Ints.round]
  have B (u) : walk ((2 : ℤ) ^ 46, (0 : ℤ)) (fun _ b => Menu.spin 46 b z) u = Menu.powers z u := by induction u <;> simp only [walk, Menu.powers, *]
  have A (s) : walk (a, (0 : ℤ)) (fun _ x => Menu.spin 46 x (Menu.powers z 32)) s = Menu.starts a z s := by induction s <;> simp only [walk, Menu.starts, *]
  simp only [scan, vec_get, B, A]; rfl
end KL.Eval
