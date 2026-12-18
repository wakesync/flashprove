-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Pairs of the text by the variables of the rules. -/
import Chain.HeldRules
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL KL.Spec KL.Far Finset Model Function
theorem runs_at {l : List ℕ} {n i r} (h : r < n) : (l.flatMap (List.replicate n))[n * i + r]? = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons]; rcases i with _ | i; · simp [List.getElem?_append_left, h]
    rw [List.getElem?_append_right (by simp [mul_add]; omega), List.getElem?_cons_succ, ← ih]; congr; simp [mul_add]; omega
theorem radix_iff {n a b c d : ℕ} (x : b < n) (y : d < n) : n * a + b = n * c + d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  simpa [Nat.mul_add_div (Nat.zero_lt_of_lt x), Nat.mod_eq_of_lt, Nat.div_eq_of_lt, x, y] using
    And.intro (congrArg (· / n) h) (congrArg (· % n) h)
variable [M : Far] [S : Seated] {i a s t : ℕ} {e : Env}
local notation "K" => Readable.Far.setting
local notation "Z" => Bfloat.frame
omit S in
theorem positions_eq : positions = slotted.rows := (congrArg (M.spans * ·) (mul_one 32)).trans (mul_comm ..)
theorem bands_eq : bands = slotted.rows / g * (M.slots * M.cards) ∧ bands * g = slotted.rows * (M.slots * M.cards) := by
  obtain ⟨n, h⟩ := S.ok.2.2.2.2.2.1; have p : 0 < g := S.ok.2.2.2.2.1
  rw [bands, show Readable.volume tokens = M.cards * (M.slots * positions) from rfl, positions_eq, h, Nat.mul_div_cancel_left _ p,
    Nat.div_eq_of_eq_mul_right p (k := n * (M.slots * M.cards)) (by ring)]
  exact ⟨rfl, by ring⟩
theorem band_at (ha : a < M.cards) (hs : s < M.slots) (ht : t < slotted.rows) : let u := slotted.rows * (M.slots * a + s) + t
    u < bands * g ∧ u / g = slotted.rows / g * (M.slots * a + s) + t / g ∧
    (seated.flatMap (List.replicate (positions / g))).toArray[u / g]! = slotted.number a s := by
  have b := Far.bands S.ok ht; have lt : M.slots * a + s < M.slots * M.cards := by nlinarith
  have d : (slotted.rows * (M.slots * a + s) + t) / g = slotted.rows / g * (M.slots * a + s) + t / g := by
    rw [← Nat.mul_add_div b.1, ← mul_assoc, Nat.mul_div_cancel' S.ok.2.2.2.2.2.1]
  refine ⟨by rw [bands_eq.2]; nlinarith, d, ?_⟩
  rw [d, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, positions_eq, runs_at b.2]
  simp [seated, mul_comm M.cards, lt, Nat.mul_add_div (Nat.zero_lt_of_lt hs), Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hs,
      Seats.number, Seats.order]
theorem place_lt (h : t < bands * g) : t / slotted.rows / M.slots < M.cards ∧ t / slotted.rows % M.slots < M.slots ∧
    t % slotted.rows < slotted.rows :=
  ⟨Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (bands_eq.2 ▸ h)), Nat.mod_lt _ S.ok.2.1.2.2.1, Nat.mod_lt _ S.ok.2.1.rows_pos⟩
omit S in
/-- The same row with key t. -/
def keyed (e : Env) (t : ℕ) : Env := withKey slotted e (t / slotted.rows / M.slots) (t / slotted.rows % M.slots)
    (t % slotted.rows)
omit S in
theorem pairAt_keyed : pairAt i (keyed e t) = { pairAt i e with key := t } := by
  simp [pairAt, keyed, withKey, keyRow, Nemotron.row, Nat.div_add_mod]
theorem keyed_ok (o : Ok e) (h : t < bands * g) : Ok (keyed e t) := let ⟨a, b, c⟩ := place_lt h; withKey_ok o a b c
theorem exists_pairAt {x : Pair} (h : x.Inside) : ∃ e, Ok e ∧ pairAt x.layer e = x :=
  ⟨_, keyed_ok (atKey_ok (B := slotted) (keyed_ok (ok_zero.update (v := Bf16.Frame.head Z)
      (Nat.le_sub_one_of_lt h.2.1)) h.2.2.1)) h.2.2.2, by
    rw [pairAt_keyed]; simp [pairAt, atKey, keyed, withKey, Nemotron.row, Nat.div_add_mod]⟩
theorem sum_keyed (vs) (x : Spec.Dy) (W) : (Dy.sums (keyAxes slotted ++ vs) x).val W e = ∑ t ∈ range (bands * g),
    (Dy.sums vs x).val W (keyed e t) := by
  have o := S.ok.2.1
  simp only [Far.keyAxes, List.cons_append, List.nil_append, Dy.sums_cons, Dy.val_sum, keyCard_top, keySlot_top,
      Nemotron.Axis.keyspan_top,
    Nemotron.Axis.key_top, Nat.sub_add_cancel o.1, Nat.sub_add_cancel o.2.2.1, Nat.sub_add_cancel o.2.2.2.1]
  rw [bands_eq.2, show slotted.rows * _ = M.cards * M.slots * M.spans * 32 by unfold Seats.rows; ring]
  simp only [sum_range_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun s m => sum_congr rfl fun u n => sum_congr rfl fun p k => ?_
  rw [mem_range] at m n k
  have : 32 * u + p < slotted.rows := by simp only [Seats.rows]; omega
  rw [show 32 * (M.spans * _ + u) + p = slotted.rows * (M.slots * a + s) + (32 * u + p) by unfold Seats.rows; ring, keyed,
      withKey]
  simp [Nat.mul_add_div o.rows_pos, Nat.mul_add_div o.2.2.1, Nat.mul_add_div, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, *]
variable (o : Ok e)
include o
theorem inside_at (lt : i < layers) : (pairAt i e).Inside := let ⟨a, b, c, d, f, g, h, _⟩ := rows_lt S.ok o
  ⟨lt, h, (band_at c d a).1, (band_at f g b).1⟩
theorem later_at : (pairAt i e).Later ↔ Later K slotted e := by
  obtain ⟨a, b, c, d, f, h, -⟩ := rows_lt S.ok o
  simp only [Pair.Later, pairAt, (band_at c d a).2.1, (band_at f h b).2.1, radix_iff (Far.bands S.ok a).2 (Far.bands S.ok b).2,
      radix_iff d h,
    Later, Far.Same, and_assoc]
  simp +contextual
theorem tiled_at : (pairAt i e).Tiled ↔ Same slotted e ∧ keyRow slotted e / g ≤ Nemotron.row slotted.toBatch e / g ∨ Earlier
    slotted default e := by
  obtain ⟨a, b, c, d, f, h, -⟩ := rows_lt S.ok o; have x := band_at c d a; have y := band_at f h b; have k := S.ok.2.1
  simp only [Pair.Tiled, pairAt, tileGroups, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
      List.mem_filter,
    List.mem_product, List.mem_range, Nat.div_lt_of_lt_mul (mul_comm bands g ▸ x.1),
        Nat.div_lt_of_lt_mul (mul_comm bands g ▸ y.1), x.2.2, y.2.2,
    true_and, decide_eq_true_eq]
  refine or_congr (and_congr_left' ⟨fun u => ?_, fun u => by rw [u.1, u.2]⟩ |>.trans (and_congr_right fun u => ?_))
      (and_congr_left' ?_)
  · exact ⟨(k.seat_number d).1.symm.trans (u ▸ (k.seat_number h).1), (k.seat_number d).2.symm.trans (u ▸ (k.seat_number h).2)⟩
  · rw [x.2.1, y.2.1, u.1, u.2, add_le_add_iff_left]
  · simp [Seats.request, Seats.owner, S.flat, k.2.2.2.2.1.ne', eq_comm]
end Readable.Chain
