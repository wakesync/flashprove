-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Near.lean: a loose setting's sum lies in the named cell, and what a site's rules give. -/
import KL.Bf16Entry
namespace KL.Bf16
open Spec Lin
variable {b : ℕ → ℤ} {E : Entry} {S : ℚ} {first n j : ℕ}

@[simp] theorem val_never (f g : Lin) : (never f g).val b = f.val b * g.val b := by simp [never, Never.val]
@[simp] theorem val_bitRule (f : Lin) : (bitRule f).val b = f.val b * (f.val b - 1) := by simp [bitRule, Never.val]
@[simp] theorem val_total (l : List Lin) : (total l).val b = (l.map (·.val b)).sum := by induction l <;> simp_all [total]
theorem State.among (h : State b first n j) (p) : (among first n p).val b = if p j then 1 else 0 := h.pick _
theorem State.state (h : State b first n j) : (state first n).val b = j := h.pick _
theorem hot_state {w} (h : Bits b w) (hw : first + n ≤ w) (s : (hot first n).val b = 0) : ∃ j, State b first n j := exists_state h hw (by simpa [hot] using s)
theorem State.zero (h : State b first n j) (z : spell b first n = 0) : j = 0 := by
  rw [← val_number, number, h.weighed] at z; split_ifs at z with c; exacts [c, absurd z (by positivity)]
/-- The first one-hot is in state i, and has a row for it if i is under the bound. -/
theorem under_val (h : State b first n j) {a flag : Lin} {rows bound} {i : ℕ} (ha : a.val b = i) (hr : ∀ k, ∀ x ∈ rows[k]?, x.val b = if k = i then 1 else 0) (hi : i < rows.length ∨ bound ≤ i)
    (z : (under a rows first n bound flag).val b = 0) : flag.val b = if i + j < bound then 1 else 0 := by
  have : ∀ (l : List Lin) (f : ℕ → ℕ → ℤ) (i), (∀ k, ∀ x ∈ l[k]?, x.val b = if k = i then 1 else 0) →
      Never.val b (l.mapIdx fun k x => (x, pick first n (f k))) = if i < l.length then f i j else 0 := by
    intro l; induction l using List.reverseRecOn with
    | nil => simp [Never.val]
    | append_singleton l x ih =>
      intro f i k
      have := ih f i fun m y hy => k m y (by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy)
      simp only [Never.val] at this
      simp only [List.mapIdx_concat, Never.val, List.map_append, List.sum_append, this, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h.pick, k l.length x (by simp), List.length_append, List.length_singleton]
      split_ifs <;> first | omega | simp_all
  have := this (rows.take bound) (fun i j => max (2 * (bound - i - j : ℤ) - 1) 0) i fun k x m => hr k x (by rw [Option.mem_def, List.getElem?_take] at m; split_ifs at m; exact m)
  simp only [Never.val] at this
  simp only [under, Never.val, List.map_cons, List.sum_cons, this, val_add, val_mul, val_sub, ha, State.state h, val_const, Lin.val_one, List.length_take] at z
  generalize flag.val b = y at *
  split_ifs at z ⊢ with c d d
  · rw [max_eq_left (by omega)] at z; exact mul_right_cancel₀ (b := 2 * (i + j - bound : ℤ) + 1) (by omega) (by linarith)
  · omega
  · rw [max_eq_right (by omega), add_zero] at z; exact (mul_eq_zero.1 z).resolve_right (by omega)
  · rw [add_zero] at z; exact (mul_eq_zero.1 z).resolve_right (by omega)

namespace Entry
theorem Laid.cell (h : E.Laid b) : Bits b E.cell.width ∧ ∀ r ∈ E.cell.rules, r.val b = 0 :=
  ⟨fun k m => h.1 k (by simp only [width, k1, room, d]; omega), fun r m => h.2 r (by simp [rules, m])⟩
theorem Laid.rooms (h : E.Laid b) : ∀ r ∈ E.rooms, r.val b = 0 := fun r m => h.2 r (by simp [rules, m])
/-- The levels of the distance, and what they say of it. -/
structure Placed (E : Entry) (b : ℕ → ℤ) (δ : ℚ) (k1 k2 : ℕ) : Prop where
  upper : State b E.k1 E.tops k1
  lower : State b E.k2 7 k2
  above : E.cell.side.val b = 0 → 0 ≤ δ
  below : E.cell.side.val b = 1 → δ < 0
  zero : k1 = E.tops ↔ δ = 0
  inside : ∀ level : ℤ, E.high ≤ 8 * k1 + k2 + level → |δ| < 2 ^ (4 * level - E.cell.unit)
theorem Loose.placed (ok : E.ok) (h : E.Loose b S) (side : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1) : ∃ k1 k2, E.Placed b (S - E.boundary b) k1 k2 := by
  obtain ⟨⟨bits, rules⟩, ⟨N, grid⟩, near⟩ := h
  obtain ⟨fine, ⟨t, last⟩, -⟩ := of_decide_eq_true ok
  have w : E.d + 16 ≤ E.width := by simp only [width, k1, room]; omega
  obtain ⟨k1, a⟩ := hot_state bits le_rfl (rules (hot E.k1 E.tops) (by simp [Entry.rules]))
  obtain ⟨k2, c⟩ := hot_state bits (show E.d + 9 + 7 ≤ _ from w) (rules (hot E.k2 7) (by simp [Entry.rules]))
  have z := rules (never E.zero (E.cell.side + number E.k2 7 + number E.d 9)) (by simp [Entry.rules])
  have d := bits.spell E.d 9; have d' := bits.spell E.k2 7 w
  simp only [phi, D, B1, B2, zero, val_never, val_add, val_sub, val_mul, val_number, Lin.val_one, State.among a, a.pick, Lin.State.pick (first := E.k2) c, decide_eq_true_eq] at near z
  generalize S - E.boundary b = δ at *
  have pw : (2 : ℚ) ^ E.first * (2 ^ (32 * k1) : ℤ) * (16 ^ k2 : ℤ) = 2 ^ (E.first + 32 * k1 + 4 * k2) := by
    push_cast; rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; push_cast; rfl
  rw [pw, abs_le] at near
  have pos : (0 : ℚ) < 2 ^ (E.first + 32 * k1 + 4 * k2) := by positivity
  by_cases top : k1 = E.tops
  · simp only [top, if_true, one_mul] at z
    obtain rfl : k2 = 0 := State.zero c (by show spell b E.k2 7 = 0; omega)
    obtain rfl : δ = 0 := by
      obtain ⟨m, hm⟩ := Int.le.dest fine
      rw [if_pos top, show spell b E.d 9 = 0 by omega, show E.cell.side.val b = 0 by omega, grid, show E.first + 32 * k1 + 4 * (0 : ℕ) = (10 + E.point + m : ℕ) by simp only [tops] at top; omega,
        zpow_natCast, show (N : ℚ) / 2 ^ E.point * 2 ^ (10 + E.point + m) = 1024 * (N * 2 ^ m : ℤ) by push_cast; rw [pow_add, pow_add]; field_simp; norm_num] at near
      have : N * 2 ^ m = 0 := by
        generalize N * 2 ^ m = y at near
        have : (-1 : ℚ) < y ∧ (y : ℚ) < 1 := by push_cast at near; constructor <;> linarith [near.1, near.2]
        norm_cast at this; omega
      simp_all
    exact ⟨k1, 0, a, c, fun _ => le_rfl, by omega, by simp [top], fun _ _ => by simpa using by positivity⟩
  have lo : (0 : ℚ) ≤ spell b E.d 9 := by exact_mod_cast d.1
  have hi : (spell b E.d 9 : ℚ) ≤ 511 := by exact_mod_cast (by omega)
  rw [if_neg top] at near; push_cast at near
  have up (s : E.cell.side.val b = 0) : 0 < δ := (mul_pos_iff_of_pos_right pos).1 (by rw [s] at near; push_cast at near; linarith [near.1])
  have down (s : E.cell.side.val b = 1) : δ < 0 := neg_of_mul_neg_left (by rw [s] at near; push_cast at near; linarith [near.2]) pos.le
  refine ⟨k1, k2, a, c, fun s => (up s).le, down, iff_of_false top (side.elim (fun s => (up s).ne') fun s => (down s).ne), fun level hl => lt_of_mul_lt_mul_right ?_ pos.le⟩
  rw [← zpow_add₀ two_ne_zero, ← abs_of_pos pos, ← abs_mul]
  refine lt_of_lt_of_le (b := 2 ^ (10 : ℤ)) ?_ (zpow_le_zpow_right₀ one_le_two (by unfold first; omega))
  rw [abs_lt]; rcases side with s | s <;> rw [s] at near <;> push_cast at near <;> norm_num <;> constructor <;> linarith [near.1, near.2]
theorem Loose.sign (s : E.shape = .sign) (ok : E.ok) (h : E.Loose b S) : 0 ≤ S ∧ E.zero.val b = if S = 0 then 1 else 0 := by
  obtain ⟨k1, k2, p⟩ := h.placed ok (by simp [cell, s, Shape.reading])
  rw [show E.boundary b = 0 by simp [boundary, cell, s, Shape.reading], sub_zero] at p
  exact ⟨p.above (by simp [cell, s, Shape.reading]), by simp [zero, State.among p.upper, p.zero]⟩
theorem Loose.fraction (s : E.shape = .fraction) (ok : E.ok) (h : E.Loose b S) : 0 ≤ S ∧ S < 1 := by
  have c := h.laid.cell.1 2 (by simp [cell, s, Shape.reading])
  obtain ⟨k1, k2, -, -, x, y, -, z⟩ := h.placed ok (by simpa [cell, s, Shape.reading] using c)
  have := (of_decide_eq_true ok).2.2.2.2.2.2 s
  replace z := z 0 (by omega)
  rcases c with c | c <;> simp [boundary, cell, s, Shape.reading, c, abs_lt] at x y z <;> constructor <;> linarith [z.1, z.2]
end Entry

variable {s : Site} {L : World} {e : Env} {X : Dy}
theorem Site.laid_small (ok : ∀ r ∈ s.entry.rules, r.small s.entry.width) (w : s.first + s.entry.width ≤ s.width) (h : s.laid.At L e) : s.entry.Laid (s.bits L e) :=
  have bits : Bits (s.bits L e) s.entry.width := fun k m => h.bits _ (.head _) _ (by omega)
  ⟨bits, fun r m => Never.zero bits (ok r m) (r.val_ex ▸ h.zero _ (List.mem_map_of_mem m))⟩
theorem Site.laid_at (ok : s.entry.ok) (w : s.first + s.entry.width ≤ s.width) (h : s.laid.At L e) : s.entry.Laid (s.bits L e) := laid_small (of_decide_eq_true ok).2.2.2.1 w h
@[simp] theorem Site.val_form (f : Lin) : (s.form f).val L e = f.val (s.bits L e) := val_ex ..
/-- The rules make the planes loose for the sum, and the parts that others read are their forms. -/
theorem Site.loose_of (ok : ∀ r ∈ s.entry.rules, r.small s.entry.width) (w : s.first + s.entry.width ≤ s.width) (h : (s.rules X).At L e) : s.entry.Loose (s.bits L e) (X.val L e) ∧
    s.psi.val L e = s.entry.phi (s.bits L e) (X.val L e) - 1 / 2 ∧ (s.value ∈ s.outs → s.value.val L e = s.entry.value (s.bits L e)) ∧
    (s.entry.shape = .decay → (s.part "highest").val L e = s.entry.cell.highest.val (s.bits L e) ∧ (s.part "masked").val L e = s.entry.cell.masked.val (s.bits L e)) := by
  have z := h.exact.zero; have n := h.exact.sized _ (.head _)
  simp only [rules, List.forall_mem_append, List.forall_mem_cons, is, Dy.val_sub, Dy.val_mul, Dy.val_whole, Dy.val_two, val_form, sub_eq_zero] at z n
  obtain ⟨⟨D, B1, B2, B, δ, ψ, -⟩, p⟩ := z
  have : s.parts.2.val L e = s.entry.boundary (s.bits L e) ∧ (s.value ∈ s.outs → s.value.val L e = s.entry.value (s.bits L e)) ∧
      (s.entry.shape = .decay → (s.part "highest").val L e = s.entry.cell.highest.val (s.bits L e) ∧ (s.part "masked").val L e = s.entry.cell.masked.val (s.bits L e)) := by
    clear * - p; revert p
    simp only [parts, outs, scaled, Entry.boundary, Entry.value, Entry.scale, Entry.cell]
    cases s.entry.shape <;> simp +contextual [is, sub_eq_zero, Shape.reading, div_eq_mul_inv, show Store.reading.line = 0 from rfl, show Store.reading.edgeUnit = 0 from rfl, show Store.reading.rate = 1 from rfl,
      show Decay.reading.edge = 0 from rfl, show Decay.reading.rate = 1 from rfl, show Square.reading.line = 0 from rfl, show Square.reading.edgeUnit = 0 from rfl, show Square.reading.E1 = 1 from rfl, show Square.reading.point = 20 from rfl, mul_comm (2 ^ 20 : ℚ)⁻¹, show Logistic.reading.edge = 0 from rfl, show Count.reading.edge = 0 from rfl, show Floor.reading.line = 0 from rfl, show Floor.reading.edgeUnit = 0 from rfl, show Floor.reading.rate = 1 from rfl]
  have k : s.psi.val L e = s.entry.phi (s.bits L e) (X.val L e) - 1 / 2 := by rw [ψ, δ, B, B1, B2, D, this.1, Entry.phi]; ring
  exact ⟨⟨laid_small ok w h.plain, ⟨_, by rw [← this.1, ← δ]; rfl⟩, k ▸ n⟩, k, this.2⟩
theorem Site.loose (ok : s.entry.ok) (w : s.first + s.entry.width ≤ s.width) (h : (s.rules X).At L e) : s.entry.Loose (s.bits L e) (X.val L e) ∧
    s.psi.val L e = s.entry.phi (s.bits L e) (X.val L e) - 1 / 2 ∧ (s.value ∈ s.outs → s.value.val L e = s.entry.value (s.bits L e)) ∧
    (s.entry.shape = .decay → (s.part "highest").val L e = s.entry.cell.highest.val (s.bits L e) ∧ (s.part "masked").val L e = s.entry.cell.masked.val (s.bits L e)) := loose_of (of_decide_eq_true ok).2.2.2.1 w h
theorem entries_ok : ∀ E ∈ entries, E.ok ∧ E.second.ok := by decide +kernel
end KL.Bf16
