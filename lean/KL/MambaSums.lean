-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MambaSums.lean: the values of the Mamba block's sums over channels and keys. -/
import KL.MambaRules
import KL.MambaSame
namespace KL.Mamba
open Finset Function Spec Nemotron Nemotron.Axis
variable {B : Batch} {i a s n j : ℕ} {stream : Nm} {W : World} {u : ℕ → ℕ → ℤ} {e : Env} {fs : List Var}
/-- The same place, looking at the key j. -/
def look (B : Batch) (e : Env) (j : ℕ) : Env := update (update e (keyspan B) (j / 32)) key (j % 32)
@[simp] theorem look_other {v : Var} (h : v.name ≠ 4 ∧ v.name ≠ 5) : look B e j v = e v := by simp [look, h]
@[simp] theorem look_span : look B e j (keyspan B) = j / 32 := by simp [look]
@[simp] theorem look_key : look B e j key = j % 32 := by simp [look]
@[simp] theorem look_row : row B (look B e j) = row B e := by simp [row]
theorem look_ok (he : Ok e) (hj : j < 32 * B.spans) : Ok (look B e j) := (he.update (by simp; omega)).update (by simp; omega)
theorem map_update (hf : ∀ v ∈ fs, 8 ≤ v.name) {v : Var} (hv : v.name < 8) (k) : fs.map (update e v k) = fs.map e := List.map_congr_left fun x hx => update_other (by have := hf x hx; omega)
theorem map_look (hf : ∀ v ∈ fs, 8 ≤ v.name) : fs.map (look B e j) = fs.map e := List.map_congr_left fun x hx => look_other (by have := hf x hx; omega)
theorem keys_val (hB : B.broad) (X : Ex) : (Ex.sums [keyspan B, key] X).val W e = ∑ j ∈ range (32 * B.spans), X.val W (look B e j) := by
  have := hB.2.2.2.1
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, ← sum_two, keyspan_top, key_top, show B.spans - 1 + 1 = B.spans by omega]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
  have := mem_range.1 hb
  rw [look, show (32 * a + b) / 32 = a by omega, show (32 * a + b) % 32 = b by omega]
variable (hB : B.broad) (based : Based (data B) W) (he : Ok e)
include hB he in
theorem row_lt : e B.span < B.spans ∧ e pos < 32 ∧ row B e < 32 * B.spans := by
  have := he B.span; have := he pos; have := hB.2.2.2.1; simp [row] at *; omega
include based in
theorem data_val : let n := 32 * B.spans; let m := B.spans - 1; let D (key : String) := W ⟨.data, 0, key⟩
    (∀ a ≤ 4 * n - 1, ∀ j ≤ n - 1, D "mamba/recent" [a, j] = if j = a % n + a / n - 3 then 1 else 0) ∧ (∀ a ≤ 3, ∀ s ≤ m, ∀ t ≤ 31, D "mamba/recent_inside" [a, s, t] = if 3 ≤ 32 * s + t + a then 1 else 0) ∧
    (∀ t ≤ n - 1, ∀ j ≤ n - 1, D "mamba/last" [t, j] = if j = t - 1 then 1 else 0) ∧ (∀ s ≤ m, ∀ t ≤ 31, D "mamba/last_inside" [s, t] = if 1 ≤ 32 * s + t then 1 else 0) ∧
    (∀ a ≤ m, ∀ b ≤ m, D "mamba/less_span" [a, b] = if a < b then 1 else 0) ∧ (∀ a ≤ m, ∀ b ≤ m, D "mamba/same_span" [a, b] = if a = b then 1 else 0) ∧
    (∀ a ≤ 31, ∀ b ≤ 31, D "mamba/less" [a, b] = if a < b then 1 else 0) ∧ (∀ a ≤ 31, ∀ b ≤ 31, D "mamba/up_to" [a, b] = if a ≤ b then 1 else 0) ∧
    (∀ s ≤ m, ∀ t ≤ 31, D "mamba/count_rows" [s, t] = (32 * s + t : ℕ)) ∧ (∀ s ≤ m, D "mamba/count_spans" [s] = s) ∧ ∀ t ≤ 31, D "mamba/count" [t] = t := by
  have h := based.data
  simp only [data, List.map, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  dsimp only
  constructorm* _ ∧ _ <;> intros
  all_goals first | rw [h0] | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] | rw [h6] | rw [h7] | rw [h8] | rw [h9] | rw [h10]
  all_goals simp [truth, *]
variable {L : Starts} (hL : Lays B L W)
include hB based he hL
theorem inside_val : let o := B.start L (e B.card) (e B.slot) (row B e)
    (recentInside B).val W e = (if 3 ≤ row B e - o + e tap then 1 else 0) ∧ (lastInside B).val W e = if 0 < row B e ∧ (o != row B e) then 1 else 0 := by
  obtain ⟨-, h, -, h', -⟩ := data_val based
  have r := row_lt hB he; have : e tap ≤ 3 := he tap
  have l := start_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (t := row B e)
  simp only [recentInside, lastInside, bne_iff_ne]
  by_cases p : B.packed
  · have s := val_starts hB hL he p
    have := Batch.first_le (B := B) (L := L) (a := e B.card) (s := e B.slot) (j := row B e / 32)
    simp [p, s, sum_range_succ, Batch.start] at l ⊢
    unfold row at *; constructor <;> split_ifs <;> omega
  · simp [p, known, h (e tap) (by omega) (e B.span) (by omega) (e pos) (by omega), h' (e B.span) (by omega) (e pos) (by omega), Batch.start, Batch.first, row]
    omega
theorem previous_val (X : Ex) : (previous B X).val W e = if 0 < row B e ∧ (B.start L (e B.card) (e B.slot) (row B e) != row B e) then X.val W (look B e (row B e - 1)) else 0 := by
  obtain ⟨-, -, h, -⟩ := data_val based
  have r := row_lt hB he
  rw [previous, keys_val hB, sum_congr rfl fun j hj => by
    have := mem_range.1 hj
    simp [known, Nat.div_add_mod, ← row.eq_1, h (row B e) (by omega) j (by omega), (inside_val hB based (look_ok he this) hL).2, -bne_iff_ne]; rfl]
  split_ifs <;> simp [show row B e - 1 < 32 * B.spans by omega]
omit hL
theorem past_val (hj : j < 32 * B.spans) : (past B).val W (look B e j) = if j ≤ row B e then 1 else 0 := by
  obtain ⟨-, -, -, -, h, h', -, h'', -⟩ := data_val based
  have r := row_lt hB he
  simp [past, known, h (j / 32) (by omega) (e B.span) (by omega), h' (j / 32) (by omega) (e B.span) (by omega), h'' (j % 32) (by omega) (e pos) (by omega)]
  unfold row; omega
end KL.Mamba
