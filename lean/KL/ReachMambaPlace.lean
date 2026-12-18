-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaPlace.lean: a card's slots from all cards as one text, and the values of the public maps on it. -/
import KL.ReachMambaRules
import KL.MambaSums
import KL.NemKit
namespace KL.Reach.MambaRules
open Finset Function Spec Super Deal
open Nemotron hiding earlier data
open Nemotron.Axis hiding d group head
open KL.Mamba (known truth sum_two)
theorem four (D : Deal) (h : D.ok) : D = ⟨2⟩ ∨ D = ⟨4⟩ ∨ D = ⟨8⟩ ∨ D = ⟨16⟩ := by obtain ⟨n⟩ := D; rcases h with h | h | h | h <;> simp_all [Deal.n]
macro "in_small" : tactic => `(tactic| (unfold small; simp only [List.map]; repeat first | exact .head _ | apply List.Mem.tail))
variable [Deal] {e : Env} {W : World} {g ρ N J a s k : ℕ} {fs : List Var}
/-- The row in the request, the request's first row in the text, and the row in the text. -/
def tick (e : Env) : ℕ := time (e up) (e room.slot) (row room e)
def start (ρ : ℕ) : ℕ := 8192 * (n * ρ)
def text (e : Env) : ℕ := 8192 * counted (e up) (e room.slot) + row room e
def look (e : Env) (J : ℕ) : Env := Function.update (Function.update (Function.update (Function.update e keyUp (cardAt (J / 8192))) keySlot (slotAt (J / 8192))) (keyspan room) (J % 8192 / 32)) key (J % 32)
def spot (g J : ℕ) (l : List ℕ) : List ℕ := g :: slotAt (J / 8192) :: J % 8192 :: cardAt (J / 8192) :: l
theorem text_is : text e = start (request (e up)) + tick e := by unfold text start tick time counted; ring
@[simp] theorem look_other {v : Var} (h : v.name ≠ 4 ∧ v.name ≠ 5 ∧ v.name ≠ 211 ∧ v.name ≠ 212) : look e J v = e v := by simp [look, h]
@[simp] theorem look_keys : look e J keyUp = cardAt (J / 8192) ∧ look e J keySlot = slotAt (J / 8192) ∧ look e J (keyspan room) = J % 8192 / 32 ∧ look e J key = J % 32 := by simp [look]
@[simp] theorem row_look : row room (look e J) = row room e := by simp [row]
@[simp] theorem tick_update {v : Var} {i} (h : 4 ≤ v.name ∧ v.name ≠ 210) : tick (Function.update e v i) = tick e := by
  rw [tick, update_other (by simp; omega), update_other (by simp; omega), row_update (by omega) (by omega), tick]
theorem map_look (h : ∀ v ∈ fs, 6 ≤ v.name ∧ v.name < 211) : fs.map (look e J) = fs.map e := List.map_congr_left fun v m => look_other (by have := h v m; omega)
theorem vals_look : vals (look e J) (earlier fs) = spot (e room.card) J (fs.map (look e J)) := by simp [earlier, spot, Ix.val]; omega
omit [Deal] in
theorem rows (he : Ok e) : e up ≤ 7 ∧ e room.slot ≤ 1 ∧ e room.span ≤ 255 ∧ e pos ≤ 31 ∧ row room e = 32 * e room.span + e pos := ⟨he up, he _, he _, he _, rfl⟩
section
variable (ok : Deal.ok)
include ok
theorem counts : (∀ a ≤ 7, ∀ s ≤ 1, counted a s < 16 ∧ cardAt (counted a s) = a ∧ slotAt (counted a s) = s) ∧ ∀ k < 16, cardAt k ≤ 7 ∧ slotAt k ≤ 1 ∧ counted (cardAt k) (slotAt k) = k := by
  rcases four _ ok with rfl | rfl | rfl | rfl <;> decide
theorem same_chunk (ha : a ≤ 7) (hs : s ≤ 1) (hk : k < 16) : a = cardAt k ∧ s = slotAt k ↔ counted a s = k :=
  ⟨fun h => by rw [h.1, h.2, ((counts ok).2 k hk).2.2], fun h => h ▸ ⟨((counts ok).1 a ha s hs).2.1.symm, ((counts ok).1 a ha s hs).2.2.symm⟩⟩
theorem wider_is : (4 ≤ wider ∧ wider ≤ 7) ∧ (2 : ℤ) ^ (10 + wider) = 8192 * n := by unfold wider; rcases ok with h | h | h | h <;> simp [h]
theorem text_lt (he : Ok e) : text e < 2 ^ 17 := by have r := rows he; have := (counts ok).1 _ r.1 _ r.2.1; unfold text; omega
theorem look_ok (he : Ok e) (hJ : J < 2 ^ 17) : Ok (look e J) := have := (counts ok).2 (J / 8192) (by omega)
  (((he.update this.1).update this.2.1).update (by simp; omega)).update (by simp; omega)
theorem vals_here (he : Ok e) : vals e (tok room (up :: fs)) = spot (e room.card) (text e) (fs.map e) := by
  have r := rows he; have := (counts ok).1 _ r.1 _ r.2.1
  rw [spot, show text e / 8192 = counted (e up) (e room.slot) by unfold text; omega, show text e % 8192 = row room e by unfold text; omega, this.2.1, this.2.2]; simp
theorem keys_val (X : Ex) : (Ex.sums keys X).val W e = ∑ J ∈ range (2 ^ 17), X.val W (look e J) := by
  have two (G : ℕ → ℕ → ℤ) : ∑ a ∈ range 8, ∑ s ∈ range 2, G a s = ∑ k ∈ range 16, G (cardAt k) (slotAt k) := by
    rcases four _ ok with rfl | rfl | rfl | rfl <;> simp [sum_range_succ, cardAt, slotAt, cardOf, slotOf, half, Deal.n] <;> ring
  simp only [keys, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, show 2 ^ 17 = 8192 * 16 from rfl, ← sum_two 16 8192]
  refine (two _).trans (sum_congr rfl fun k _ => ?_)
  rw [show 8192 = 32 * 256 from rfl, ← sum_two 256 32]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have := mem_range.1 ha; have := mem_range.1 hb
  rw [look, show (32 * 256 * k + (32 * a + b)) / 8192 = k by omega, show (32 * 256 * k + (32 * a + b)) % 8192 / 32 = a by omega, show (32 * 256 * k + (32 * a + b)) % 32 = b by omega]
end
/-- A place on card g, in request ρ, on a row under N. -/
structure In (g ρ N : ℕ) (e : Env) : Prop where
  (ok : Ok e) (card : e room.card = g) (request : request (e up) = ρ) (row : tick e < N)
theorem In.update (h : In g ρ N e) {v : Var} {i} (hi : i ≤ v.top) (hv : 4 ≤ v.name ∧ v.name ≠ 210 := by simp) : In g ρ N (Function.update e v i) :=
  ⟨h.ok.update hi, by rw [update_other (by simp; omega), h.card], by rw [update_other (by simp; omega), h.request], by rw [tick_update hv]; exact h.row⟩
theorem In.text (h : In g ρ N e) : text e = start ρ + tick e := h.request ▸ text_is
theorem In.here (ok : Deal.ok) (h : In g ρ N e) (fs) : vals e (tok room (up :: fs)) = spot g (start ρ + tick e) (fs.map e) := by rw [vals_here ok h.ok, h.card, h.text]
structure Has (g ρ N : ℕ) : Prop where
  (ok : Deal.ok) (card : g ≤ 7) (request : n * ρ < 16) (rows : N ≤ 8192 * n)
namespace Has
variable (h : Has g ρ N)
include h
theorem le : start ρ + N ≤ 2 ^ 17 := by have a := h.request; have b := h.rows; unfold start; rcases h.ok with c | c | c | c <;> rw [c] at a b ⊢ <;> omega
theorem index0 {P : ℕ → Prop} (H : ∀ e, In g ρ N e → P (tick e)) : ∀ t < N, P t := fun t ht => by
  have z := seated (ρ := ρ) (j := t / 8192) h.ok (by have := h.rows; omega)
  let x := Function.update (Function.update (Function.update (Function.update (Function.update (fun _ => 0) room.card g) room.slot (slotOf (t / 8192))) room.span (t % 8192 / 32)) pos (t % 32)) up (cardOf ρ (t / 8192))
  have r : tick x = t := by simp [x, tick, time, row, z.2.1]; omega
  exact r ▸ H x ⟨((((ok_zero.update h.card).update z.2.2.1).update (by simp; omega)).update (by simp; omega)).update (z.2.2.2 h.request), by simp [x], by simp [x, z.1], r.symm ▸ ht⟩
theorem index1 (u : Var) {P : ℕ → ℕ → Prop} (H : ∀ e, In g ρ N e → P (tick e) (e u)) (hu : 4 ≤ u.name ∧ u.name < 210 := by simp) : ∀ t < N, ∀ i ≤ u.top, P t i :=
  h.index0 fun e he i hi => by simpa [hu.1, hu.2.ne] using H _ (he.update hi (by omega))
theorem index2 (u v : Var) {P : ℕ → ℕ → ℕ → Prop} (H : ∀ e, In g ρ N e → P (tick e) (e u) (e v)) (hu : 4 ≤ u.name ∧ u.name < v.name ∧ v.name < 210 := by simp) : ∀ t < N, ∀ i ≤ u.top, ∀ j ≤ v.top, P t i j :=
  h.index1 u (fun e he i hi => by simpa [show 4 ≤ v.name by omega, hu.2.2.ne, hu.2.1.ne] using H _ (he.update hi (by omega))) (by omega)
end Has
omit [Deal] in
theorem back_is {u s a p x y K C b : ℕ} (h : a ≤ 255 ∧ p ≤ 31 ∧ C ≤ K ∧ b ≤ 3) (k : u = x ∧ s = y ↔ K = J / 8192) :
    ((if u = x then 1 else 0) * (if s = y then 1 else 0) * (if a = J % 8192 / 32 then 1 else 0) * (if p = J % 32 + b then 1 else 0) + ((if u = x then 1 else 0) * (if s = y then 1 else 0) * (if J % 8192 / 32 = a - 1 then 1 else 0) * (if 0 < a then 1 else 0) +
      (if K = J / 8192 + 1 ∧ 0 < C then 1 else 0) * (if a = 0 then 1 else 0) * (if J % 8192 / 32 = 255 then 1 else 0)) * (if p + 32 = J % 32 + b then 1 else 0) : ℤ) = if b ≤ 8192 * C + (32 * a + p) ∧ J + b = 8192 * K + (32 * a + p) then 1 else 0 := by
  have m (P Q : Prop) [Decidable P] [Decidable Q] : ((if P then 1 else 0) * (if Q then 1 else 0) : ℤ) = if P ∧ Q then 1 else 0 := by split_ifs <;> simp_all
  simp only [add_mul, m, k]; clear k m
  split_ifs <;> omega
variable (based : Based data W)
include based
theorem datum_val (he : Ok e) (key vs f) (m : (⟨.data, 0, key⟩, tops vs, f) ∈ small := by in_small) : (datum key vs).val W e = f (vs.map e) := based.datum he (List.mem_append_right _ m)
variable (ok : Deal.ok) (he : Ok e)
include ok he
theorem back_val {name more b} (hJ : J < 2 ^ 17) (hb : b ≤ 3) (h1 : (datum name (more ++ [pos, key])).val W (look e J) = if e pos = J % 32 + b then 1 else 0)
    (h2 : (datum (name ++ "_across") (more ++ [pos, key])).val W (look e J) = if e pos + 32 = J % 32 + b then 1 else 0) : (back name more).val W (look e J) = if b ≤ tick e ∧ J + b = text e then 1 else 0 := by
  have r := rows he; have c' := (counts ok).2 (J / 8192) (by omega); have o := look_ok ok he hJ
  simp only [back, Ex.val_add, Ex.val_mul, Ex.val_tie, val_var, h1, h2, datum_val based o "scan/eye" [room.slot, keySlot] _, datum_val based o "scan/span_before" [room.span, keyspan room] _, datum_val based o "scan/later_span" [room.span] _,
    datum_val based o "scan/follows" [up, room.slot, keyUp, keySlot] _, datum_val based o "scan/first_span" [room.span] _, datum_val based o "scan/last_span" [keyspan room] _]
  simp only [paired, truth, List.map, List.getD_cons_zero, List.getD_cons_succ, look_keys, look_other, up_name, slot_name, span_name, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self, decide_eq_true_eq, tick, time, text, r.2.2.2.2, c'.2.2]
  exact back_is ⟨r.2.2.1, r.2.2.2.1, Nat.le_add_left .., hb⟩ (same_chunk ok r.1 r.2.1 (by omega))
theorem previous_val (X : Ex) : (previous X).val W e = if tick e = 0 then 0 else X.val W (look e (text e - 1)) := by
  have := text_lt ok he; have := text_is (e := e)
  rw [previous, keys_val ok, sum_congr rfl fun J m => by
    have o := look_ok ok he (mem_range.1 m)
    rw [Ex.val_mul, back_val based ok he (name := "scan/last") (more := []) (mem_range.1 m) (b := 1) (by omega) ((datum_val based o _ [pos, key] _).trans (by simp [truth])) ((datum_val based o "scan/last_across" [pos, key] _).trans (by simp [truth]))]]
  split_ifs with c; · simp [c]
  rw [sum_eq_single_of_mem (text e - 1) (mem_range.2 (by omega)) fun J _ m => by rw [if_neg (by omega), zero_mul], if_pos (by omega), one_mul]
theorem recent_val (X : Ex) : (Ex.sums keys (back "scan/recent" [tap] * X)).val W e = if 3 ≤ tick e + e tap then X.val W (look e (text e + e tap - 3)) else 0 := by
  have := text_lt ok he; have := text_is (e := e); have : e tap ≤ 3 := he tap
  rw [keys_val ok, sum_congr rfl fun J m => by
    have o := look_ok ok he (mem_range.1 m)
    rw [Ex.val_mul, back_val based ok he (name := "scan/recent") (more := [tap]) (mem_range.1 m) (b := 3 - e tap) (by omega) ((datum_val based o _ [tap, pos, key] _).trans (by simp [truth]; omega)) ((datum_val based o "scan/recent_across" [tap, pos, key] _).trans (by simp [truth]; omega))]]
  split_ifs with c; swap; · exact sum_eq_zero fun J _ => by rw [if_neg (by omega), zero_mul]
  rw [sum_eq_single_of_mem (text e + e tap - 3) (mem_range.2 (by omega)) fun J _ m => by rw [if_neg (by omega), zero_mul], if_pos (by omega), one_mul]
theorem past_val (hJ : J < 2 ^ 17) : past.val W (look e J) = if J ≤ text e then 1 else 0 := by
  have r := rows he; have c := ((counts ok).2 (J / 8192) (by omega)).2.2; have o := look_ok ok he hJ
  have z : (KL.Mamba.past room).val W (look e J) = _ := congrArg₂ (· + ·) (datum_val based o "mamba/less_span" [keyspan room, room.span] _) (congrArg₂ (· * ·) (datum_val based o "mamba/same_span" [keyspan room, room.span] _) (datum_val based o "mamba/up_to" [key, pos] _))
  rw [past, Ex.val_add, Ex.val_mul, z, datum_val based o _ [keyUp, keySlot, up, room.slot] _, datum_val based o _ [keyUp, keySlot, up, room.slot] _, text]
  simp [paired, truth, c]; split_ifs <;> omega
omit ok
theorem opens_val : opens.val W e = if tick e = 0 then 1 else 0 := by
  rw [opens, Ex.val_mul, datum_val based he _ [up, room.slot] _, Ex.val_tie, Nemotron.row_eq]; simp [truth, tick, time]; split_ifs <;> simp_all
theorem numbered_val : numbered.val W e = text e := by
  rw [numbered, Ex.val_add, datum_val based he _ [up, room.slot] _, datum_val based he _ [room.span, pos] _]; simp [text, row]
end KL.Reach.MambaRules
