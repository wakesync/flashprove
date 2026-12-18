-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarCodes.lean: what the codes of q and k say. -/
import KL.FarRules
import KL.FarMath
import KL.Bf16Attend
namespace KL.Far
open Finset Function Spec Nemotron Bf16 Lin
variable {P : Setting} {b : ℕ → ℤ} {h l p r w i : ℕ} {W : World} {e : Env}

theorem both_val {low both} {sign : Lin} (bits : Bits b w) (hw : both + 4 ≤ w) (st : State b low 15 l) (s : sign.val b = 0 ∨ sign.val b = 1) (z : ∀ x ∈ signRules low both sign, x.val b = 0) : spell b both 4 = l * sign.val b := by
  have q (k) (m : k < 4) : b (both + k) = if l.testBit k then sign.val b else 0 := by
    have := z _ (List.mem_mapIdx.2 ⟨k, by simpa [spelled, show Nat.size 15 = 4 from rfl] using m, rfl⟩); have := bits (both + k) (by omega)
    simp only [spelled, List.getElem_map, List.getElem_range, val_bitRule, val_sub, val_add, val_mul, val_plane, State.among st, mul_eq_zero] at *
    split_ifs at * <;> omega
  have := st.1
  simp only [spell, sum_range_succ, sum_range_zero, q 0 (by omega), q 1 (by omega), q 2 (by omega), q 3 (by omega)]
  interval_cases l <;> simp +decide <;> omega
/-- The sign of the state h, and its three bits. -/
def Setting.sign (P : Setting) (h : ℕ) : ℤ := if P.total then if h = 0 then 0 else if h < 9 then 1 else -1 else if h < 8 then 1 else -1
def Setting.upper (P : Setting) (h : ℕ) : ℕ := (if P.total then h - 1 else h) % 8
def Setting.order (P : Setting) (p r : ℕ) : ℕ := if P.total then 4 * r + p % 4 else r
theorem sign_cases (P : Setting) (h) : P.sign h = 0 ∨ P.sign h = 1 ∨ P.sign h = -1 := by unfold Setting.sign; split_ifs <;> simp
structure Coded (P : Setting) (b : ℕ → ℤ) (h l p r : ℕ) : Prop where
  bits : Bits b P.code.width
  high : State b 0 P.code.highs h
  low : State b P.code.low 15 l
  power : State b P.code.power P.code.powers p
  rank : State b P.code.rank P.code.ranks r
  mantissa : P.code.mantissa.val b = P.sign h * (128 + (16 * P.upper h + l : ℕ))
  first : P.total = false → (p = 0 → h < 8) ∧ (p = 1 → 8 ≤ h) ∧ (p < 2 → r = 0) ∧ (0 < r → spell b 67 8 = 0) ∧ spell b 30 4 = if h < 8 then 0 else l
  total : P.total = true → (h = 0 → l = 0 ∧ p = 0) ∧ (p = 0 → h = 0 ∧ r = 0) ∧ (r = 65 → p % 4 ≤ 1) ∧ spell b 31 4 = if h < 9 then 0 else l
theorem coded (bits : Bits b P.code.width) (z : ∀ x ∈ P.code.rules, x.val b = 0) : ∃ h l p r, Coded P b h l p r := by
  cases t : P.total <;> simp only [Setting.code, t, if_true, Bool.false_eq_true, if_false, First.code, Total.code, List.forall_mem_append, List.forall_mem_cons] at bits z
  all_goals
    obtain ⟨⟨⟨a1, a2, a3, a4, -⟩, sg⟩, z⟩ := z
    obtain ⟨h, sh⟩ := hot_state bits (by omega) a1; obtain ⟨l, sl⟩ := hot_state bits (by omega) a2; obtain ⟨p, sp⟩ := hot_state bits (by omega) a3; obtain ⟨r, sr⟩ := hot_state bits (by omega) a4
    have := sh.1; have := sl.1; have := sp.1; have := sr.1
  · have s : First.sign.val b = if h < 8 then 0 else 1 := by rw [First.sign, State.among sh]; simp only [decide_eq_true_eq]; split_ifs <;> omega
    have bo := both_val bits (by omega) sl (by rw [s]; split_ifs <;> simp) sg
    simp only [val_never, State.among sp, State.among sr, s, val_sub, Lin.val_one, val_number, decide_eq_true_eq, mul_eq_zero] at z bo
    refine ⟨h, l, p, r, by rw [Setting.code, t]; exact bits, by rw [Setting.code, t]; exact sh, by rw [Setting.code, t]; exact sl, by rw [Setting.code, t]; exact sp, by rw [Setting.code, t]; exact sr, ?_,
      fun _ => by split_ifs at z bo ⊢ <;> omega, by simp [t]⟩
    simp only [Setting.code, Setting.sign, Setting.upper, t, Bool.false_eq_true, if_false, First.code, val_sub, val_add, val_mul, val_number, sh.pick, State.state sl, bo, signed]
    interval_cases h <;> simp <;> omega
  · have s : (weighed 8 8 1).val b = if h < 9 then 0 else 1 := by
      have (k) (m : k < 8) : b (8 + k) = if 8 + k + 1 = h then 1 else 0 := by simpa using sh.2 (8 + k) (by omega)
      rw [val_weighed, sum_congr rfl fun k m => by rw [this k (mem_range.1 m)]]; interval_cases h <;> simp +decide
    have bo := both_val bits (by omega) sl (by rw [s]; split_ifs <;> simp) sg
    have top : b 111 = if r = 65 then 1 else 0 := by simpa [eq_comm] using sr.2 64 (by omega)
    simp only [val_never, State.among sh, State.among sl, State.among sp, State.among sr, s, val_sub, Lin.val_ofNat, val_plane, top, decide_eq_true_eq, mul_eq_zero] at z bo
    refine ⟨h, l, p, r, by rw [Setting.code, t]; exact bits, by rw [Setting.code, t]; exact sh, by rw [Setting.code, t]; exact sl, by rw [Setting.code, t]; exact sp, by rw [Setting.code, t]; exact sr, ?_,
      by simp [t], fun _ => by split_ifs at z bo ⊢ <;> omega⟩
    have l0 : h = 0 → l = 0 := by intro c; subst c; have := z.1; split_ifs at this <;> omega
    simp only [Setting.code, Setting.sign, Setting.upper, t, if_true, Total.code, val_sub, val_add, val_mul, val_number, sh.weighed, State.state sl, bo, signed]
    interval_cases h <;> simp <;> omega
theorem Coded.sizes (c : Coded P b h l p r) : P.upper h < 8 ∧ l < 16 ∧ P.order p r ≤ (if P.total then 261 else 27) ∧ r ≤ P.code.ranks := by
  have := c.low.1; have k := c.rank.1; have := c.total
  refine ⟨Nat.mod_lt _ (by omega), by omega, ?_, k⟩
  cases t : P.total <;> simp [Setting.order, Setting.code, t, First.code, Total.code] at * <;> omega
theorem code_small (P : Setting) : ∀ x ∈ P.code.rules, x.small P.code.width := by cases t : P.total <;> simp only [Setting.code, t] <;> decide +kernel
theorem laid_coded {t : Cell} (H : (P.code.laid t).At W e) : ∃ h l p r, Coded P (t.bits W e) h l p r :=
  have bits : Bits (t.bits W e) P.code.width := H.bits _ (.head _)
  coded bits fun x m => Never.zero bits (code_small P x m) (by simpa [Never.val_ex] using H.zero _ (List.mem_map_of_mem m))

/-- These indices read none of the pairs' axes. -/
def Low (ixs : List Ix) : Prop := ∀ e (v : Var) k, 64 ≤ v.name → vals (update e v k) ixs = vals e ixs
theorem low_channel {B : Batch} {v : Var} (hv : v.name < 64) : Low (tok B [] ++ channel v) := fun e u k m => by
  simp [channel, row, update_other (show v.name ≠ u.name by omega), show 0 ≠ u.name by omega, show 1 ≠ u.name by omega, show 2 ≠ u.name by omega, show 3 ≠ u.name by omega, show 8 ≠ u.name by omega, show 9 ≠ u.name by omega]
theorem val_readAt {v : Var} {a : Aff} {x : Ex} {f : ℕ → ℤ} (free : ∀ k, a.val (update e v k) = a.val e) (hx : ∀ k ≤ v.top, x.val W (update e v k) = f k) : (readAt v a x).val W e = if a.val e ≤ v.top then f (a.val e) else 0 := by
  rw [readAt, Ex.val_sum, sum_congr rfl (g := fun k => if k = a.val e then f k else 0) fun k m => by simp [free, hx k (Nat.le_of_lt_succ (mem_range.1 m))]]; simp
theorem val_stateAt {t : Cell} (lo : Low t.ixs) {first n j} (st : State (t.bits W e) first n j) (hw : first + n ≤ w) (n0 : 0 < n) : (stateAt t w first n).val W e = if e (states n) = j then 1 else 0 := by
  have pl (k) (m : k ∈ range n) : (planeAt t w (shift first (nth n))).val W (update e (nth n) k) = if k + 1 = j then 1 else 0 := by
    have := mem_range.1 m
    rw [← st.2 k this, planeAt, val_readAt (f := t.bits W e) (by simp) fun k _ => by simp [lo _ (anyPlane w), lo _ (nth n), Cell.bits]]; simp [show first + k ≤ w - 1 by omega]
  simp only [stateAt, Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_sum, Ex.val_tie, Ex.val_one, nth_top, Nat.sub_add_cancel n0, val_shift, val_var, update_self, val_num]
  rw [sum_congr rfl pl, sum_congr rfl (g := fun k => if k + 1 = j then if e (states n) = j then 1 else 0 else 0) fun k m => by rw [pl k m]; simp; split_ifs <;> omega]
  have := st.1
  rcases j with _ | j; · simp
  simp [show j < n by omega]
/-- The one-hots of the entry at these indices. -/
structure Hots (P : Setting) (W : World) (i : ℕ) (key : String) (at' : List ℕ) (h l p r : ℕ) : Prop extends Coded P (fun k => W ⟨.cell, i, key ++ "_codes"⟩ (k :: at')) h l p r where
  mantissas : ∀ x < 8, ∀ y < 16, W ⟨.cell, i, key ++ "_codes/" ++ "mantissa_states"⟩ (at' ++ [x, y]) = if x = P.upper h ∧ y = l then P.sign h else 0
  ranks : ∀ x ≤ P.code.ranks, W ⟨.cell, i, key ++ "_codes/" ++ "rank_states"⟩ (at' ++ [x]) = if x = r then 1 else 0
  below : P.total = true → ∀ x < 4, W ⟨.cell, i, key ++ "_codes/" ++ "below"⟩ (at' ++ [x]) = if x = p % 4 then 1 else 0
theorem abs_sign (P : Setting) (h) : |P.sign h| ≤ 1 := by rcases sign_cases P h with k | k | k <;> simp [k]
theorem stored_is {R : Rules} (small : ∀ i key l, 2 * |W ⟨.cell, i, key⟩ l| < prime) (H : R.Hold W) (he : Ok e) {key ixs} {y : Ex} (m : Ex.leaf ⟨.cell, i, key⟩ ixs - y ∈ R.zero) {z : ℤ} (hy : y.val W e = z) (hz : |z| ≤ 2 ^ 126) : W ⟨.cell, i, key⟩ (vals e ixs) = z :=
  eq_of_small (by simpa [hy] using (H e he).zero _ m) (small ..) hz
theorem hots_at (small : ∀ i key l, 2 * |W ⟨.cell, i, key⟩ l| < prime) (quarter : P.total = true → ∀ p ≤ 12, ∀ x < 4, W ⟨.data, 0, "link/quarter"⟩ [p, x] = truth (x = p % 4)) {s : Site} (lo : Low s.table.ixs) {key} (hk : key = 0 ∨ key = 10)
    (H : (hots P i s key).Hold W) (he : Ok e) : ∃ h l p r, Hots P W i s.table.table.key (vals e s.table.ixs) h l p r := by
  obtain ⟨h, l, p, r, c⟩ := laid_coded (P := P) (t := codes i s) (W := W) (e := e) ⟨fun x m => (H e he).zero x (List.mem_append_left _ m), fun x m => (H e he).bits x (List.mem_append_left _ m), nofun⟩
  have st (role) {first n j} (st : State ((codes i s).bits W e) first n j) (hw : first + n ≤ P.code.width) (n0 : 0 < n) (m : part i s role [states n] - stateAt (codes i s) P.code.width first n ∈ (hots P i s key).zero)
      (x) (hx : x ≤ n) : W ⟨.cell, i, s.table.table.key ++ "_codes/" ++ role⟩ (vals e s.table.ixs ++ [x]) = if x = j then 1 else 0 := by
    simpa [lo e (states n)] using stored_is small H (he.update (v := states n) hx) m (val_stateAt (t := codes i s) (j := j) lo (by unfold Cell.bits; rw [show (codes i s).ixs = s.table.ixs from rfl, lo e (states n) x (by simp)]; exact st) hw n0) (by split_ifs <;> simp)
  have K : P.code.highs ≤ P.code.width ∧ 15 ≤ P.code.highs ∧ P.code.highs ≤ 16 ∧ P.code.low + 15 ≤ P.code.width ∧ P.code.rank + P.code.ranks ≤ P.code.width ∧ 0 < P.code.ranks := by unfold Setting.code; split_ifs <;> decide
  have a := st _ c.high (by omega) (by omega) (List.mem_append_right _ (.head _))
  have b := st _ c.low (by omega) (by omega) (List.mem_append_right _ (.tail _ (.head _)))
  have sg (x) (m : x < 8) : W ⟨.cell, i, s.table.table.key ++ "_codes/" ++ "signed"⟩ (vals e s.table.ixs ++ [x]) = if x = P.upper h then P.sign h else 0 := by
    have v (z) : (readAt (states P.code.highs) (shift z (high key)) (part i s "high_states" [states P.code.highs])).val W (update e (high key) x) = if z + x = h then 1 else 0 := by
      have := c.high.1
      rw [val_readAt (f := fun k => if k = h then 1 else 0) (by simp [show 74 + key ≠ 88 by omega]) fun k m => by simpa [part, cell, lo _ (states _), lo _ (high key) _ (by simp; omega)] using a k m]
      simp only [val_shift, update_self, states_top]; split_ifs <;> omega
    have := stored_is small H (he.update (v := high key) (i := x) (by simp; omega)) (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))) (z := if x = P.upper h then P.sign h else 0) (by
      rw [Ex.val_sub, v, v]; have := c.high.1
      cases t : P.total <;> simp only [Setting.code, Setting.sign, Setting.upper, t, if_true, Bool.false_eq_true, if_false, First.code, Total.code] at this ⊢ <;> split_ifs <;> omega)
      (by have := abs_sign P h; split_ifs; omega; simp)
    simpa [lo _ (high key) _ (by simp; omega)] using this
  refine ⟨h, l, p, r, c, fun x m y m' => ?_, st _ c.rank (by omega) (by omega) (List.mem_append_right _ (.tail _ (.tail _ (.head _)))), fun t x m => ?_⟩
  · have lo' : vals (update (update e (high key) x) (low key) y) s.table.ixs = vals e s.table.ixs := by rw [lo _ _ _ (by simp; omega), lo _ _ _ (by simp; omega)]
    have := stored_is small H ((he.update (v := high key) (i := x) (by simp; omega)).update (v := low key) (i := y) (by simp; omega)) (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (z := if x = P.upper h ∧ y = l then P.sign h else 0) (by simp [part, cell, lo', sg x m, b y (by omega), ite_and]; split_ifs <;> rfl) (by have := abs_sign P h; split_ifs; omega; simp)
    simpa [lo'] using this
  · have q := c.power; have k : P.code.powers = 12 ∧ P.code.power + 12 ≤ P.code.width := by simp [Setting.code, t, Total.code]
    rw [k.1] at q; have := q.1
    have mem {a} (m : a ∈ _) : a ∈ (hots P i s key).zero := List.mem_append_right _ (List.mem_append_right _ ((if_pos t).symm ▸ m))
    have u := st _ q k.2 (by omega) (mem (.head _))
    have := stored_is small H (he.update (v := down key) (i := x) (by simp; omega)) (mem (.tail _ (.head _))) (z := if x = p % 4 then 1 else 0) (by
      rw [Ex.val_sum, sum_congr rfl (g := fun k => if k = p then truth (x = k % 4) else 0) fun k m' => by
        have := Nat.le_of_lt_succ (mem_range.1 m'); simp [datum, part, cell, lo _ (states _), lo _ (down key) _ (by simp; omega), show 77 + key ≠ 88 by omega, u k this, quarter t k this x m]]
      simp [truth, Nat.lt_succ_of_le this]) (by split_ifs <;> simp)
    simpa [lo _ (down key) _ (by simp; omega)] using this
end KL.Far
