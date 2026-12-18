-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TurnPick.lean: what the rules on tables of turns force, what meets them, and what the menu's numbers are. -/
import KL.TurnRules
namespace KL.Bf16.Frame
open Finset Function Spec Nemotron Says Says.Fix
variable {Z : Frame} {W : World} {i : ℕ} {e : Env}
local notation "M" => (Thunk.mk fun _ => made Z)
theorem turnAt_le (rows T n l) : |Z.turnAt rows T n l| ≤ 2 ^ 55 := by unfold turnAt; dsimp only; split_ifs <;> first | assumption | simp
theorem valueAt_le (rows T j r t p k) : |Z.valueAt rows T j r t p k| ≤ 2 ^ 55 := by
  unfold valueAt valueBy; cases rows[r]? <;> simp only [Option.elim]; · simp
  split_ifs <;> first | exact turnAt_le .. | simp
theorem few : Z.rows.length ≤ 1024 := by simp [rows, rowsOf]
theorem datum (D : Based Z.turnData W) {n vs} (m : (n, vs) ∈ Z.turnNames) (he : Ok e) : W n (vs.map e) = Z.turnAt Z.rows M n (vs.map e) := D.data _ (List.mem_map_of_mem m) _ (Ok.tops he vs)
theorem kind_at {j r} (m : r ∈ Z.rows) (c : r.position ≠ .none) : (Z.kinds j).idxOf (kindOf j r) < (Z.kinds j).length :=
  List.idxOf_lt_length_of_mem (List.mem_eraseDups.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨m, by simpa⟩)))
theorem lone_value (b : Z.lone) {j t p k} : Z.valueAt Z.rows M j 0 t p k = Z.turnAt Z.rows M ⟨.data, j, "turn/table"⟩ [t, p, k] := by
  obtain ⟨a, b⟩ := of_decide_eq_true b; obtain ⟨r, a⟩ := List.length_eq_one_iff.1 a
  have c := b r (a ▸ .head _)
  simp [valueAt, valueBy, tableAt, kinds, a, c, List.eraseDups_cons]
/-- Under a pick of row r, and of spare rows, a rule says that the total is the row's number. -/
theorem rule_val (a : Z.fixes ≠ []) (b : ¬Z.lone) (D : Based Z.turnData W) {r} (lt : r < Z.rows.length) (hot : ∀ k < Z.rows.length, W ⟨.cell, i, "turn/hot"⟩ [0, k] = if k = r then 1 else 0) {j} (two : j < 2) (he : Ok e) :
    (Z.turnRule i j).val W e = (Z.total i j).val W e - Z.valueAt Z.rows M j r (e Z.turn) (e pair) (e trig) := by
  have pick {n vs} (m : (n, Z.menu :: vs) ∈ Z.turnNames) (k : n.key ≠ "turn/table") (o : ∀ v ∈ vs, v ≠ Z.menu) : (Z.picked i n (Z.menu :: vs)).val W e = Z.turnAt Z.rows M n (r :: vs.map e) := by
    have v (x) (m' : x ≤ Z.menu.top) : W n (x :: vs.map e) = Z.turnAt Z.rows M n (x :: vs.map e) := by
      simpa [List.map_congr_left fun v m => update_of_ne (o v m) x e] using datum D m (he.update m')
    rw [picked, Ex.val_sum, sum_eq_single_of_mem r (by simp; omega) fun x m' n => ?_] <;> simp only [Ex.val_mul, Ex.val_leaf, vals_each, List.map_cons, update_self, Frame.hot, vals_cons, vals_nil, Ix.val_num, Ix.val_one,
      List.map_congr_left fun v m => update_of_ne (o v m) _ e]
    · rw [hot r lt, if_pos rfl, mul_one, v r (by simp; omega)]
    by_cases c : x < Z.rows.length; · rw [hot x c, if_neg n, mul_zero]
    rw [v x (Nat.le_of_lt_succ (mem_range.1 m'))]; simp [turnAt, k, List.getElem?_eq_none (not_lt.1 c)]
  obtain ⟨s, u⟩ := named a b two
  have side (k) : (j + 2 * k) % 2 = j ∧ (j + 2 * k) / 2 = k := by omega
  rw [turnRule, Ex.val_sub, Ex.val_sub, sub_sub, Ex.val_upTo, Ex.val_mul, sum_congr rfl fun k m => by rw [Ex.val_mul, pick (u k (mem_range.1 m)).1 (by simp) (by simp), Ex.val_leaf, vals_each, datum D (u k (mem_range.1 m)).2 he],
    show Z.picked i _ (Z.stillAxes j) = Z.picked i _ (Z.menu :: _) from rfl, pick s (by simp) (by split <;> simp [menu, turn])]
  congr 1; simp only [valueAt, valueBy, tableAt, List.getElem?_eq_getElem lt, Option.elim, Ex.val_tie, val_var, val_num, List.map_cons, List.map_nil]
  have uses (k) : Z.turnAt Z.rows M ⟨.data, j + 2 * k, "turn/uses"⟩ [r] = if Z.rows[r].position ≠ .none ∧ (Z.kinds j).idxOf (kindOf j Z.rows[r]) = k then 1 else 0 := by
    simp only [turnAt, side, String.reduceEq, if_true, if_false, List.getD_cons_zero, List.getElem?_eq_getElem lt, Option.elim]; split_ifs <;> simp_all
  simp only [uses]; by_cases c : Z.rows[r].position = .none
  · simp only [c, ne_eq, not_true, false_and, if_false, zero_mul, sum_const_zero, zero_add, apply_ite (List.map e), List.map_cons, List.map_nil]; split <;> simp
  have k := kind_at (j := j) (List.getElem_mem lt) c
  rw [sum_eq_single_of_mem _ (mem_range.2 k) fun x m n => by rw [if_neg, zero_mul]; exact fun h => n h.2.symm, if_pos ⟨c, rfl⟩, if_pos c, one_mul,
    show Z.turnAt Z.rows M ⟨.data, j, "turn/still"⟩ _ = 0 by simp [turnAt, lt, c], mul_zero, add_zero]
/-- **The rules force a row.** -/
theorem chosen (a : Z.fixes ≠ []) (D : Based Z.turnData W) (R : (Z.turnRules i).Hold W) : ∃ r < Z.rows.length, ∀ j < 2, ∀ e, Ok e → prime ∣ (Z.total i j).val W e - Z.valueAt Z.rows M j r (e Z.turn) (e pair) (e trig) := by
  rw [turnRules, if_neg a] at R; split at R <;> rename_i b
  · refine ⟨0, by have := (of_decide_eq_true b).1; omega, fun j two e he => ?_⟩
    have := (R e he).zero _ (List.mem_map_of_mem (a := j) (by simp; omega))
    rwa [Ex.val_sub, Ex.val_leaf, vals_each, datum D (by simp [turnNames, a, b]; omega) he, List.map, List.map, List.map, List.map, ← lone_value b] at this
  have n := few (Z := Z)
  have B : Bits (W ⟨.cell, i, "turn/hot"⟩ [0, ·]) Z.rows.length := fun k m => by have := (R _ (ok_zero.update (v := Z.menu) (i := k) (by simp; omega))).within _ (.head _); simp at this ⊢; omega
  have z := (R _ ok_zero).zero _ (.head _)
  rw [Ex.val_sub, picked, Ex.val_sum, ← sum_subset (s₁ := range Z.rows.length) (by simp; omega) fun x m o => by
    rw [Ex.val_mul, Ex.val_leaf, vals_each, datum D (by simp [turnNames, a, b]) (ok_zero.update (Nat.le_of_lt_succ (mem_range.1 m)))]; simp [turnAt, List.getElem?_eq_none (by simpa using o : Z.rows.length ≤ x)], sum_congr rfl fun x m => by
    rw [Ex.val_mul, Ex.val_leaf, vals_each, datum D (by simp [turnNames, a, b]) (ok_zero.update (by simp at m ⊢; omega)), show Z.turnAt .. = 1 by simp [turnAt, mem_range.1 m], one_mul]] at z
  simp only [hot, Ex.val_leaf, vals_cons, vals_nil, Ix.val_num, Ix.val_one, update_self, Ex.val_one] at z
  have := B.sum
  obtain ⟨r, lt, k⟩ := B.one_hot (by have := zero_of_le z (by simp at this ⊢; omega) (by simp at this ⊢; omega); omega)
  exact ⟨r, lt, fun j two e he => rule_val a b D lt k two he ▸ (R e he).zero _ (by interval_cases j <;> simp)⟩
/-- Each row meets them. -/
theorem row_meets {r} (lt : r < Z.rows.length) (D : Based Z.turnData W) (hot : ∀ k, W ⟨.cell, i, "turn/hot"⟩ [0, k] = if k = r then 1 else 0)
    (h : ∀ j < 2, ∀ e, Ok e → prime ∣ (Z.total i j).val W e - Z.valueAt Z.rows M j r (e Z.turn) (e pair) (e trig)) : (Z.turnRules i).Hold W := fun e he => by
  unfold turnRules; split_ifs with a b; · exact ⟨nofun, nofun, nofun⟩
  · refine ⟨List.forall_mem_map.2 fun j m => ?_, nofun, nofun⟩
    have two : j < 2 := by simp at m; omega
    obtain rfl : r = 0 := by have := (of_decide_eq_true b).1; omega
    rw [Ex.val_sub, Ex.val_leaf, vals_each, datum D (by simp [turnNames, a, b]; omega) he, List.map, List.map, List.map, List.map, ← lone_value b]; exact h j two e he
  refine ⟨List.forall_mem_cons.2 ⟨?_, by simp only [List.forall_mem_cons, rule_val a b D lt (fun k _ => hot k) two_pos he, rule_val a b D lt (fun k _ => hot k) one_lt_two he]; exact ⟨h 0 two_pos e he, h 1 one_lt_two e he, nofun⟩⟩, nofun,
    List.forall_mem_singleton.2 (by have : e (Axis.limb 1) = 0 := Nat.le_zero.1 (he _); simp [this, hot]; split <;> simp)⟩
  rw [Ex.val_sub, picked, Ex.val_sum, sum_eq_single_of_mem r (by simp; omega) fun x _ n => by simp [Frame.hot, hot, n], Ex.val_mul, Ex.val_leaf, vals_each, datum D (by simp [turnNames, a, b]) (he.update (by simp; omega))]
  simp [Frame.hot, hot, turnAt, lt]
/-- **The menu's numbers are those of the row's words.** -/
theorem value_ok (a : Z.fixes ≠ []) (ok : Z.turnsOk) {r} (lt : r < Z.rows.length) {t p k} (h : t < Z.turns ∧ p < 64 ∧ k < 2) : let x := Z.rows[r]; let y := if k = 0 then Real.cos (t * angle p x.position) else Real.sin (t * angle p x.position)
    Z.valueAt Z.rows M 0 r t p k / 2 ^ 52 = rounded y ∧ Z.valueAt Z.rows M 1 r t p k / 2 ^ 52 = rounded ((x.gain p).val * later t x.factor * y) := by
  obtain ⟨-, tables, stills⟩ := of_decide_eq_true ok a
  intro x y; have m : x ∈ Z.rows := List.getElem_mem lt
  simp only [valueAt, valueBy, tableAt, List.getElem?_eq_getElem lt, Option.elim]; by_cases c : x.position = .none
  · have e : y = if k = 0 then 1 else 0 := by simp [y, c, angle]
    simp only [show Z.rows[r].position = .none from c, ne_eq, not_true, if_false, e]; split; swap; · simp [rounded_zero]
    refine ⟨by simp [turnAt, lt, show Z.rows[r].position = .none from c, rounded_one]; norm_num, ?_⟩
    have s : x.stepOf ((r :: if Z.moving 1 then [t] else []).getD 1 0) = x.stepOf t := by
      split; rfl; rename_i n; rw [Row.stepOf, Row.stepOf, show x.factor = none by simp [moving] at n; exact n x m]; rfl
    have l : x.stepOf t < x.stepOf Z.turns + 1 := by unfold Row.stepOf; cases x.factor; exacts [one_pos, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))]
    obtain ⟨n, o⟩ := Option.isSome_iff_exists.1 (stills _ (List.mem_map_of_mem m) (numberOf (x.gain 0 * x.lateTerm (x.stepOf t))) (by simp [stillOf]; exact ⟨_, Nat.le_of_lt_succ l, rfl⟩))
    have v := number_ok o
    rw [mul_one, show (x.gain p).val = (x.gain 0).val by simp [Row.gain, c, lift], ← Row.late_val, ← Re.val_mul, v.1]
    simp only [turnAt, String.reduceEq, if_false, List.getD_cons_zero, List.getElem?_eq_getElem lt, Option.elim, show Z.rows[r].position = .none from c, ne_eq, not_true, Nat.one_mod, one_ne_zero]
    rw [show Row.stepOf Z.rows[r] _ = _ from s, show Option.getD _ 0 = n by simp [made, Thunk.get, lt, stillOf, l, x, show numberOf (Row.gain Z.rows[r] 0 * Row.lateTerm Z.rows[r] (Row.stepOf Z.rows[r] t)) = _ from o], if_pos v.2]
  have tab (j) (two : j < 2) : Z.turnAt Z.rows M ⟨.data, j + 2 * (Z.kinds j).idxOf (kindOf j x), "turn/table"⟩ [t, p, k] / 2 ^ 52 = rounded ((if j = 0 then .num 1 else Row.gain ⟨x.position, (kindOf j x).2, 1, none⟩ p : Re).val * y) := by
    have i := kind_at (j := j) m c
    have e : (((made Z).tables.getD j []).getD ((Z.kinds j).idxOf (kindOf j x)) #[]) = tableOf Z.turns j (kindOf j x) := by interval_cases j <;> simp [made, i]
    obtain ⟨n, o⟩ := Option.isSome_iff_exists.1 (tables _ (List.mem_map_of_mem (a := j) (by simp; omega)) _ (List.mem_map_of_mem (List.getElem_mem i)) _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.2 h.2.1))))
    rw [List.getElem_idxOf] at o
    have v := columnOf_ok o h.1 h.2.2; rw [angle_val] at v
    simp only [turnAt, if_true, show ∀ k, (j + 2 * k) % 2 = j by omega, show ∀ k, (j + 2 * k) / 2 = k by omega, Thunk.get, e, List.getD_cons_zero, List.getD_cons_succ]
    rw [show Option.getD _ #[] = n by simp [tableOf, h.2.1, Task.spawn, show columnOf .. = _ from o], if_pos v.2]; exact v.1.symm
  obtain ⟨l, -, z⟩ := List.mem_map.1 m; have q := (Row.read_known (Z.fixes.drop (23 * l))).2; rw [z] at q; obtain ⟨b, f⟩ := q c
  rw [if_pos c, if_pos c]
  exact ⟨by simpa [Re.val] using tab 0 two_pos, by simpa [f, Fix.later, x, kindOf, Row.gain, b] using tab 1 one_lt_two⟩
theorem laid_turns (a : Z.fixes ≠ []) (ok : Z.turnsOk) {w r} (lt : r < Z.rows.length) (h : Z.Laid w r) : let x := Z.rows[r]; Turns x.position x.scale x.factor w Z.turns := by
  intro x; obtain ⟨l, -, z⟩ := List.mem_map.1 (List.getElem_mem lt)
  refine ⟨by have := (Row.read_known (Z.fixes.drop (23 * l))).1; rwa [z] at this, x.boost / √x.head, by unfold Row.scale; split <;> simp [*], fun t u p v k two => ?_⟩
  have := value_ok a ok lt ⟨u, v, two⟩; simp only [Row.gain_val] at this
  exact ⟨(h t u p v k two 0 two_pos).trans this.1, (h t u p v k two 1 one_lt_two).trans this.2⟩
theorem rowOf_turns (a : Z.fixes ≠ []) (ok : Z.turnsOk) (some : 0 < Z.turns) {w r} (lt : r < Z.rows.length) (h : Z.Laid w r) : ∃ x ∈ Z.rowOf w, x ∈ Z.rows ∧ Turns x.position x.scale x.factor w Z.turns := by
  obtain ⟨-, _, -, t⟩ := laid_turns a ok lt h
  obtain ⟨s, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := (Z.LaidBy Z.rows M w ·)).2 ⟨r, List.mem_range.2 lt, decide_eq_true h⟩)
  have l := List.mem_range.1 (List.mem_of_find?_eq_some f)
  refine ⟨Z.rows[s], ?_, List.getElem_mem l, laid_turns a ok l (show Z.LaidBy _ _ w s by simpa using List.find?_some f)⟩
  rw [rowOf, if_pos (by simpa [rounded_one] using (t 0 some 0 (by omega) 0 two_pos).1), rowBy, f]; exact List.getElem?_eq_getElem l
end KL.Bf16.Frame
