-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TurnHolds.lean: the format's tables of turns follow the words, and weights without a menu get tables that pass. -/
import KL.TurnPick
import KL.Bf16TotalOnce
set_option exponentiation.threshold 900
namespace KL.Bf16.Whole
open Finset Function Spec Ends Nemotron Says Says.Fix
variable {X : Whole} {w : Tensors} {i : ℕ}
local notation "M" => (Thunk.mk fun _ => Frame.made (Whole.Z X))
theorem among_turn (h : X.fixed i) (j) : X.among i (turnKey j, each [X.Z.turn, pair, trig, half]) = let a : ℕ := if X.Z.bound ∧ j ≠ 0 then 2 else 4; ⟨i, turnKey j, each [X.Z.turn, pair, trig, half], -a, a, 52⟩ := by
  unfold turnKey; split <;> simp [among, turnSet, if_pos h, *]
theorem turn_mem (j) : (turnKey j, each [X.Z.turn, pair, trig, half]) ∈ shapes X.Z i := by unfold turnKey; split <;> simp [shapes]
/-- A total that is a small number in the field is that number. -/
theorem total_val {W : World} {j a e} (h : Among.Holds ⟨i, turnKey j, each [X.Z.turn, pair, trig, half], -(a : ℕ), a, 52⟩ W.weights) (s : a ≤ 4) (he : Ok e) : ∃ x : ℤ, |x| ≤ 2 ^ 55 ∧ (X.Z.total i j).val W e ≡ x [ZMOD prime] ∧
    numbers W.weights i (turnKey j) [e X.Z.turn, e pair, e trig, 0] + numbers W.weights i (turnKey j) [e X.Z.turn, e pair, e trig, 1] = x / 2 ^ 52 := by
  obtain ⟨x, a₁, b₁, c₁⟩ := counted_val h (he.update (v := half) (Nat.zero_le _)) (by simp)
  obtain ⟨y, a₂, b₂, c₂⟩ := counted_val h (he.update (v := half) le_rfl) (by simp)
  simp only [vals_each, List.map, update_self, update_other (u := X.Z.turn) (v := half) (by simp), update_other (u := pair) (v := half) (by simp), update_other (u := trig) (v := half) (by simp), half_top] at a₁ a₂ b₁ b₂
  refine ⟨x + y, by rw [abs_le]; omega, ?_, by rw [a₁, a₂]; push_cast; ring⟩
  rw [Frame.total, Ex.val_sum, half_top, sum_range_succ, sum_range_one]; exact c₁.add c₂
theorem Format.laid (F : X.Format w) (hi : i < X.Z.layers) (h : X.fixed i) : ∃ r < X.Z.rows.length, X.Z.Laid (numbers w i) r := by
  have S (j) := among_turn h j ▸ F.layer hi (turn_mem j)
  obtain ⟨-, W, D, rfl, R⟩ := F
  replace R := (R.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi))))).of_all (R := if X.fixed i then X.Z.turnRules i else {}) (by simp)
  rw [if_pos h] at R
  obtain ⟨r, lt, k⟩ := Frame.chosen h.1 (D.mono fun _ m => .tail _ (List.mem_append_left _ m)) R
  refine ⟨r, lt, fun t a p b c d j two => ?_⟩
  have o := ((ok_zero.update (v := X.Z.turn) (Nat.le_sub_one_of_lt a)).update (v := pair) (Nat.le_of_lt_succ b)).update (v := trig) (Nat.le_of_lt_succ d)
  obtain ⟨x, u, v, y⟩ := total_val (S j) (by split <;> omega) o
  have z := k j two _ o
  simp only [update_self, update_other (u := X.Z.turn) (v := trig) (by simp), update_other (u := pair) (v := trig) (by simp), update_other (u := X.Z.turn) (v := pair) (by simp)] at y z
  have := abs_le.1 (Frame.valueAt_le (Z := X.Z) X.Z.rows M j r t p c); rw [abs_le] at u
  have := zero_of_le (z.add v.dvd) (by omega) (by omega)
  rw [y, show x = X.Z.valueAt X.Z.rows M j r t p c by omega]
/-- **The tables of a layer under the menu follow the words of a row.** -/
theorem Format.turns (F : X.Format w) (hi : i < X.Z.layers) (a : X.Z.fixes ≠ []) (near : ¬(X.Z.bound ∧ X.Z.isFar i)) (ok : X.Z.turnsOk) (some : 0 < X.Z.turns) :
    ∃ r ∈ X.Z.rowOf (numbers w i), r ∈ X.Z.rows ∧ Turns r.position r.scale r.factor (numbers w i) X.Z.turns := let ⟨_, lt, h⟩ := F.laid hi ⟨a, near⟩; Frame.rowOf_turns a ok some lt h

/-! ## Weights exist -/
variable (X) in
def free : Whole := { X with Z := { X.Z with fixes := [] } }
variable (X) in
def pieced : Bool := X.Z.pieced fun j => if X.Z.bound ∧ j ≠ 0 then 2 else 4
variable (X) in
/-- The tables of a row of one's choice in each layer under the menu. -/
noncomputable def patched (row : ℕ → ℕ) (w : Tensors) : Tensors := fun i key l => if X.fixed i ∧ key ∈ ["turn_q", "turn_k"] then
  limbOf (Frame.pieceOf (X.Z.valueAt X.Z.rows M (if key = "turn_k" then 0 else 1) (row i) (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) (l.getD 3 0) % 2 ^ 16) (l.getD 4 0) else w i key l
theorem among_is (i s) : (X.among i s).layer = i ∧ (X.among i s).key = s.1 ∧ (X.among i s).ixs = s.2 := by unfold among; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem blank_free : X.free.blank = X.blank := by
  simp only [blank, sets, List.map_append, List.map_flatMap, List.map_map, comp_def, among_is]; rfl
theorem data_kind : ∀ q ∈ X.Z.turnData, q.1.kind = .data ∧ q.1.key ≠ "ends/odd" ∧ q.1.key ≠ "turn/hot" := List.forall_mem_map.2 fun q m => by
  unfold Frame.turnNames at m; split_ifs at m; cases m
  all_goals simp only [List.mem_cons, List.mem_map, List.mem_flatMap, List.not_mem_nil, or_false] at m
  · obtain ⟨_, -, rfl⟩ := m; simp
  rcases m with rfl | ⟨_, -, rfl | ⟨_, -, rfl | rfl⟩⟩ <;> simp
theorem turn_word {s} (m : s ∈ words X.Z i) (k : s.1 ∈ ["turn_q", "turn_k"]) : s = (turnKey 0, each [X.Z.turn, pair, trig, half]) ∨ s = (turnKey 1, each [X.Z.turn, pair, trig, half]) := by
  replace m : s ∈ shapes X.Z i ++ farShapes X.Z := (List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_ite_nil_right.1 m).2
  revert k; revert s; unfold shapes; split <;> simp [farShapes, turnKey, -Prod.forall, or_imp, forall_and]
theorem no_turn {s} (m : s ∈ lastShapes X.Z ++ X.endShapes) : s.1 ∉ ["turn_q", "turn_k"] := by revert s; simp [lastShapes, endShapes, -Prod.forall, or_imp, forall_and]
set_option maxHeartbeats 800000 in
/-- **Each choice of rows by layer has weights.** -/
theorem Format.fixedAt (F : X.free.Format w) (lax : X.Z.strict = (false, false, false)) (some : 0 < X.Z.turns) (k : X.pieced) {row} (lt : X.Z.fixes ≠ [] → ∀ i, row i < X.Z.rows.length) : ((∀ q ∈ X.sets, q.Holds (X.patched row w)) ∧ ∃ V : World, Based X.onceData V ∧ V.weights = X.patched row w ∧ (∀ i j, V ⟨.cell, i, "turn/hot"⟩ [0, j] = if j = row i then 1 else 0) ∧ X.once.Hold V) ∧ ∀ i key l, 2 * |X.patched row w i key l| < prime := by
  obtain ⟨S, W, D, rfl, R⟩ := F
  have small (i key l) : 2 * |X.patched row W.weights i key l| < prime := by
    unfold patched; split; swap; · exact D.small ..
    exact lt_trans (mul_lt_mul_of_pos_left (abs_limbOf (Nat.mod_lt _ (by norm_num)) _) two_pos) (by norm_num [prime_val])
  have cut {i} (h : X.fixed i) (j) (two : j < 2) {e} (he : Ok e) : Frame.splits ((if X.Z.bound ∧ j ≠ 0 then 2 else 4 : ℕ)) (X.Z.valueAt X.Z.rows M j (row i) (e X.Z.turn) (e pair) (e trig)) := by
    have := (of_decide_eq_true k h.1).2; have a : e X.Z.turn < X.Z.turns := Nat.lt_of_le_sub_one some (he _); have b : e pair ≤ 63 := he _; have c : e trig ≤ 1 := he _
    simp only [Frame.piecedBy, Frame.rowsSplit, Frame.columnsSplit, List.all_map, List.all_flatMap, List.all_eq_true, comp_def, id, Task.spawn, Bool.and_eq_true, List.mem_range] at this
    have := this j (by simp; omega) _ (lt h.1 i) (e pair) (by omega) _ a
    rw [Nat.cast_ite]; generalize e trig = y at c; interval_cases y; exacts [Frame.splits_of le_rfl this.1, Frame.splits_of le_rfl this.2]
  have turn {i} (h : X.fixed i) (j) (two : j < 2) (t p c u m) : X.patched row W.weights i (turnKey j) [t, p, c, u, m] = limbOf (Frame.pieceOf (X.Z.valueAt X.Z.rows M j (row i) t p c) u % 2 ^ 16) m := by
    interval_cases j <;> simp [patched, h, turnKey]
  have set {i} (h : X.fixed i) (j) (two : j < 2) : (X.among i (turnKey j, each [X.Z.turn, pair, trig, half])).Holds (X.patched row W.weights) := among_turn h j ▸ fun e he => by
    have := (of_decide_eq_true (cut h j two he)).1 (e half) (Nat.lt_succ_of_le (he _))
    exact ⟨_, this.1, this.2, fun m _ => by simp only [vals_each, List.map, List.cons_append, List.nil_append, turn h j two, Nat.mod_eq_of_lt this.1]⟩
  let V : World := fun n l => if n.kind = .weight then X.patched row W.weights n.layer n.key l else if n.key = "turn/hot" then if l = [0, row n.layer] then 1 else 0
    else if n.kind = .data ∧ n.key ≠ "ends/odd" then X.Z.turnAt X.Z.rows M n l else W n l
  have keep {Q : Rules} (h : Q.Hold W) (b : Q.bits = []) (c : ∀ n ∈ Q.names, (n.kind = .weight → ¬(X.fixed n.layer ∧ n.key ∈ ["turn_q", "turn_k"])) ∧ n.key ≠ "turn/hot" ∧ (n.kind = .data → n.key = "ends/odd")) : Q.Hold V :=
    h.congr b fun n m => funext fun l => by
      obtain ⟨x, y, z⟩ := c n m; simp only [V, patched, if_neg y]; split; swap; · exact if_neg fun u => u.2 (z u.1)
      rename_i u; rw [if_neg (x u), World.weights, ← u]
  have up (n f) : (Ex.upTo n f).names = (List.range n).flatMap fun k => (f k).names := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.names]
  have add (a b : Ex) : (a + b).names = a.names ++ b.names ∧ (a * b).names = a.names ++ b.names ∧ (a - b).names = a.names ++ b.names ∧ (1 : Ex).names = [] := ⟨rfl, rfl, rfl, rfl⟩
  have norm (i) {key} (m : key ∈ ["numbers1", "numbers2", "last/numbers"]) (h : (X.free.normOnce i key).Hold W) : (X.normOnce i key).Hold V := keep h rfl (by
    revert key; simp +contextual [normOnce, Rules.names, Rules.all, room, counted, up, add, Ex.names, or_imp, forall_and])
  have B : Based X.onceData V := ⟨fun n l => by
      simp only [V]; split_ifs; exacts [small .., by simp [prime_val], by simp [prime_val], by have := Frame.turnAt_le (Z := X.Z) X.Z.rows M n l; rw [prime_val]; omega, D.small ..],
    List.forall_mem_cons.2 ⟨fun l m => (show V _ l = W _ l by simp [V]).trans (D.data _ (.head _) l m), fun q m l _ => by
      rw [(lax_once lax).2, List.append_nil] at m
      obtain ⟨a, b⟩ := data_kind q m; obtain ⟨x, y, rfl⟩ := List.mem_map.1 m
      simp only at a b; simp [V, a, b]⟩⟩
  refine ⟨⟨fun q m => ?_, V, B, rfl, by simp [V], .all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨keep (R.of_all (.head _)) rfl ?_, List.forall_mem_map.2 fun i m => ?_⟩,
    List.forall_mem_cons.2 ⟨norm 0 (by simp) (R.of_all (by simp)), List.forall_mem_singleton.2 ((lax_once lax).1 ▸ fun _ _ => ⟨nofun, nofun, nofun⟩)⟩⟩)⟩, small⟩
  · have old {i s} (n : ¬(X.fixed i ∧ s.1 ∈ ["turn_q", "turn_k"])) (m : X.free.among i s ∈ X.free.sets) : (X.among i s).Holds (X.patched row W.weights) := by
      have e : X.among i s = X.free.among i s := by
        unfold among; refine if_congr .rfl rfl (if_ctx_congr .rfl (fun c => ?_) fun _ => rfl)
        rw [show X.turnSet i s.1 = X.free.turnSet i s.1 by unfold turnSet; rw [if_neg fun f => n ⟨f, c⟩, if_neg fun f : X.free.fixed i => f.1 rfl]; rfl]
      intro x o; simpa only [e, among_is, patched, if_neg n] using S _ m x o
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, a, m⟩ := List.mem_flatMap.1 m; obtain ⟨s, b, rfl⟩ := List.mem_map.1 m
      by_cases n : X.fixed i ∧ s.1 ∈ ["turn_q", "turn_k"]; swap; · exact old n (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, a, List.mem_map_of_mem b⟩))
      obtain rfl | rfl := turn_word b n.2
      exacts [set n.1 0 two_pos, set n.1 1 one_lt_two]
    obtain ⟨s, b, rfl⟩ := List.mem_map.1 m
    exact old (fun n => no_turn b n.2) (List.mem_append_right _ (List.mem_map_of_mem b))
  · simp +contextual [vocabularyOnce, Rules.names, counted, up, add, Ex.names, datum, or_imp, forall_and]
  have L := R.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem m)))
  refine .all (List.forall_mem_cons.2 ⟨norm i (by simp) (L.of_all (.head _)), List.forall_mem_cons.2 ⟨norm i (by simp) (L.of_all (.tail _ (.head _))), List.forall_mem_cons.2 ⟨keep (L.of_all (.tail _ (.tail _ (.head _)))) rfl ?_,
    List.forall_mem_cons.2 ⟨keep (L.of_all (.tail _ (.tail _ (.tail _ (.head _))))) rfl ?_, List.forall_mem_singleton.2 ?_⟩⟩⟩⟩)
  · simp +contextual [Rules.names, counted, up, add, Ex.names]
  · split; swap; · simp [Rules.names]
    unfold pins; split <;> simp +contextual [Rules.names, hearing, counted, Ex.names, or_imp, forall_and, *]
  split; swap; · exact fun _ _ => ⟨nofun, nofun, nofun⟩
  rename_i h
  refine Frame.row_meets (lt h.1 i) (B.mono fun _ m => .tail _ (List.mem_append_left _ m)) (fun k => by simp [V]) fun j two e he => ?_
  obtain ⟨x, -, v, y⟩ := total_val (W := V) (among_turn h j ▸ set h j two) (by split <;> omega) he
  obtain ⟨p, q⟩ := of_decide_eq_true (cut h j two he)
  have n (u) (lt : u < 2) : numbers V.weights i (turnKey j) [e X.Z.turn, e pair, e trig, u] = Spec.limbed (limbOf (Frame.pieceOf (X.Z.valueAt X.Z.rows M j (row i) (e X.Z.turn) (e pair) (e trig)) u)) / 2 ^ 133 := by
    rw [numbers_eq]; congr 3; funext m; exact (turn h j two ..).trans (by rw [Nat.mod_eq_of_lt (p u lt).1])
  rw [n 0 two_pos, n 1 one_lt_two, ← add_div, ← Int.cast_add, q, div_eq_div_iff (by positivity) (by positivity)] at y
  obtain rfl : x = X.Z.valueAt X.Z.rows M j (row i) (e X.Z.turn) (e pair) (e trig) := by norm_cast at y; omega
  exact v.symm.dvd
end KL.Bf16.Whole
