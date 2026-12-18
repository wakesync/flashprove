-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Reach
/- The format's reach for settings in integers, from two tests on names and axes. -/
open KL KL.Klv KL.Bridge KL.Spec KL.Ends
namespace Consts
theorem Axes.Reach.append {A : Axes} {R R' s} (a : A.Reach R s) (b : A.Reach R' []) : A.Reach (R ++ R') s :=
  ⟨(List.all_append ..).trans (by rw [a.1, b.1]; rfl), (List.all_append ..).trans (by rw [a.2, b.2]; rfl), (List.all_append ..).trans (by rw [a.3, b.3]; rfl), a.4⟩
theorem got {a : Array ℤ} {m : ℤ} (h : Ten.within a m) (p : 0 ≤ m) (i) : |a.getD i 0| ≤ m := by
  rw [Array.getD_eq_getD_getElem?]; cases e : a[i]?; · simpa using p
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.1 h _ (Array.mem_of_getElem? e))
theorem heads_small {Q : Ten.Heads} (i key hs) (a : Ten.within Q.scale (2 ^ 20)) (b : Ten.within Q.reach (2 ^ 41)) (c : Q.bits ≤ 41) : Small (Q.data i key hs) := by
  refine List.forall_mem_cons.2 ⟨⟨rfl, allIn_of (fun l => decide_eq_true ((got a (by norm_num) _).trans (by norm_num))) _⟩, List.forall_mem_singleton.2 ⟨rfl, allIn_of (fun l => decide_eq_true ?_) _⟩⟩
  have := got b (by norm_num) (KL.flat (tops hs) l); have k : (2 : ℤ) ^ (Q.bits + 4) ≤ 2 ^ 45 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p : (0 : ℤ) < 2 ^ (Q.bits + 4) := by positivity
  dsimp only; generalize Q.reach.getD _ 0 = x at *; generalize (2 : ℤ) ^ (Q.bits + 4) = y at *
  have := sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2; have := sq_nonneg x; rw [abs_le]; constructor <;> linarith
theorem ten_small {S : Ten.Settings} (ok : S.ok) (full : S.full) (none : ∀ i < S.layers.size, Ten.spreads S (i + 1) = []) : Small (Ten.onceData S) := by
  refine .append (List.forall_mem_singleton.2 ⟨rfl, allIn_of (fun l => by dsimp only; split_ifs <;> simp) _⟩) (List.forall_mem_flatMap.2 fun i m => ?_)
  replace m := List.mem_range.1 m; simp only [Ten.Settings.full, Bool.and_eq_true] at full
  have a : (S.block (i + 1)).ok S := by
    refine Array.all_eq_true_iff_forall_mem.1 (of_decide_eq_true ok).2.2.2.2.2.1 _ ?_
    simp [Ten.Settings.block, m]
  replace a := (of_decide_eq_true a).1; have b := ((of_decide_eq_true full.1.1).2.2 i m).1; have c := (of_decide_eq_true full.2).2.2 i m
  rw [none i m]
  exact Small.append (.append (heads_small _ _ _ (of_decide_eq_true a.1).1 (of_decide_eq_true b.1).2.1 (of_decide_eq_true c.1).1) (heads_small _ _ _ (of_decide_eq_true a.2.1).1 (of_decide_eq_true b.2.1).2.1 (of_decide_eq_true c.2.1).1)) nofun
/-- The layout has these tensors, with just these axes. -/
def Exact (s : Shapes) (laid : List Entry) : Prop := ∀ q ∈ s, ∃ x ∈ freed laid, x.n = ⟨.weight, q.1, q.2.1⟩ ∧ tops x.axes = q.2.2
def byLayer (n : ℕ) (s : Shapes) : Axes := (List.range n).map fun i => (i, (s.filter (·.1.beq i)).map (·.2))
theorem Exact.lie {s laid} (h : Exact s laid) (n) : (byLayer n s).Lie laid := List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun q m =>
  Nat.eq_of_beq_eq_true (List.mem_filter.1 m).2 ▸ h q (List.mem_filter.1 m).1
def tenShapes (S : Ten.Settings) : Shapes := (0, "embedding/lines", [S.dims.lines - 1, S.dims.width - 1]) :: (0, "head/lines", [S.dims.lines - 1, S.code.features * S.code.columns - 1]) ::
  (List.range S.layers.size).flatMap fun i => (Ten.ranges S (i + 1)).map fun r => (i + 1, r.key, tops r.axes)
def setShapes (sets : List Among) : Shapes := sets.map fun q => (q.layer, q.key, q.ixs.map Spec.Ix.top ++ [3])
/-- The first conjunct of pairOnto, but for tidy. -/
def Reaches (laid : List Entry) (b : Branch) (sets : List Among) : Prop := withinAxes laid b.once sets ∧ (b.onceData.map (·.1)).Nodup ∧ Small b.onceData
def endNames : List Nm := ["ends/used", "ends/past", "ends/later", "ends/ones"].map (⟨.data, 0, ·⟩)
/-- What is tested of settings without their angles. -/
structure TenTests (A : Axes) (S : Ten.Settings) : Prop where
  body : A.Reach (Ten.once S) []
  ends : A.Reach (Ends.Model.ofTen S).once []
  apart : ((Ten.onceData S).map (·.1) ++ endNames).Nodup
  none : ∀ i < S.layers.size, Ten.spreads S (i + 1) = []
  used : (Ten.blank S).all (·.1.key != "unused") = true ∧ 0 < S.dims.tokens ∧ S.dims.tokens ≤ 2 ^ 20
theorem ten_once (S B) {q : Manner} (h : q.heats = 0) (c : B.cards = 8) : ((Ends.Model.ofTen S).at B q).once = (Ends.Model.ofTen S).once := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := q; cases h; obtain ⟨⟩ := B; cases c; rfl
theorem every_once (S P n B) {q : Manner} (h : q.heats = 0) : ((Ends.Model.ofEvery S P n).at B q).once = (Ends.Model.ofTen S).once := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := q; cases h; rfl
variable {A : Axes} {S laid} (t : TenTests A S) (lie : A.Lie laid) (ok : S.ok) (full : S.full) {B : Batch} {q : Manner} (h : q.heats = 0)
include t lie ok full h
theorem ten_reaches (c : B.cards = 8) : Reaches laid ((Ends.Model.ofTen S).at B q).player.branch [] :=
  ⟨(t.body.append (ten_once S B h c ▸ t.ends)).within_axes lie, (List.map_append ..).symm ▸ t.apart, .append (ten_small ok full t.none) (ends_small _)⟩
theorem every_reaches (P n) : Reaches laid ((Ends.Model.ofEvery S P n).at B q).player.branch [] :=
  ⟨(t.body.append (every_once S P n B h ▸ t.ends)).within_axes lie, (List.map_append ..).symm ▸ t.apart, .append (ten_small ok full t.none) (ends_small _)⟩
end Consts
