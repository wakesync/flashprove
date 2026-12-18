-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarFitted.lean: the format gives what the total program's body needs. After KL/Bf16TotalOnce. -/
import KL.FarFillBody
import KL.FarRows
import KL.Bf16TotalOnce
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Bf16
open Nemotron (each)
variable {X : Whole} {w : Tensors} {e : Env} {i : ℕ}

theorem Setting.ok.bound {P : Setting} {Z B} (h : P.ok Z B) : Z.bound := h.2.2.2.2.2.2.2.2.2.2.2
def Allowed (key : String) (x : ℚ) : Prop := |x| ≤ (if key = "turn_q" ∨ key = "heat" then 2 else if key = "turn_k" then 7 else 2 ^ 128) ∧ Grid (if key = "turn_q" then 117 else if key = "heat" then 16 else 133) x
open Classical in
/-- The numbers, with 0 for those that no format allows. -/
noncomputable def allowed (T : Tensors) (i : ℕ) : Bf16.Layer := fun key l => if Allowed key (numbers T i key l) then numbers T i key l else 0
theorem allowed_is (key l) : Allowed key (allowed w i key l) := by unfold allowed; split_ifs; exacts [‹_›, ⟨by split_ifs <;> simp, 0, by simp⟩]
theorem allowed_short (key l) : Short (allowed w i key l) := by have := allowed_is (w := w) (i := i) key l; unfold Allowed at this; split_ifs at this <;> exact ⟨this.2.mono, this.1.trans (by norm_num)⟩
theorem among_allowed (ok : X.Z.width < 2 ^ 14) (bound : X.Z.bound) {s} (h : (X.near.among i s).Holds w) (he : Ok e) : allowed w i s.1 (vals e s.2) = numbers w i s.1 (vals e s.2) := by
  refine if_pos ?_
  have le := Bf16.Whole.among_le (X := X.near) ok h he
  unfold Allowed
  by_cases a : s.1 = "turn_q"
  · obtain ⟨u, hq, hu⟩ : ∃ u, X.near.turnSet i "turn_q" = (2, u) ∧ u ≤ 117 := by unfold Bf16.Whole.turnSet; simp only [show X.near.Z.bound = true from bound]; split_ifs <;> simp_all
    simp only [Bf16.Whole.among, a, List.mem_cons, String.reduceEq, List.not_mem_nil, or_false, true_or, if_true, if_false, hq] at h ⊢
    obtain ⟨x, g, -⟩ := counted_val (W := fun n => w n.layer n.key) h he (by simp only; omega); have := h.number he
    exact ⟨abs_le.2 (by exact_mod_cast this), Grid.mono ⟨x, g⟩ hu⟩
  by_cases b : s.1 = "heat"
  · simp only [Bf16.Whole.among, b, List.mem_cons, String.reduceEq, List.not_mem_nil, or_false, or_true, if_true, if_false] at h ⊢
    obtain ⟨x, g, -⟩ := counted_val (W := fun n => w n.layer n.key) h he (by simp); have := h.number he
    exact ⟨abs_le.2 (by exact_mod_cast this), x, g⟩
  simp only [a, b, false_or, if_false, List.mem_cons, List.not_mem_nil, or_false] at le ⊢; exact ⟨le, _, rfl⟩
namespace Whole.Format
variable (F : X.Format w) (ok : X.K.ok X.Z X.B)
include F ok
theorem normal {key} (h : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") (m : (X.near.among i (key, each [number, Bf16.piece])).Holds w) : Normal X.Z (allowed w i key) := by
  have n := F.norms ok.1.2.1 h; have z : ((X.Z.width - 1 : ℕ) : ℚ) = X.Z.width - 1 := Nat.cast_pred ok.1.1
  have p (k) (hk : k ≤ 1) : ∑ j ∈ range 4, allowed w i key [k, j] = ∑ j ∈ range 4, numbers w i key [k, j] := sum_congr rfl fun j hj => by
    simpa using among_allowed ok.1.2.1 ok.bound m ((ok_zero.update (v := number) hk).update (v := Bf16.piece) (Nat.le_of_lt_succ (mem_range.1 hj)))
  rw [Bf16.Normal, p 0 zero_le_one, p 1 le_rfl]
  exact ⟨fun _ => allowed_short .., ⟨n.1, by linarith [n.2.1]⟩, n.2.2.1, by linarith [n.2.2.2]⟩
/-- A head hears no source or one. -/
theorem sources (hi : i < X.Z.layers) {h} (hh : h < X.Z.heads) : (∀ k < X.Z.sources, numbers w i "heard" [h, k] = 0) ∨ ∃ g < X.Z.sources, ∀ k < X.Z.sources, numbers w i "heard" [h, k] = if k = g then 1 else 0 := by
  have few : 0 < X.Z.sources ∧ X.Z.sources < 2 ^ 100 := ⟨ok.1.2.2.2.2.1, ok.2.2.2.1.trans_lt (by norm_num)⟩
  obtain ⟨g, m, k⟩ := Bf16.Whole.Format.sources (X := X.near) F hi few hh
  exact (Bf16.Whole.Format.heard (X := X.near) F hi ok.bound few hh).symm.imp And.left fun u => ⟨g, m, fun j l => (u j l).trans (k j l)⟩
theorem fitted : Fitted X.Z w (allowed w) := by
  have last : (X.near.among 0 ("last/numbers", each [number, Bf16.piece])).Holds w := F.last (.head _)
  refine ⟨fun i hi => ?_, F.normal ok (key := "last/numbers") (.inr ⟨rfl, rfl⟩) last, fun e he => by simpa only using among_allowed ok.1.2.1 ok.bound last he⟩
  have t (q) (m : q ∈ shapes X.Z i) (e) (he : Ok e) := among_allowed ok.1.2.1 ok.bound (F.read hi ok.bound m) he
  have bit (key) (m : (key, each [number, Bf16.piece]) ∈ shapes X.Z i) (k : X.near.among i (key, each [number, Bf16.piece]) = ⟨i, key, each [number, Bf16.piece], 0, 1, 0⟩) : allowed w i key [0, 0] = 0 ∨ allowed w i key [0, 0] = 1 := by
    have l := F.read hi ok.bound m; rw [k] at l
    have := l.bit ok_zero ⟨rfl, rfl, rfl⟩; have u := t _ m _ ok_zero
    simp at this u; rw [u, numbers_eq]
    rcases this with c | c <;> simp [c]; norm_num
  have a (key l) := allowed_is (w := w) (i := i) key l
  have n {key} (k : key = "numbers1" ∨ key = "numbers2") := F.normal ok (.inl ⟨hi, k⟩) (F.layer hi (s := (key, each [number, Bf16.piece])) (by rcases k with rfl | rfl <;> simp [Bf16.shapes]))
  refine ⟨⟨⟨⟨allowed_short, fun l => ⟨(a "turn_q" l).1.trans (by norm_num), by simpa using (a "turn_k" l).1⟩, ⟨n (.inl rfl), n (.inr rfl)⟩⟩,
    fun l => by simpa [Allowed] using a "turn_q" l, fun l => by simpa [Allowed] using a "heat" l, fun h hh => ?_, bit "far" (by simp [shapes, farShapes]) (by simp [Bf16.Whole.among])⟩, fun k => bit "dense" (by simp [shapes, Bf16.shapes, k]) (by simp [Bf16.Whole.among])⟩, t⟩
  have u (g) (m : g < X.Z.sources) : allowed w i "heard" [h, g] = numbers w i "heard" [h, g] := by
    simpa using t ("heard", each [X.Z.head, X.Z.source]) (by simp [shapes, farShapes]) _ ((ok_zero.update (v := X.Z.head) (Nat.le_sub_one_of_lt hh)).update (v := X.Z.source) (Nat.le_sub_one_of_lt m))
  exact (F.sources ok hi hh).imp (fun k g m => (u g m).trans (k g m)) fun ⟨g, m, k⟩ => ⟨g, m, fun j l => (u j l).trans (k j l)⟩
end Whole.Format
end KL.Far
