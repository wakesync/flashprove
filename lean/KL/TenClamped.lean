-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenClamped.lean: a mark is 0 just if no clamp took off half of what it holds. -/
import KL.TenLimits
namespace KL.Spec
open Finset Function
variable {e : Env} {vs : List Var} {f : Env → ℤ}
theorem places {B : ℤ} {y : ℕ → ℤ} (n) (h : ∀ j < n, |y j| ≤ B - 1) : |∑ j ∈ range n, B ^ j * y j| ≤ B ^ n - 1 ∧ (∑ j ∈ range n, B ^ j * y j = 0 → ∀ j < n, y j = 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun j m => h j (by omega)
    have l := h n (by omega); have p : 0 < B ^ n := pow_pos (by have := abs_nonneg (y n); omega) n
    rw [sum_range_succ]; refine ⟨(abs_add_le ..).trans ?_, fun z j m => ?_⟩
    · rw [abs_mul, abs_of_pos p, pow_succ]; nlinarith
    have : y n = 0 := by_contra fun k => by
      rw [eq_neg_of_add_eq_zero_left z, abs_neg, abs_mul, abs_of_pos p] at a; have := Int.one_le_abs k; nlinarith
    exact (Nat.lt_succ_iff_lt_or_eq.1 m).elim (b (by simpa [this] using z) j) (· ▸ this)
/-- e' but for the axes outside vs. -/
def inside (vs : List Var) (e e' : Env) : Env := fun v => if v ∈ vs then e' v else e v
theorem inside_cons {v} (e') : inside (v :: vs) e e' = inside vs (update e v (e' v)) e' := funext fun u => by by_cases u = v <;> by_cases u ∈ vs <;> simp [inside, *]
theorem summed_digits {b : ℤ} (nd : vs.Nodup) (h : ∀ e, Ok e → |f e| ≤ b - 1) (he : Ok e) : let y := summed vs (fun e => b ^ (radix vs).val e * f e) e
    |y| ≤ b ^ volume (tops vs) - 1 ∧ (y = 0 → ∀ e', Ok e' → f (inside vs e e') = 0) := by
  induction vs generalizing e with
  | nil => simpa [summed, volume, tops] using ⟨Int.lt_of_le_sub_one (h e he), fun z _ _ => z⟩
  | cons v vs ih =>
    have k (j) (m : j < v.top + 1) := ih (List.nodup_cons.1 nd).2 (he.update (v := v) (Nat.le_of_lt_succ m))
    have s (j) : summed vs (fun e => b ^ (radix (v :: vs)).val e * f e) (update e v j) = (b ^ volume (tops vs)) ^ j * summed vs (fun e => b ^ (radix vs).val e * f e) (update e v j) :=
      summed_rel (P := (· v = j)) (R := fun x y => x = _ * y) (fun _ _ _ h => by rw [mul_sum]; exact sum_congr rfl fun j m => h j (mem_range.1 m))
        (fun e p u m _ _ => by rwa [update_of_ne fun x : v = u => (List.nodup_cons.1 nd).1 (x ▸ m)]) (fun e p => by rw [val_radix_cons, p, pow_add, pow_mul, mul_assoc]) (update_self ..)
    have := places (v.top + 1) fun j m => (k j m).1
    simp only [summed, s]; rw [tops_cons, volume_cons, mul_comm (v.top + 1), pow_mul]
    exact ⟨this.1, fun z e' p => inside_cons e' ▸ (k _ (Nat.lt_succ_of_le (p v))).2 (this.2 z _ (Nat.lt_succ_of_le (p v))) e' p⟩
theorem summed_zero (h : ∀ e, 0 ≤ f e) (z : summed vs f e = 0) (e') (p : Ok e') : f (inside vs e e') = 0 := by
  have pos (vs e) : 0 ≤ summed vs f e := by induction vs generalizing e with | nil => exact h e | cons _ _ ih => exact sum_nonneg fun _ _ => ih _
  induction vs generalizing e with
  | nil => exact z
  | cons v vs ih => exact inside_cons e' ▸ ih ((sum_eq_zero_iff_of_nonneg fun _ _ => pos ..).1 z _ (mem_range.2 (Nat.lt_succ_of_le (p v))))
theorem Tally.of_zero {H : Tally} {c : List ℕ → ℤ} (nd : H.digits.Nodup) (h : ∀ e, Ok e → |c (vals e H.ixs)| ≤ H.base - 1) : H.of c = 0 ↔ ∀ e, Ok e → c (vals e H.ixs) = 0 := by
  refine ⟨fun z e p => ?_, fun z => ?_⟩
  · have ok : Ok (inside H.others 0 e) := fun v => by unfold inside; split; exacts [p v, Nat.zero_le _]
    have := (summed_digits nd h ok).2 ((pow_eq_zero_iff two_ne_zero).1 (summed_zero (fun _ => sq_nonneg _) z e p)) e p
    have r {l : List Var} {e e' : Env} (h : ∀ v ∈ l, e v = e' v) : (radix l).val e = (radix l).val e' := by induction l <;> simp_all
    rw [← this, ixs, vals, vals, List.map_map, List.map_map, List.map_congr_left (f := Ix.val e ∘ .on) (g := Ix.val _ ∘ .on) fun g m => r fun v n => ?_]
    by_cases k : v ∈ H.digits; · simp [inside, k]
    simp [inside, k, show v ∈ H.others from List.mem_filter.2 ⟨List.mem_flatten.2 ⟨g, m, n⟩, decide_eq_true k⟩]
  have add (n) (a b : ℕ → ℤ) (h : ∀ j < n, a j = 0) : ∑ j ∈ range n, a j = 0 := sum_eq_zero fun j m => h j (mem_range.1 m)
  exact summed_rel (g := 0) (P := Ok) (R := fun a _ => a = 0) add (fun _ p _ _ _ m => p.update m) (fun e p => pow_eq_zero_iff two_ne_zero |>.2 (summed_rel (g := 0) (P := Ok) (R := fun a _ => a = 0) add (fun _ p _ _ _ m => p.update m) (fun e p => by rw [z e p, mul_zero]) p)) ok_zero
end KL.Spec
namespace KL.Ints
open Finset Spec
/-- An excess in its planes has no differing bit just if it is under 2^(k-1). -/
theorem differing_zero {k n E} (hk : 0 < k ∧ k ≤ n + 1) (hE : -2 ^ n ≤ E ∧ E < 2 ^ n) : differing k n E = 0 ↔ -2 ^ (k - 1) ≤ E ∧ E < 2 ^ (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk.1; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ hk.2)
  simp only [differing, zero_add, Nat.add_sub_cancel, show k + d + 1 - (k + 1) = d by omega, ← bit_div] at *
  have p := two_pow_pos k
  rw [show E < 2 ^ k ↔ E / 2 ^ k < 1 by rw [Int.ediv_lt_iff_lt_mul p, one_mul], show -2 ^ k ≤ E ↔ -1 ≤ E / 2 ^ k by rw [Int.le_ediv_iff_mul_le p, neg_one_mul]]
  rw [pow_add, mul_comm, ← neg_mul, ← Int.le_ediv_iff_mul_le p, ← Int.ediv_lt_iff_lt_mul p] at hE
  generalize E / 2 ^ k = x at *
  have b := Ten.Norm.none_all (bit_bits x d) 0 d (by omega); have s := spell_bit x d; have q := two_pow_pos d
  simp only [zero_add, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at b ⊢; rw [s] at b
  by_cases z : 0 ≤ x
  · rw [Int.emod_eq_of_lt z hE.2] at b; rw [bit, Int.ediv_eq_zero_of_lt z hE.2]; omega
  · have m : x % 2 ^ d = x + 2 ^ d := by rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have : x / 2 ^ d = -1 := (floor_eq (x := x) (q := -1) (r := x + 2 ^ d) (d := 2 ^ d) (by ring) (by omega) (by omega)).1
    rw [m] at b; rw [bit, this]; omega
end KL.Ints
namespace KL.Ten
open Finset Spec Ints
/-- The same without a sign: X is the excess, laid less 1 where the clamp is at 0. -/
theorem unsigned_zero {k n X d} (hk : k ≤ n) (hX : 0 ≤ X ∧ X < 2 ^ n) (hd : d = 0 ∨ d = 1) : ∑ j ∈ range (n - k), (bit X (k + j) - d) = 0 ↔ |X - (2 ^ n - 1) * d| < 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have p := two_pow_pos k; have q := two_pow_pos m; have a := Int.emod_nonneg X p.ne'; have a' := Int.emod_lt_of_pos X p; have z := Int.mul_ediv_add_emod X (2 ^ k)
  have r : 0 ≤ X / 2 ^ k ∧ X / 2 ^ k < 2 ^ m := ⟨Int.ediv_nonneg hX.1 p.le, Int.ediv_lt_of_lt_mul p (by rw [mul_comm, ← pow_add]; exact hX.2)⟩
  simp only [Nat.add_sub_cancel_left, ← bit_div, pow_add] at *
  generalize X / 2 ^ k = x at *
  have b := Norm.none_all (bit_bits x m) 0 m (by omega)
  simp only [zero_add, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at b ⊢; rw [spell_bit, Int.emod_eq_of_lt r.1 r.2] at b
  rcases hd with rfl | rfl <;> rw [abs_lt]
  · rw [mul_zero, sub_zero, b.2.1]; exact ⟨fun h => by subst h; omega, fun h => by nlinarith⟩
  · rw [mul_one, sub_eq_zero, b.2.2]; exact ⟨fun h => by subst h; constructor <;> nlinarith, fun h => by nlinarith⟩
theorem Norm.abs_count [Dims] (N : Norm) (b V c) : |N.count b V c| ≤ N.base - 1 := by
  rw [count, base]; push_cast; rw [add_sub_cancel_right]; split_ifs; swap; · exact abs_differing ..
  exact (abs_sum_le (A := 1) fun j _ => by simp only [bit, abs_le]; omega).trans_eq (mul_one _)
/-- **A word gains something on a row just if some entry's count isn't 0**, when all marks have words. -/
theorem clamped_iff {S : Settings} {ticks word} (all : ∀ q ∈ sites S, word q < ticks ∧ (site S q.1 q.2).digits.Nodup) (w u t) :
    (∃ k < ticks, (limitsBy S ticks word).held w u k t ≠ 0) ↔ ∃ q ∈ sites S, ∃ e, Ok e ∧ counts S q.1 w u q.2 t (vals e (site S q.1 q.2).ixs) ≠ 0 := by
  have z (q) (m : q ∈ sites S) := Tally.of_zero (c := counts S q.1 w u q.2 t) (all q m).2 fun e _ => by
    unfold counts site; split_ifs; exacts [Norm.abs_count .., Norm.abs_count .., (abs_differing ..).trans_eq (by simp [onEntries]), Norm.abs_count ..]
  have pos (H : Tally) (c) : 0 ≤ H.of c := summed_rel (g := 0) (P := fun _ => True) (R := fun a _ => 0 ≤ a) (fun _ _ _ h => sum_nonneg fun j m => h j (mem_range.1 m)) (fun _ _ _ _ _ _ => trivial) (fun _ _ => sq_nonneg _) trivial
  refine ⟨fun ⟨k, _, h⟩ => by_contra fun n => h (List.sum_eq_zero (List.forall_mem_map.2 fun q m => have m := (List.mem_filter.1 m).1; (z q m).2 fun e p => by_contra fun x => n ⟨q, m, e, p, x⟩)), fun ⟨q, m, e, p, x⟩ => ⟨_, (all q m).1, fun h => x ((z q m).1 ?_ e p)⟩⟩
  exact List.all_zero_of_le_zero_le_of_sum_eq_zero (List.forall_mem_map.2 fun _ _ => pos ..) h (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true rfl⟩))
end KL.Ten
