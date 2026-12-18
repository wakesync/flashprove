-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PinRefit.lean: the plainest weights in bf16 with another width, epsilon, number of tokens and dense layers. -/
import KL.StrictBlank
import KL.SpecOnceFill
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Nemotron
open Whole (counted)
/-- What the plainest weights choose: width, epsilon in units of 2 ^ -64, used tokens, the row of key heads and, by layer, kind and row of turns. -/
structure Choice where
  (width eps used group : ℕ) (dense : ℕ → Bool) (row : ℕ → ℕ)
namespace Choice
variable (S : Choice) (X : Whole)
def lead (y : ℕ) : ℕ := y / 2 ^ (y.size - 8) * 2 ^ (y.size - 8)
/-- Untrusted: piece j of n 2 ^ -64, as a word. -/
def code (n j : ℕ) : ℕ := let y := lead ((fun x => x - lead x)^[j] n); if y = 0 ∨ 4 ≤ j then 0 else 128 * (y.size + 61) + y * 256 / 2 ^ y.size
def split (width n : ℕ) : Bool := (∀ j < 4, code n j < 2 ^ 16 ∧ Among.has ⟨0, "", [], 0, width, 64⟩ (code n j)) ∧ ∑ j ∈ range 4, Spec.limbed (limbOf (code n j)) = n * 2 ^ 69
def normKeys : List String := ["numbers1", "numbers2", "last/numbers"]
def keys : List String := "dense" :: "head/unused" :: normKeys
def total (a : ℕ) : ℕ := if a = 0 then S.width * 2 ^ 64 else S.eps
def wordAt (i : ℕ) (key : String) : List ℕ → ℕ
  | [a, b] => if key ∈ normKeys then code (S.total a) b else if a = 0 ∧ b = 0 ∧ S.dense i then 16256 else 0
  | [v] => if key ∉ normKeys ∧ S.used ≤ v then 16256 else 0
  | _ => 0
def refit (w : Tensors) : Tensors := fun i key l => if key ∈ keys then limbOf (S.wordAt i key l.dropLast) (l.getLastD 0) else w i key l
def ready : Bool := (split X.Z.width (S.width * 2 ^ 64) ∧ split X.Z.width S.eps) ∧ (0 < S.width ∧ S.width ≤ X.Z.width) ∧ (0 < S.eps ∧ S.eps ≤ (X.Z.width - 1) * 2 ^ 64 + 1) ∧ 0 < S.used ∧ S.used ≤ X.ends.lines
variable {S X} {W : World} {w : Tensors}
theorem ones : Spec.limbed (limbOf 0) = 0 ∧ Spec.limbed (limbOf 16256) = 2 ^ 133 := by decide +kernel
theorem refit_is {key} (k : key ∈ keys) (i l) : numbers (S.refit w) i key l = Spec.limbed (limbOf (S.wordAt i key l)) / 2 ^ 133 := by simp [numbers_eq, refit, k]
theorem refit_other {key} (k : key ∉ keys) (i) : S.refit w i key = w i key := funext fun _ => if_neg k
theorem val_is {i key ixs lo hi u e} (h : Among.Holds ⟨i, key, ixs, lo, hi, u⟩ W.weights) (he : Ok e) (hu : u ≤ 133) {y : ℤ} (k : numbers W.weights i key (vals e ixs) = y / 2 ^ u) : (counted i key ixs u).val W e ≡ y [ZMOD prime] := by
  obtain ⟨x, a, -, c⟩ := counted_val h he hu; dsimp only at a c
  rwa [show x = y by exact_mod_cast (div_left_inj' (by positivity)).1 (a.symm.trans k)] at c
theorem total_is {i key n e} {y : ℕ} (U : Among.Holds ⟨i, key, each [number, piece], 0, n, 64⟩ W.weights) (he : Ok e) (k : ∑ j ∈ range 4, numbers W.weights i key [e number, j] = y / 2 ^ 64) :
    (Ex.sum piece (counted i key (each [number, piece]) 64)).val W e ≡ y [ZMOD prime] := by
  choose! x a b c using fun j (hj : j ∈ range 4) => counted_val U (he.update (v := piece) (Nat.le_of_lt_succ (mem_range.1 hj))) (by simp)
  have : (∑ j ∈ range 4, x j : ℤ) = y := by
    rw [sum_congr rfl fun j m => (by simpa using a j m : _ = (x j : ℚ) / 2 ^ 64), ← sum_div, ← Int.cast_sum] at k; exact_mod_cast (div_left_inj' (by positivity)).1 k
  exact this ▸ Int.ModEq.sum c
theorem squares (n d : ℕ) : ∑ j ∈ range n, (if j < d then 2 * (j : ℤ) + 1 else 0) = (min n d : ℕ) ^ 2 ∧ ∑ j ∈ range n, (if j < d then (1 : ℤ) else 0) = (min n d : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih.1, ih.2]; split
                 · rw [min_eq_left (by omega), min_eq_left (by omega)]; push_cast; constructor <;> ring
                 · rw [min_eq_right (by omega), min_eq_right (by omega)]; simp
theorem coded (r : S.ready X) (a j) : code (S.total a) j < 2 ^ 16 ∧ Among.has ⟨0, "", [], 0, X.Z.width, 64⟩ (code (S.total a) j) := by
  obtain ⟨⟨x, y⟩, -⟩ := of_decide_eq_true r
  have c {n} (h : split X.Z.width n) : code n j < 2 ^ 16 ∧ Among.has ⟨0, "", [], 0, X.Z.width, 64⟩ (code n j) := by
    by_cases z : j < 4; exacts [(of_decide_eq_true h).1 j z, by rw [show code n j = 0 from if_pos (.inr (by omega))]; simp [Among.has, ones]]
  unfold total; split; exacts [c x, c y]
theorem word_lt (r : S.ready X) (i key l) : S.wordAt i key l < 2 ^ 16 := by unfold wordAt; split <;> (try split_ifs) <;> first | exact (coded r ..).1 | norm_num
theorem refit_sets (r : S.ready X) (U : ∀ q ∈ X.sets, q.Holds w) : ∀ q ∈ X.sets, q.Holds (S.refit w) := fun q m e he => by
  by_cases k : q.key ∈ keys; swap; · simpa only [refit_other k] using U q m e he
  refine ⟨S.wordAt q.layer q.key (vals e q.ixs), word_lt r .., ?_, fun j _ => by simp [refit, k]⟩; generalize vals e q.ixs = l
  obtain ⟨i, s, rfl⟩ : ∃ i s, X.among i s = q := by simp only [Whole.sets, List.mem_append, List.mem_flatMap, List.mem_map] at m; rcases m with ⟨_, _, _, _, m⟩ | ⟨_, _, m⟩ <;> exact ⟨_, _, m⟩
  rw [(Whole.among_is i s).2.1] at k; rw [(Whole.among_is i s).1, (Whole.among_is i s).2.1]
  by_cases n : s.1 ∈ normKeys
  · rw [Whole.among, if_pos (show s.1 ∈ ["numbers1", "numbers2", "last/numbers"] from n)]; unfold wordAt; split
    exacts [by rw [if_pos n]; exact (coded r ..).2, by simp [n, Among.has, ones], by simp [Among.has, ones]]
  replace k : s.1 = "dense" ∨ s.1 = "head/unused" := by simpa [keys, n] using k
  rw [show X.among i s = ⟨i, s.1, s.2, 0, 1, 0⟩ by rcases k with k | k <;> simp [Whole.among, k]]
  unfold wordAt; split <;> (try split_ifs) <;> simp [Among.has, ones]
theorem refit_small (r : S.ready X) (h : ∀ i key l, 2 * |w i key l| < prime) (i key l) : 2 * |S.refit w i key l| < prime := by
  unfold refit; split; exacts [lt_trans (mul_lt_mul_of_pos_left (abs_limbOf (word_lt r ..) _) two_pos) (by norm_num [prime_val]), h ..]
theorem refit_norm (r : S.ready X) (i) {key} (k : key ∈ normKeys) (a) : ∑ j ∈ range 4, numbers (S.refit w) i key [a, j] = S.total a / 2 ^ 64 := by
  obtain ⟨⟨x, y⟩, -⟩ := of_decide_eq_true r
  have : ∑ j ∈ range 4, Spec.limbed (limbOf (code (S.total a) j)) = S.total a * 2 ^ 69 := by unfold total; split; exacts [(of_decide_eq_true x).2, (of_decide_eq_true y).2]
  simp only [refit_is (show key ∈ keys from .tail _ (.tail _ k)), wordAt, k, if_true, ← sum_div, ← Int.cast_sum, this]; push_cast; ring
theorem refit_unused (v) : numbers (S.refit w) 0 "head/unused" [v] = ((if S.used ≤ v then 1 else 0 : ℤ) : ℚ) / 2 ^ 0 := by
  rw [refit_is (by simp [keys])]; simp only [wordAt, normKeys]; by_cases c : S.used ≤ v <;> simp [c] <;> norm_num [ones]
theorem refit_dense (i) : numbers (S.refit w) i "dense" [0, 0] = ((S.dense i).toNat : ℤ) / 2 ^ 0 := by
  rw [refit_is (by simp [keys])]; cases c : S.dense i <;> simp [wordAt, normKeys, c] <;> norm_num [ones]
set_option maxHeartbeats 800000 in
/-- **Weights without a head keep the format under the choice.** -/
theorem refit_format (r : S.ready X) (lax : X.strictOnce = {}) (free : X.Z.fixes = []) (F : X.Format w) (head : ∀ e, Ok e → numbers w 0 "head/lines" (vals e (each [X.ends.word, X.Z.d])) = 0) : X.Format (S.refit w) := by
  have U := refit_sets r F.1; obtain ⟨-, W, D, rfl, R⟩ := F
  obtain ⟨-, ⟨a0, a1⟩, ⟨w0, w1⟩, t0, t1⟩ := of_decide_eq_true r
  let most : ℕ := (X.Z.width - 1) * 2 ^ 64; let t (n : ℕ) : ℕ := if n = 0 then (S.width - 1) * 2 ^ 64 else S.eps - 1
  have le (n) : t n ≤ most := by unfold t; split <;> omega
  let limbs := normKeys.flatMap fun k => [k ++ "/limbs0", k ++ "/limbs1"]
  let V : World := fun n l => if n.kind = .weight then S.refit W.weights n.layer n.key l else if n.kind = .cell ∧ n.key ∈ limbs then
    ((if n.key ∈ normKeys.map (· ++ "/limbs1") then most - t (l.getD 2 0) else t (l.getD 2 0) : ℕ) : ℤ) / 128 ^ l.headD 0 % 128 else W n l
  have e : V.weights = S.refit W.weights := rfl
  have keep {Q : Rules} (h : Q.Hold W) (b : Q.bits = []) (c : ∀ n ∈ Q.names, n.kind = .weight ∧ n.key ∉ keys) : Q.Hold V :=
    h.congr b fun n m => funext fun l => by obtain ⟨x, y⟩ := c n m; simp only [V, if_pos x, refit_other y]; rw [World.weights, ← x]
  have up (n f) : (Ex.upTo n f).names = (List.range n).flatMap fun k => (f k).names := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.names]
  have add (a b : Ex) : (a + b).names = a.names ++ b.names ∧ (a * b).names = a.names ++ b.names ∧ (a - b).names = a.names ++ b.names ∧ (1 : Ex).names = [] := ⟨rfl, rfl, rfl, rfl⟩
  have l (x : ℕ) (h : x ≤ most) : (x : ℤ) % 128 ^ ((most.size + 6) / 7) = x := Int.emod_eq_of_lt (by positivity) (by
    have := (Nat.lt_size_self most).trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 7 * ((most.size + 6) / 7) by omega)); rw [pow_mul] at this; exact_mod_cast h.trans_lt this)
  have norm (i key) (k : key ∈ normKeys) (m : Among.Holds ⟨i, key, each [number, piece], 0, X.Z.width, 64⟩ V.weights) : (X.normOnce i key).Hold V := fun x he => by
    have a : prime ∣ (Ex.sum piece (counted i key (each [number, piece]) 64) - (.num (2 ^ 64) * Ends.Model.is number 0 + Ends.Model.is number 1)).val V x - t (x number) := by
      have n : x number ≤ 1 := he number
      have := (total_is m he (refit_norm r i k _)).symm.dvd
      simp only [Ends.Model.is, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_tie, val_var, val_num, t, total] at this ⊢; convert this using 1; interval_cases x number <;> simp <;> omega
    have n : (key ++ "/limbs0" ∉ normKeys.map (· ++ "/limbs1") ∧ key ++ "/limbs1" ∈ normKeys.map (· ++ "/limbs1")) ∧ key ++ "/limbs0" ∈ limbs ∧ key ++ "/limbs1" ∈ limbs := by clear * - k; revert key; decide +kernel
    unfold Whole.normOnce; dsimp only; generalize Ex.sum piece _ - _ = y at a
    have v (z) : V ⟨.cell, i, key ++ "/limbs0"⟩ z = (t (z.getD 2 0) : ℤ) / 128 ^ z.headD 0 % 128 ∧ V ⟨.cell, i, key ++ "/limbs1"⟩ z = ((most - t (z.getD 2 0) : ℕ) : ℤ) / 128 ^ z.headD 0 % 128 := by simp only [V, n, reduceCtorEq, if_true, if_false, and_self]
    refine .all (List.forall_mem_cons.2 ⟨⟨List.forall_mem_singleton.2 ?_, nofun, List.forall_mem_singleton.2 (by simp only [v]; omega)⟩, List.forall_mem_singleton.2 ⟨List.forall_mem_singleton.2 ?_, nofun, List.forall_mem_singleton.2 (by simp only [v]; omega)⟩⟩) <;>
      simp only [Ex.val_sub, Ex.val_upTo, Ex.val_mul, Ex.val_num, Ex.val_leaf, v, vals_cons, vals_each, List.map, Ix.val_num, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, sum_limbs]
    · exact (l _ (le _)).symm ▸ a
    · rw [show (X.Z.width - 1) * 2 ^ 64 = most from rfl, l _ (Nat.sub_le ..), Nat.cast_sub (le _)]; rw [show ∀ x y z : ℤ, x - y - (x - z) = -(y - z) from fun _ _ _ => by ring]; exact a.neg_right
  have lay {i s} (hi : i ∈ List.range X.Z.layers) (m : s ∈ shapes X.Z i) : (X.among i s).Holds V.weights := U _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem (List.mem_append_left _ m)⟩))
  have last {s} (m : s ∈ lastShapes X.Z ++ X.endShapes) : (X.among 0 s).Holds V.weights := U _ (List.mem_append_right _ (List.mem_map_of_mem m))
  have un {x} (he : Ok x) : (counted 0 "head/unused" (each [X.ends.word]) 0).val V x ≡ if S.used ≤ x X.ends.word then 1 else 0 [ZMOD prime] :=
    val_is (last (s := ("head/unused", each [X.ends.word])) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) he (by simp) (by rw [e, vals_each]; exact refit_unused _)
  have B : Based X.onceData V := ⟨fun n z => by
      simp only [V]; split; · exact refit_small r (fun _ _ _ => D.small ..) ..
      split; exacts [by rw [prime_val, abs]; omega, D.small ..],
    fun q m z y => by rw [← D.data q m z y]; simp only [V, Whole.once_kind q m, reduceCtorEq, false_and, if_false]⟩
  refine ⟨U, V, B, rfl, .all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨fun x he => ⟨?_, nofun, nofun⟩, List.forall_mem_map.2 fun i hi => .all ?_⟩,
    List.forall_mem_cons.2 ⟨norm _ _ (by simp [normKeys]) (last (.head _)), List.forall_mem_singleton.2 (lax ▸ fun _ _ => ⟨nofun, nofun, nofun⟩)⟩⟩)⟩
  · have s := squares X.ends.lines (X.ends.lines - S.used); rw [min_eq_right (Nat.sub_le ..), ← sum_range_reflect, ← sum_range_reflect (fun j => if j < _ then (1 : ℤ) else 0)] at s
    have top : X.ends.word.top + 1 = X.ends.lines := Nat.sub_add_cancel (by omega)
    have flip (j) (m : j ∈ range X.ends.lines) : S.used ≤ j ↔ X.ends.lines - 1 - j < X.ends.lines - S.used := by have := mem_range.1 m; omega
    have a : (Ex.sum X.ends.word (counted 0 "head/unused" (each [X.ends.word]) 0)).val V x ≡ (X.ends.lines - S.used : ℕ) [ZMOD prime] := by
      rw [← s.2, Ex.val_sum, top]; exact Int.ModEq.sum fun j m => (un (ok_at he (top ▸ m))).trans (by rw [update_self, if_congr (flip j m) rfl rfl])
    refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩
    · rw [Ex.val_sub, Ex.val_mul]; refine Int.ModEq.dvd (.trans (a.mul a) ?_); rw [← sq, ← s.1]
      rw [Ex.val_sum, top]; refine .symm (Int.ModEq.sum fun j m => ?_)
      have y := un (ok_at he (v := X.ends.word) (i := j) (by rwa [top])); have lt := mem_range.1 m
      rw [Ex.val_mul, show (datum "ends/odd" [X.ends.word]).val V _ = 2 * (X.ends.lines - j) - 1 by simpa [datum] using B.data _ (.head _) [j] (.cons (by omega) .nil)]
      refine (y.mul_left _).trans ?_; rw [update_self, if_congr (flip j m) rfl rfl]; split <;> simp; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring_nf; rfl
    · have := un ok_zero; rw [if_neg (by simpa using t0.ne')] at this; simpa [counted, Ex.val_upTo] using this.symm.dvd
    · rw [Ex.val_mul]; refine Dvd.dvd.mul_left (Int.modEq_zero_iff_dvd.1 (val_is (y := 0) (last (s := ("head/lines", each [X.ends.word, X.Z.d])) (.tail _ (.tail _ (.tail _ (.head _))))) he le_rfl ?_)) _
      rw [e, numbers_eq, refit_other (by simp [keys, normKeys]), ← numbers_eq, head x he]; simp
  have L := R.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
  refine List.forall_mem_cons.2 ⟨norm _ _ (by simp [normKeys]) (lay hi (s := ("numbers1", _)) (by simp [shapes, each])), List.forall_mem_cons.2 ⟨norm _ _ (by simp [normKeys]) (lay hi (s := ("numbers2", _)) (by simp [shapes, each])),
    List.forall_mem_cons.2 ⟨keep (L.of_all (.tail _ (.tail _ (.head _)))) rfl ?_, List.forall_mem_cons.2 ⟨keep (L.of_all (.tail _ (.tail _ (.tail _ (.head _))))) rfl ?_, List.forall_mem_singleton.2 ?_⟩⟩⟩⟩
  · simp +contextual [Rules.names, counted, up, add, Ex.names, keys, normKeys]
  · split; swap; · simp [Rules.names]
    unfold Whole.pins; split <;> simp +contextual [Rules.names, Whole.hearing, counted, Ex.names, or_imp, forall_and, up, add, keys, normKeys]
  · rw [if_neg fun f : X.fixed i => f.1 free]; exact fun _ _ => ⟨nofun, nofun, nofun⟩
end Choice
end KL.Bf16
