-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinFold.lean: weights on the words of a binary root, and their folds without laying them out. -/
import KL.BinWord
namespace KL.Late
open HashCore Finset

abbrev Wt := ℕ → Ef
noncomputable def fold (B : ℕ) (m : Wt) : Wt →ₗ[Ef] Wt where
  toFun W i := ∑ r ∈ range B, m r * W (B * i + r)
  map_add' V W := by funext i; simp [mul_add, sum_add_distrib]
  map_smul' c W := by funext i; simp [mul_sum, mul_left_comm]
noncomputable def shift (s : ℕ) : Wt →ₗ[Ef] Wt where
  toFun W j := if s ≤ j then W (j - s) else 0
  map_add' V W := by funext i; by_cases h : s ≤ i <;> simp [h]
  map_smul' c W := by funext i; by_cases h : s ≤ i <;> simp [h]
noncomputable def clip (n : ℕ) : Wt →ₗ[Ef] Wt where
  toFun W j := if j < n then W j else 0
  map_add' V W := by funext i; by_cases h : i < n <;> simp [h]
  map_smul' c W := by funext i; by_cases h : i < n <;> simp [h]
theorem fold_apply (B m W i) : fold B m W i = ∑ r ∈ range B, m r * W (B * i + r) := rfl
theorem shift_apply (s W j) : shift s W j = if s ≤ j then W (j - s) else 0 := rfl
theorem clip_apply (n W j) : clip n W j = if j < n then W j else 0 := rfl
/-- Copies of D, the q-th times x q from place s q on. -/
noncomputable def laid (n : ℕ) (x : Wt) (s : ℕ → ℕ) (D : Wt) : Wt := ∑ q ∈ range n, x q • shift (s q) D
def unit : Wt := fun j => if j = 0 then 1 else 0
@[inline] def val (a : Array Ef) : Wt := fun i => a.getD i 0

@[simp] theorem shift_zero (W) : shift 0 W = W := by funext j; simp [shift_apply]
theorem shift_shift (a b W) : shift a (shift b W) = shift (a + b) W := by
  funext j; simp only [shift_apply]; split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem shift_laid (o n x s D) : shift o (laid n x s D) = laid n x (o + s ·) D := by simp [laid, shift_shift]
theorem laid_unit (n x) : laid n x (·) unit = clip n x := by
  funext j
  rw [laid, Finset.sum_apply, clip_apply, sum_congr rfl (g := fun q => if j = q then x q else 0), sum_ite_eq]
  · simp
  intro q _
  simp only [Pi.smul_apply, shift_apply, unit]
  split_ifs <;> first | omega | simp
@[simp] theorem val_empty : val #[] = 0 := rfl
theorem clip_val (a : Array Ef) : clip a.size (val a) = val a := by funext j; by_cases h : j < a.size <;> simp [clip_apply, val, h]

/-- B places become one. -/
def Folds (B : ℕ) (Φ : Wt →ₗ[Ef] Wt) : Prop := 0 < B ∧ ∀ k D, Φ (shift (B * k) D) = shift k (Φ D)
theorem folds {B} (h : 0 < B) (m) : Folds B (fold B m) := ⟨h, fun k D => by
  funext i
  simp only [fold_apply, shift_apply]
  split
  · next e =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
    refine sum_congr rfl fun r _ => ?_
    rw [if_pos (by nlinarith), mul_add, add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  · refine sum_eq_zero fun r hr => ?_
    rw [if_neg (by have := mem_range.1 hr; nlinarith), mul_zero]⟩
theorem Folds.comp {B B' Φ Φ'} (h : Folds B Φ) (h' : Folds B' Φ') : Folds (B * B') (Φ' ∘ₗ Φ) :=
  ⟨Nat.mul_pos h.1 h'.1, fun k D => by simp [mul_assoc, h.2, h'.2]⟩
theorem Folds.cut {B Φ} (h : Folds B Φ) (s D) : Φ (shift s D) = shift (s / B) (Φ (shift (s % B) D)) := by rw [← h.2, shift_shift, Nat.div_add_mod]

@[noinline] def pad (out : Array Ef) (p : ℕ) : Array Ef := out ++ .replicate (p - out.size) 0
/-- Adds f at place p; the array grows if it must. -/
@[inline] def addAt (out : Array Ef) (p : ℕ) (x : Ef) : Array Ef :=
  if p < out.size then out.modify p (add · x) else (if p = out.size then out else pad out p).push x
theorem addAt_val (out p x) : val (addAt out p x) = val out + x • shift p unit := by
  funext j
  have : (x • shift p unit) j = if j = p then x else 0 := by simp only [Pi.smul_apply, shift_apply, unit]; split_ifs <;> first | omega | simp
  rw [Pi.add_apply, this]
  simp only [val, addAt, pad, Array.getD_eq_getD_getElem?, add_eq]
  split_ifs <;> grind
@[specialize] def loop (f : ℕ → Array Ef → Array Ef) (i : ℕ) (out : Array Ef) : ℕ → Array Ef
  | 0 => out
  | n + 1 => loop f (i + 1) (f i out) n
theorem loop_val {f} {g : ℕ → Wt} (h : ∀ i out, val (f i out) = val out + g i) (n) : ∀ i out, val (loop f i out n) = val out + ∑ j ∈ range n, g (i + j) := by
  induction n with
  | zero => simp [loop]
  | succ n ih => intro i out; rw [loop, ih, h, sum_range_succ', add_assoc, add_comm (g i)]; simp [add_assoc, add_comm 1]
@[inline] def addMap (f : Ef → Ef) (out : Array Ef) (p : ℕ) (g : Array Ef) : Array Ef := loop (fun j out => addAt out (p + j) (f (val g j))) 0 out g.size
theorem addMap_val {f} {x : Ef} (h : ∀ a, f a = x * a) (out p g) : val (addMap f out p g) = val out + x • shift p (val g) := by
  rw [addMap, loop_val fun i out => addAt_val out (p + i) (f (val g i))]
  conv_rhs => rw [← clip_val g, ← laid_unit, shift_laid, laid, smul_sum]
  simp [h, mul_smul]
/-- Adds x times g from place p on. -/
def addScaled (out : Array Ef) (p : ℕ) (x : @& Ef) (g : @& Array Ef) : Array Ef :=
  if isWord x then if x.c0.v = 0 then out else if x.c0.v = 1 then addMap (·) out p g else addMap (byWord x.c0) out p g else addMap (mulIn x) out p g
theorem addScaled_val (out p x g) : val (addScaled out p x g) = val out + x • shift p (val g) := by
  unfold addScaled
  split_ifs with h h0 h1
  · rw [of_isWord h, show x.c0 = 0 from congrArg Bf.mk h0]
    exact (add_zero _).symm.trans (congrArg _ (zero_smul Ef _).symm)
  · rw [of_isWord h, show x.c0 = 1 from congrArg Bf.mk h1]
    exact addMap_val (fun a => (one_mul a).symm) ..
  · exact addMap_val (fun a => (byWord_eq ..).trans (by rw [← of_isWord h])) ..
  · exact addMap_val (mulIn_eq _) ..

/-- Adds the fold of a's first n entries, laid from place o on. -/
def foldArr (B : ℕ) (m a : @& Array Ef) (n o : ℕ) (out : Array Ef) : Array Ef := loop (fun q out => addAt out ((o + q) / B) (mulIn (val a q) (val m ((o + q) % B)))) 0 out n
theorem fold_unit {B r} (h : r < B) (m) : fold B m (shift r unit) = m r • unit := by
  funext i
  rw [fold_apply, sum_eq_single r _ (by simp [h])]
  · simp only [shift_apply, unit, Pi.smul_apply, smul_eq_mul, Nat.le_add_left, if_true, Nat.add_sub_cancel, mul_eq_zero, show B ≠ 0 by omega, false_or]
  intro j hj ne
  have := mem_range.1 hj
  simp only [shift_apply, unit]
  split_ifs with h1 h2 <;> try simp
  rcases i with _ | i
  · omega
  · rw [mul_add] at h2; omega
theorem foldArr_val {B} (h : 0 < B) (m a n o out) : val (foldArr B m a n o out) = val out + fold B (val m) (shift o (clip n (val a))) := by
  rw [foldArr, loop_val fun q out => addAt_val out ((o + q) / B) (mulIn (val a q) (val m ((o + q) % B))), ← laid_unit, shift_laid, laid, map_sum]
  refine congrArg _ (sum_congr rfl fun q _ => ?_)
  rw [map_smul, (folds h _).cut, fold_unit (Nat.mod_lt _ h)]
  simp [mul_smul]

/-- The folds of one thing at each offset, made when first read. -/
abbrev Memo := Array (Thunk (Array Ef))
@[inline] def memo (B : ℕ) (f : ℕ → Array Ef) : Memo := .ofFn (n := B) fun o => .mk fun _ => f o
@[inline] def Memo.at (G : Memo) (o : ℕ) : Array Ef := if h : o < G.size then G[o].get else #[]
def Has (B : ℕ) (Φ : Wt →ₗ[Ef] Wt) (D : Wt) (G : Memo) : Prop := ∀ o < B, val (G.at o) = Φ (shift o D)
theorem has_memo {B Φ D f} (h : ∀ o, val (f o) = Φ (shift o D)) : Has B Φ D (memo B f) := fun o ho => by simp [Memo.at, memo, ho, Thunk.get, h]
@[inline] def scatter (B n : ℕ) (x : Wt) (s : ℕ → ℕ) (G : Memo) (out : Array Ef) : Array Ef := loop (fun q out => let p := s q; addScaled out (p / B) (x q) (G.at (p % B))) 0 out n
theorem scatter_val {B Φ D G} (h : Folds B Φ) (hG : Has B Φ D G) (n x s out) : val (scatter B n x s G out) = val out + Φ (laid n x s D) := by
  rw [scatter, loop_val fun q out => addScaled_val out (s q / B) (x q) (G.at (s q % B)), laid, map_sum]
  refine congrArg _ (sum_congr rfl fun q _ => ?_)
  rw [map_smul, h.cut, hG _ (Nat.mod_lt _ h.1), zero_add]
end KL.Late
