-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Pad.lean: blocks in bf16 that are padded with zeros, idle heads and copies compute the same. -/
import KL.EvalBf16Blocks
import KL.Bf16Nearest
namespace KL.Eval.Bf16
open Finset
variable {n D : ℕ} {x y w w' : ℕ → ℚ}
/-- The wide row is the narrow one, and then 0. -/
def Cut (n D : ℕ) (x y : ℕ → ℚ) : Prop := (∀ d < n, x d = y d) ∧ ∀ d, n ≤ d → d < D → y d = 0
theorem Cut.sum (h : Cut n D x y) (le : n ≤ D) : ∑ d ∈ range n, x d = ∑ d ∈ range D, y d :=
  (sum_congr rfl fun d m => h.1 d (mem_range.1 m)).trans (sum_subset (by simpa) fun d a b => h.2 d (by simpa using b) (mem_range.1 a))
theorem Cut.dot (h : Cut n D x y) (le : n ≤ D) (k : ∀ d < n, w d = w' d) : dotQ n x w = dotQ D y w' :=
  Cut.sum ⟨fun d m => by simp only [h.1 d m, k d m], fun d a b => by simp only [h.2 d a b, zero_mul]⟩ le
theorem Cut.dot' (h : Cut n D w w') (le : n ≤ D) (k : ∀ d < n, x d = y d) : dotQ n x w = dotQ D y w' :=
  Cut.sum ⟨fun d m => by simp only [h.1 d m, k d m], fun d a b => by simp only [h.2 d a b, mul_zero]⟩ le
theorem dot_zero (k : ∀ d < n, w d = 0) : dotQ n x w = 0 := sum_eq_zero fun d m => by rw [k d (mem_range.1 m), mul_zero]
theorem dot_congr (h : ∀ d < n, x d = y d) (k : ∀ d < n, w d = w' d) : dotQ n x w = dotQ n y w' := sum_congr rfl fun d m => by rw [h d (mem_range.1 m), k d (mem_range.1 m)]
theorem nearest_self {a : ℚ} (h : KL.Bf16.Finite a) : roundBf16 a = a := by
  have := (KL.Bf16.nearest_is a).2 a h; rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this; exact this.symm
theorem nearest_finite (a : ℚ) : KL.Bf16.Finite (roundBf16 a) := (KL.Bf16.nearest_is a).1
theorem nearest_zero : roundBf16 0 = 0 := nearest_self ⟨0, 0, by simp⟩
structure Twin (n D : ℕ) (X Y : Input) : Prop where
  x : Cut n D X.x Y.x
  factor : X.invRms = Y.invRms
  normed : Cut n D X.normed Y.normed
/-- What a norm divides by. -/
def RMSNorm.divisor (N : RMSNorm) (width : ℕ) : ℚ := match N.dim with | none => width | some n => n / 2 ^ 64
structure RMSNorm.Pads (n D : ℕ) (N M : RMSNorm) : Prop where
  eps : N.eps = M.eps
  divisor : N.divisor n = M.divisor D
  gain : ∀ d < n, N.gain d = M.gain d
theorem RMSNorm.Pads.twin {N M : RMSNorm} (h : N.Pads n D M) (le : n ≤ D) {x y : Vec ℚ} (c : Cut n D x y) : Twin n D (N.apply n x) (M.apply D y) := by
  have f : (N.apply n x).invRms = (M.apply D y).invRms := by
    show sqrtRatio (N.divisor n) _ = sqrtRatio (M.divisor D) _; rw [h.divisor, h.eps, c.dot le c.1]
  refine ⟨c, f, fun d m => ?_, fun d a b => ?_⟩
  · show x d * (N.apply n x).invRms * _ = y d * (M.apply D y).invRms * _; rw [f, c.1 d m, h.gain d m]
  · show y d * _ * _ = 0; rw [c.2 d a b, zero_mul, zero_mul]

/-! ## Attention -/
theorem turn_congr {T T' : Vec (ℚ × ℚ)} {y y' : Vec ℚ} (h : ∀ i < 64, T i = T' i) (k : ∀ c < 128, y c = y' c) : ∀ c < 128, rotate T y c = rotate T' y' c := fun c m => by
  simp only [rotate, vec_get, h (c / 2) (by omega), k c m, k (c - 1) (by omega)]; split_ifs; exacts [by rw [k (c + 1) (by omega)], rfl]
theorem shares_congr (r : Softmax) {m} {q q' : Vec ℚ} {k k' : ℕ → Vec ℚ} (h : ∀ c < 128, q c = q' c) (g : ∀ j ≤ m, ∀ c < 128, k j c = k' j c) : let f := if r = .rounded_scores then softmaxRounded else softmaxExact
    (∀ j ≤ m, (f m q k).1 j = (f m q' k').1 j) ∧ (f m q k).2 = (f m q' k').2 := by
  have t {f f' : ℕ → ℚ} (e : ∀ j ≤ m, f j = f' j) : total (m + 1) f = total (m + 1) f' := sum_congr rfl fun j a => e j (Nat.le_of_lt_succ (mem_range.1 a))
  cases r <;> simp only [if_true, reduceCtorEq, if_false, softmaxExact, softmaxRounded, vec_get]
  · have s (j) (a : j ≤ m) : dotQ 128 q (k j) = dotQ 128 q' (k' j) := dot_congr h (g j a)
    rw [sup'_congr _ rfl fun j a => by rw [s j (Nat.le_of_lt_succ (mem_range.1 a))]]
    exact ⟨fun j a => by rw [s j a], by rw [t fun j a => by rw [s j a]]⟩
  · have s (j) (a : j ≤ m) : (total 128 fun c => roundHalfAway (2 ^ 12 * (q c * k j c))) = total 128 fun c => roundHalfAway (2 ^ 12 * (q' c * k' j c)) := sum_congr rfl fun c b => by simp only [h c (mem_range.1 b), g j a c (mem_range.1 b)]
    rw [sup'_congr _ rfl fun j a => s j (Nat.le_of_lt_succ (mem_range.1 a))]
    have u (z : ℤ) := t (f := fun j => exp2NegBin ((z - total 128 fun c => roundHalfAway (2 ^ 12 * (q c * k j c))) / 128)) fun j a => by rw [s j a]
    simp only [u]; exact ⟨fun j a => by rw [s j a], trivial⟩
def Attention.group (A : Attention) (h : ℕ) : ℕ := A.kv_map.elim (h / (A.heads / A.kv_heads)) (· h)
def Attention.start (A : Attention) (t : ℕ) : ℕ := A.mask.elim 0 fun n => t - t % n
theorem Attention.start_le (A : Attention) (t) : A.start t ≤ t := by unfold start; cases A.mask <;> simp
/-- Head h of A is head σ h of B, or adds nothing. B's other heads add nothing. -/
structure Attention.Pads (n D : ℕ) (A B : Attention) (σ : ℕ → ℕ) : Prop where
  into : ∀ h < A.heads, σ h < B.heads
  once : ∀ h < A.heads, ∀ g < A.heads, σ h = σ g → h = g
  out : ∀ h < A.heads, ∀ c < 128, Cut n D (A.o · h c) (B.o · (σ h) c)
  same : ∀ h < A.heads, (∀ d < n, ∀ c < 128, A.o d h c = 0) ∨ ∀ c < 128, ∀ d < n, A.q h c d = B.q (σ h) c d ∧ A.k (A.group h) c d = B.k (B.group (σ h)) c d ∧ A.v (A.group h) c d = B.v (B.group (σ h)) c d
  idle : ∀ p < B.heads, (∀ h < A.heads, σ h ≠ p) → ∀ d < D, ∀ c < 128, B.o d p c = 0
theorem Attention.Pads.apply {A B : Attention} {σ} (h : A.Pads n D B σ) (le : n ≤ D) {T T' : RotaryTable × RotaryTable} {r} {X Y : Vec Input} {t} (start : A.start t = B.start t)
    (turns : ∀ j ≤ t, ∀ i < 64, T.1 j i = T'.1 j i ∧ T.2 j i = T'.2 j i) (tw : ∀ j ≤ t, Twin n D (X j) (Y j)) : Cut n D (A.apply T r n X t) (B.apply T' r D Y t) := by
  refine ⟨fun d m => ?_, fun d a b => ?_⟩; swap
  · simp only [Attention.apply, rows_get, vec_get, total]; refine sum_eq_zero fun p m => dot_zero fun c k => ?_
    by_cases e : ∃ g < A.heads, σ g = p; · obtain ⟨g, l, rfl⟩ := e; exact (h.out g l c k).2 d a b
    exact h.idle p (mem_range.1 m) (fun g l z => e ⟨g, l, z⟩) d b c k
  simp only [Attention.apply, rows_get, vec_get, total]
  rw [← sum_subset (s₁ := (range A.heads).image σ) (by simpa [image_subset_iff] using h.into) fun p a b => dot_zero fun c k => h.idle p (mem_range.1 a) (by simpa using b) d (m.trans_le le) c k,
    sum_image fun a u b v => h.once a (by simpa using u) b (by simpa using v)]
  refine sum_congr rfl fun g l => ?_; replace l := mem_range.1 l
  have o (c k) := (h.out g l c k).1 d m
  rcases h.same g l with z | z; · rw [dot_zero (z d m), dot_zero fun c k => (o c k).symm.trans (z d m c k)]
  refine dot_congr (fun c k => ?_) o
  have s := B.start_le t
  have line {W W' : Mat ℚ} (e : ∀ c < 128, ∀ d < n, W c d = W' c d) (j) (a : j ≤ t) : ∀ c < 128, linear 128 n W (X j).normed c = linear 128 D W' (Y j).normed c := fun c k => (tw j a).normed.dot le (e c k)
  have := shares_congr r (m := t - B.start t) (turn_congr (fun i u => (turns t le_rfl i u).1) (line (fun c k d u => (z c k d u).1) t le_rfl))
    fun j a => turn_congr (fun i u => (turns (B.start t + j) (by omega) i u).2) (line (fun c k d u => (z c k d u).2.1) (B.start t + j) (by omega))
  simp only [Attention.start, Attention.group] at *
  rw [start, this.2, dot_congr (fun j a => this.1 j (by omega)) fun j a => by rw [line (fun c k d u => (z c k d u).2.2) _ (by omega) c k]]
theorem Attention.idle {A : Attention} (z : ∀ d < D, ∀ h < A.heads, ∀ c < 128, A.o d h c = 0) {T r X t} : ∀ d < D, A.apply T r D X t d = 0 :=
  fun d m => sum_eq_zero fun p a => dot_zero (z d m p (mem_range.1 a))

/-! ## Neurons -/
structure MLP.Pads (n D : ℕ) (M L : MLP) : Prop where
  le : M.hidden ≤ L.hidden
  into : ∀ k < M.hidden, ∀ d < n, M.gate k d = L.gate k d ∧ M.up k d = L.up k d
  down : ∀ d < n, Cut M.hidden L.hidden (M.down d) (L.down d)
  past : ∀ d, n ≤ d → d < D → ∀ k < L.hidden, L.down d k = 0
theorem MLP.Pads.apply {M L : MLP} (h : M.Pads n D L) (le : n ≤ D) {u v : Vec ℚ} (c : Cut n D u v) : Cut n D (M.apply n u) (L.apply D v) :=
  ⟨fun d m => (h.down d m).dot' h.le fun k a => by
    simp only [linear, vec_get]; rw [c.dot le fun d u => (h.into k a d u).1, c.dot le fun d u => (h.into k a d u).2], fun d a b => dot_zero (h.past d a b)⟩
theorem MLP.idle {M : MLP} (z : ∀ d < D, ∀ k < M.hidden, M.down d k = 0) {u} : ∀ d < D, M.apply D u d = 0 := fun d m => dot_zero (z d m)
def winner (n : ℕ) (f : ℕ → ℚ) : ℕ := (List.range n).findIdx fun e => ∀ e' < n, f e' ≤ f e
theorem winner_is {f : ℕ → ℚ} (some : 0 < n) : winner n f < n ∧ (∀ e < n, f e ≤ f (winner n f)) ∧ ∀ e < winner n f, f e < f (winner n f) := by
  obtain ⟨e, m, top⟩ := exists_max_image _ f (nonempty_range_iff.2 some.ne')
  have c : winner n f < (List.range n).length := List.findIdx_lt_length_of_exists ⟨e, by simpa using m, by simpa using top⟩
  have := (List.findIdx_eq c).1 rfl; simp only [List.getElem_range, decide_eq_true_eq, List.length_range] at this c
  refine ⟨c, this.1, fun j l => lt_of_not_ge fun g => ?_⟩
  have k := this.2 j l; simp at k; obtain ⟨a, b, k⟩ := k; exact k.not_ge ((this.1 a b).trans g)
/-- Copies of the first never win. -/
theorem winner_pad {f g : ℕ → ℚ} (some : 0 < n) (le : n ≤ D) (h : ∀ e < n, f e = g e) (k : ∀ e, n ≤ e → e < D → g e = g 0) : winner n f = winner D g := by
  obtain ⟨a, b, c⟩ := winner_is (f := f) some; obtain ⟨a', b', c'⟩ := winner_is (f := g) (some.trans_le le)
  have l : winner D g < n := lt_of_not_ge fun u => (c' 0 (by omega)).ne' (k _ u a')
  rcases lt_trichotomy (winner n f) (winner D g) with u | u | u
  exacts [absurd (c' _ u) (by rw [← h _ a, ← h _ l]; exact (b _ l).not_gt), u, absurd (c _ u) (by rw [h _ a, h _ l]; exact (b' _ (a.trans_le le)).not_gt)]
def MoE.expert (E : MoE) (e : ℕ) : MLP := ⟨E.hidden, E.gate e, E.up e, E.down e⟩
structure MoE.Pads (n D : ℕ) (E F : MoE) : Prop where
  sizes : 0 < E.experts ∧ E.experts ≤ F.experts ∧ E.normalize = F.normalize
  router : ∀ e < F.experts, ∀ d < n, F.router e d = E.router (if e < E.experts then e else 0) d
  expert : ∀ e < E.experts, (E.expert e).Pads n D (F.expert e)
  shared : E.shared.Pads n D F.shared
theorem MoE.Pads.apply {E F : MoE} (h : E.Pads n D F) (le : n ≤ D) {u v : Vec ℚ} (c : Cut n D u v) : Cut n D (E.apply n u) (F.apply D v) := by
  obtain ⟨some, few, same⟩ := h.sizes
  have l (e) (m : e < F.experts) : linear F.experts D F.router v e = linear E.experts n E.router u (if e < E.experts then e else 0) := (c.dot le fun d k => (h.router e m d k).symm).symm
  have b : winner E.experts (linear E.experts n E.router u) = winner F.experts (linear F.experts D F.router v) :=
    winner_pad some few (fun e m => by rw [l e (by omega), if_pos m]) fun e a m => by rw [l e m, l 0 (by omega), if_neg (by omega), ite_self]
  have lt := (winner_is (f := linear E.experts n E.router u) some).1
  have s := h.shared.apply le c
  have r (z : ℚ) := (h.expert _ lt).apply le (u := vec n fun c => u c * z) (v := vec D fun c => v c * z) ⟨fun d m => by simp [c.1 d m], fun d a m => by simp [c.2 d a m]⟩
  have l' := l _ (lt.trans_le few); rw [if_pos lt] at l'
  simp only [MoE.apply, vec_get, winner, MoE.expert] at *; rw [← b, l', same]
  exact ⟨fun d m => by simp only [s.1 d m, (r _).1 d m], fun d a m => by simp only [s.2 d a m, (r _).2 d a m, add_zero]⟩
theorem MoE.idle {E : MoE} (some : 0 < E.experts) (z : ∀ d < D, (∀ k < E.shared.hidden, E.shared.down d k = 0) ∧ ∀ e < E.experts, ∀ k < E.hidden, E.down e d k = 0) {u} : ∀ d < D, E.apply D u d = 0 := fun d m => by
  have {y} := MLP.idle (u := y) (M := E.expert _) (fun d m => (z d m).2 _ (winner_is (f := linear E.experts D E.router u) some).1)
  simp only [MoE.apply, vec_get, winner, MoE.expert] at *; rw [MLP.idle (fun d m => (z d m).1) d m, this d m, add_zero]
end KL.Eval.Bf16
