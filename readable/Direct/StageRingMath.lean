-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ring: a product of three 0/1 polynomials catches a large entry. -/
import Direct.Slab
import KL.ShortRing
import KL.Draws
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct.Ring
open Finset Function Polynomial KL
variable {F : Type} [Field F]

/-- Polynomial number i, of so many coefficients. -/
def poly (length : ℕ) (b : ℕ → F) (i : ℕ) : F[X] := ∑ k ∈ range length, monomial k (b (length * i + k))
/-- The sum of b1 b2 b3 y over columns, rows and runs. -/
def mixed (n1 n2 n3 : ℕ) (b1 b2 b3 : ℕ → F[X]) (y : (run row column : ℕ) → F) : F[X] :=
  ∑ run ∈ range n3, ∑ row ∈ range n2, ∑ column ∈ range n1, b3 run * b2 row * b1 column * C (y run row column)
def sums (n1 n2 n3 : ℕ) (b1 b2 b3 : ℕ → F) := mixed n1 n2 n3 (poly 128 b1) (poly 248 b2) (poly 488 b3)
def risk : ℚ≥0 := 1 / 2 ^ 128 + (1 / 2 ^ 122 + 2 ^ 122 / 2 ^ 249)

theorem poly_coeff (n b i k) : (poly n b i : F[X]).coeff k = if k < n then b (n * i + k) else 0 := by
  simp [poly, coeff_monomial]
theorem poly_degree (n b i) : (poly n b i : F[X]).natDegree ≤ n - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun k h => by rw [poly_coeff, if_neg (by omega)]
theorem poly_eval (n b i) (x : F) : (poly n b i).eval x = ∑ k ∈ range n, b (n * i + k) * x ^ k := by simp [poly, eval_finsetSum]
theorem poly_congr {n i} {b b' : ℕ → F} (h : ∀ k < n, b (n * i + k) = b' (n * i + k)) : poly n b i = poly n b' i :=
  sum_congr rfl fun k m => by rw [h k (mem_range.1 m)]
variable {n1 n2 n3 : ℕ} {b1 b2 b3 : ℕ → F} {y : ℕ → ℕ → ℕ → F}
theorem sums_degree : (sums n1 n2 n3 b1 b2 b3 y).natDegree < 864 := by
  refine lt_of_le_of_lt (b := 861) ?_ (by norm_num)
  unfold sums mixed
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  have := poly_degree 128 b1 k; have := poly_degree 248 b2 j; have := poly_degree 488 b3 i
  refine (natDegree_mul_C_le ..).trans (natDegree_mul_le.trans ((add_le_add_left natDegree_mul_le _).trans (by omega)))
/-- At a point the weights have rank one. -/
theorem sums_eval (x : F) : ∑ h ∈ range 864, x ^ h * (sums n1 n2 n3 b1 b2 b3 y).coeff h = ∑ run ∈ range n3, ∑ row ∈ range n2,
    ∑ column ∈ range n1, (poly 488 b3 run).eval x * (poly 248 b2 row).eval x * (poly 128 b1 column).eval x * y run row column := by
  simp only [mul_comm (x ^ _)]
  rw [← eval_eq_sum_range' sums_degree]; simp [sums, mixed, eval_finsetSum]

theorem eight {p p' q q' r r' : ℕ → F[X]} {i j k} (hi : i < n1) (hj : j < n2) (hk : k < n3) (a : ∀ t ≠ i, p t = p' t)
    (b : ∀ t ≠ j, q t = q' t) (c : ∀ t ≠ k, r t = r' t) : let m := (mixed n1 n2 n3 · · · y)
    m p q r - m p q r' - (m p q' r - m p q' r') - (m p' q r - m p' q r' - (m p' q' r - m p' q' r')) =
      (r k - r' k) * (q j - q' j) * (p i - p' i) * C (y k j i) := by
  simp only [mixed, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem k (mem_range.2 hk) fun t _ ne => by simp [c t ne],
    sum_eq_single_of_mem j (mem_range.2 hj) fun t _ ne => by simp [b t ne],
    sum_eq_single_of_mem i (mem_range.2 hi) fun t _ ne => by simp [a t ne]]
  ring
def bit (X : BitPool) (l i : ℕ) : F := if X (l, i) then 1 else 0
theorem lowest {n l i} {X X' : BitPool} (ne : ∃ k < n, X (l, n * i + k) ≠ X' (l, n * i + k)) :
    let d : F := (poly n (bit X l) i - poly n (bit X' l) i).trailingCoeff; d = 1 ∨ d = -1 := by
  intro d
  have : d ≠ 0 := mt trailingCoeff_eq_zero.1 fun e => by
    obtain ⟨k, hk, ne⟩ := ne
    have := congrArg (coeff · k) e
    simp only [coeff_sub, poly_coeff, if_pos hk, bit, coeff_zero] at this
    revert this ne; cases X _ <;> cases X' _ <;> simp
  revert this
  simp only [d, trailingCoeff, coeff_sub, poly_coeff, bit]
  split_ifs <;> simp
def Within (lo hi : ℤ) (f : F[X]) : Prop := f.natDegree < 864 ∧ ∀ h < 864, betweenF lo hi (f.coeff h)
theorem Within.sub {lo hi lo' hi'} {f g : F[X]} (a : Within lo hi f) (b : Within lo' hi' g) : Within (lo - hi') (hi - lo') (f - g) :=
  ⟨(natDegree_sub_le ..).trans_lt (max_lt a.1 b.1), fun h lt => coeff_sub f g h ▸ (a.2 h lt).sub (b.2 h lt)⟩
attribute [local irreducible] mixed poly in
theorem catches {counts : List ℕ} {l1 l2 l3 : ℕ} (apart : [l1, l2, l3].Nodup) (r1 : n1 * 128 ≤ 256 * counts.getD l1 0)
    (r2 : n2 * 248 ≤ 256 * counts.getD l2 0) (r3 : n3 * 488 ≤ 256 * counts.getD l3 0) {lo hi : ℤ} {i j k}
    (hi' : i < n1) (hj : j < n2) (hk : k < n3) (big : ¬ Small (4 * (hi - lo)) (y k j i)) :
    Pr counts (fun raw => ∀ h < 864, betweenF lo hi ((sums n1 n2 n3 (bit (tossBits raw) l1) (bit (tossBits raw) l2)
      (bit (tossBits raw) l3) y).coeff h)) ≤ up risk := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at apart
  obtain ⟨⟨a12, a13, -⟩, ⟨a23, -⟩, -⟩ := apart
  let at' (n l i : ℕ) (t : Fin n) := (l, n * i + t)
  have inj n l i : Injective (at' n l i) := fun s t e => Fin.ext (by simpa [at'] using e)
  have i23 := (inj 248 l2 j).sumElim (inj 488 l3 k) fun a b e => a23 (congrArg Prod.fst e)
  have i123 := (inj 128 l1 i).sumElim i23 (by rintro a (b | b) e; exacts [a12 (congrArg Prod.fst e), a13 (congrArg Prod.fst e)])
  let E (X1 X2 X3 : BitPool) := ∀ h < 864, betweenF lo hi ((sums n1 n2 n3 (bit X1 l1) (bit X2 l2) (bit X3 l3) y).coeff h)
  refine Pr_fiber _ i123 ?_ (fun X => E X X X) fun X => ?_
  · rintro (t | t | t) <;> have := t.2 <;> simp only [inToss, Sum.elim_inl, Sum.elim_inr, at'] <;> omega
  have off {n l i} (a a' : Fin n → Bool) t (ne : t ≠ i) :
      (poly n (bit (extend (at' n l i) a X) l) t : F[X]) = poly n (bit (extend (at' n l i) a' X) l) t := poly_congr fun s hs => by
    have : ¬ ∃ u, at' n l i u = (l, n * t + s) := fun ⟨u, e⟩ => ne <| by
      have e := congrArg (·.2 / n) e
      simpa [at', Nat.mul_add_div (Nat.zero_lt_of_lt hs), Nat.div_eq_of_lt hs, Nat.div_eq_of_lt u.2, eq_comm] using e
    rw [bit, bit, extend_apply' _ _ _ this, extend_apply' _ _ _ this]
  have low {n l i} {a a' : Fin n → Bool} (ne : a ≠ a') := lowest (F := F) (n := n) (l := l) (i := i) (X := extend (at' n l i) a X)
    (X' := extend (at' n l i) a' X) <| let ⟨t, h⟩ := ne_iff.1 ne
      ⟨t, t.2, by rwa [show (l, n * i + t) = at' n l i t from rfl, (inj ..).extend_apply, (inj ..).extend_apply]⟩
  have := Strand.box_share (fun a b c => E (extend (at' 128 l1 i) a X) (extend (at' 248 l2 j) b X) (extend (at' 488 l3 k) c X))
    fun a a' b b' c c' na nb nc h h' => big (by
      have e := eight (y := y) hi' hj hk (off (l := l1) a a') (off (l := l2) b b') (off (l := l3) c c')
      have t := congrArg trailingCoeff e
      simp only [trailingCoeff_mul] at t
      have all {X1 X2 X3} (h : E X1 X2 X3) : Within lo hi _ := ⟨sums_degree, h⟩
      obtain ⟨lt, g⟩ := (((all h.1.1).sub (all h'.1.1)).sub ((all h.2.1).sub (all h'.2.1))).sub
        (((all h.1.2).sub (all h'.1.2)).sub ((all h.2.2).sub (all h'.2.2)))
      obtain ⟨n, u, v, w⟩ := g _ ((natTrailingDegree_le_natDegree _).trans_lt lt)
      replace t := w.symm.trans t
      rw [show (C (y k j i)).trailingCoeff = y k j i by simp [trailingCoeff]] at t
      have s : y k j i = n ∨ y k j i = (-n : ℤ) := by
        rcases low (l := l1) (i := i) na with x | x <;> rcases low (l := l2) (i := j) nb with x' | x' <;>
          rcases low (l := l3) (i := k) nc with x'' | x'' <;> rw [x, x', x''] at t <;> simp [t]
      rcases s with s | s <;> exact ⟨_, by omega, by omega, s⟩)
  have other {n l i l'} (ne : l ≠ l') (a : Fin n → Bool) (Y : BitPool) : (bit (extend (at' n l i) a Y) l' : ℕ → F) = bit Y l' :=
    funext fun s => by rw [bit, bit, extend_apply' _ _ _ fun ⟨u, e⟩ => ne (congrArg Prod.fst e)]
  have base {n l i} (a : Fin n → Bool) {Y Y' : BitPool} (h : ∀ s, Y (l, s) = Y' (l, s)) :
      (bit (extend (at' n l i) a Y) l : ℕ → F) = bit (extend (at' n l i) a Y') l := funext fun s => by
    rw [bit, bit, Strand.extend_base _ _ (h s)]
  have out {n l i l'} (ne : l' ≠ l) (a : Fin n → Bool) (Y : BitPool) s : extend (at' n l i) a Y (l', s) = Y (l', s) :=
    extend_apply' _ _ _ fun ⟨u, e⟩ => ne (congrArg Prod.fst e).symm
  simp only [Fintype.card_fin] at this
  convert this using 4 with b
  simp only [E, Strand.extend_sum i123, Strand.extend_sum i23, other a12, other a13, other a23,
    base _ fun s => (out a12 _ _ s).trans (out a13 _ X s), base _ (out a23 _ X)]
  exacts [congrArg (@univ _) (Subsingleton.elim ..), rfl]

theorem sums_congr {c1 c2 c3 : ℕ → F} (h1 : ∀ i < n1 * 128, b1 i = c1 i) (h2 : ∀ i < n2 * 248, b2 i = c2 i)
    (h3 : ∀ i < n3 * 488, b3 i = c3 i) : sums n1 n2 n3 b1 b2 b3 y = sums n1 n2 n3 c1 c2 c3 y := by
  unfold sums mixed
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [mem_range] at hi hj hk
  rw [poly_congr fun t _ => h1 _ (by omega), poly_congr fun t _ => h2 _ (by omega), poly_congr fun t _ => h3 _ (by omega)]
section
variable {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p)
def pool (n : ℕ) (x : ℕ → ℕ) (i : ℕ) : ZMod p := (Made.bits [n - 1]).val gen x [i]
theorem pool_eq {n i l} (raw : Raw) (h : i < n) : pool gen n (raw l) i = bit (tossBits raw) l i := by
  rw [pool, bits_val gen (by simp; omega)]; simp [flat, volume, bit, tossBits]; rfl
theorem pool_bit (n x i) : Bit (pool gen n x i) := by
  by_cases h : i ≤ n - 1
  · rw [pool, bits_val gen (by simpa using h)]; split <;> simp [Bit]
  · exact .inl (if_neg (by simpa [Made.shape] using h))
/-- If the sums of all tensors are in their ranges, all entries are small. -/
def Lucky {ι : Type} (n1 n2 n3 : ℕ) (y : ι → ℕ → ℕ → ℕ → F) (lo hi : ι → ℤ) (b1 b2 b3 : ℕ → F) : Prop :=
  (∀ g, ∀ h < 864, betweenF (lo g) (hi g) ((sums n1 n2 n3 b1 b2 b3 (y g)).coeff h)) →
    ∀ g, ∀ run < n3, ∀ row < n2, ∀ column < n1, Small (4 * (hi g - lo g)) (y g run row column)
theorem luck {ι : Type} (y : ι → ℕ → ℕ → ℕ → ZMod p) (lo hi : ι → ℤ) :
    Pr [ceilDiv (n1 * 128) 256, ceilDiv (n2 * 248) 256, ceilDiv (n3 * 488) 256] (fun raw => ¬ Lucky n1 n2 n3 y lo hi
      (pool gen (n1 * 128) (raw 0)) (pool gen (n2 * 248) (raw 1)) (pool gen (n3 * 488) (raw 2))) ≤ up risk := by
  simp only [Lucky, Classical.not_imp]
  refine Pr_unless fun no => ?_
  push Not at no
  obtain ⟨g, k, hk, j, hj, i, hi', big⟩ := no
  have room n : n ≤ 256 * ceilDiv n 256 := by unfold ceilDiv; omega
  refine (Pr_mono fun raw h => ?_).trans (catches (l1 := 0) (l2 := 1) (l3 := 2) (by decide) (room _) (room _) (room _) hi' hj hk big)
  exact sums_congr (y := y g) (fun _ => pool_eq gen raw) (fun _ => pool_eq gen raw) (fun _ => pool_eq gen raw) ▸ h g
end

/-! ## Tensors one behind the other -/
section
variable (N : ℕ) (runs rows columns : ℕ → ℕ) (y : ℕ → ℕ → ℕ → ℕ → F)
def first (i : ℕ) : ℕ := ∑ t ∈ range i, runs t
def stack {α : Type} [AddCommMonoid α] (y : ℕ → ℕ → ℕ → ℕ → α) (run row column : ℕ) : α := ∑ i ∈ range N, ∑ t ∈ range (runs i),
  if run = first runs i + t ∧ row < rows i ∧ column < columns i then y i t row column else 0
variable {N runs rows columns y}
theorem first_le {i j} (h : i < j) : first runs i + runs i ≤ first runs j := sum_range_succ runs i ▸ sum_le_sum_of_subset (range_mono h)
theorem stack_at {i t row column} (hi : i < N) (ht : t < runs i) (hr : row < rows i) (hc : column < columns i) :
    stack N runs rows columns y (first runs i + t) row column = y i t row column := by
  rw [stack, sum_eq_single_of_mem i (mem_range.2 hi) fun j _ ne => sum_eq_zero fun s hs => if_neg fun e => ?_,
    sum_eq_single_of_mem t (mem_range.2 ht) fun s _ ne => if_neg fun e => ne (by omega), if_pos ⟨rfl, hr, hc⟩]
  have := mem_range.1 hs
  rcases ne.lt_or_gt with h | h <;> have := first_le (runs := runs) h <;> omega
theorem stack_sum {R : Type} [CommRing R] {y : ℕ → ℕ → ℕ → ℕ → R} (h1 : ∀ i < N, columns i ≤ n1) (h2 : ∀ i < N, rows i ≤ n2) (w : ℕ → ℕ → ℕ → R) :
    ∑ run ∈ range (first runs N), ∑ row ∈ range n2, ∑ column ∈ range n1, w run row column * stack N runs rows columns y run row column =
      ∑ i ∈ range N, ∑ t ∈ range (runs i), ∑ row ∈ range (rows i), ∑ column ∈ range (columns i),
        w (first runs i + t) row column * y i t row column := by
  simp only [stack, mul_sum]
  simp only [sum_comm (t := range N)]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_comm (t := range (runs i))]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at hi ht
  have := first_le (runs := runs) hi
  rw [sum_eq_single_of_mem (first runs i + t) (mem_range.2 (by omega)) fun _ _ ne => by simp [ne]]
  refine (sum_subset_zero_on_sdiff (range_mono (h2 i hi)) (fun r hr => ?_) fun r hr =>
    sum_subset_zero_on_sdiff (range_mono (h1 i hi)) (fun c hc => ?_) fun c hc => ?_).symm <;> simp only [mem_sdiff, mem_range] at * <;> simp [*]
end

/-! ## Honest sums are short -/
theorem _root_.Readable.Direct.Small.sum {ι : Type} {s : Finset ι} {R : ι → ℤ} {x : ι → F} (h : ∀ i ∈ s, Small (R i) (x i)) :
    Small (∑ i ∈ s, R i) (∑ i ∈ s, x i) := by
  choose! n a b c using h
  exact ⟨∑ i ∈ s, n i, sum_neg_distrib R ▸ sum_le_sum a, sum_le_sum b, by rw [Int.cast_sum, sum_congr rfl c]⟩
theorem _root_.Readable.Direct.Small.mono {R R' : ℤ} {x : F} (h : Small R x) (le : R ≤ R') : Small R' x :=
  let ⟨n, a, b, c⟩ := h; ⟨n, by omega, by omega, c⟩
theorem _root_.Readable.Direct.Small.zero {R : ℤ} {x : F} (h : Small R x) : Small R (0 : F) :=
  let ⟨n, a, b, c⟩ := h; ⟨0, by omega, by omega, by simp⟩
theorem times_small {R : ℤ} {f : F[X]} {n i : ℕ} {b : ℕ → F} (bits : ∀ i, Bit (b i)) (h : ∀ k, Small R (f.coeff k)) (k) :
    Small (n * R) ((f * poly n b i).coeff k) := by
  rw [poly, mul_sum, finsetSum_coeff]
  refine (Small.sum (R := fun _ => R) fun t _ => ?_).mono (by simp)
  rcases bits (n * i + t) with e | e <;> rw [e]
  · simpa using (h 0).zero
  · rw [← X_pow_eq_monomial, coeff_mul_X_pow']; split; exacts [h _, (h 0).zero]
theorem three_small {a b c i j t : ℕ} {M : ℤ} {y : F} (h1 : ∀ i, Bit (b1 i)) (h2 : ∀ i, Bit (b2 i)) (h3 : ∀ i, Bit (b3 i))
    (h : Small M y) (k) : Small (M * a * b) ((poly c b3 i * poly b b2 j * poly a b1 t * C y).coeff k) := by
  rw [mul_right_comm (poly c b3 i * _), mul_right_comm (poly c b3 i)]
  refine (times_small h1 (times_small (R := M) h2 fun k => ?_) k).mono (le_of_eq (by ring))
  rw [coeff_mul_C, poly_coeff]
  split
  · rcases h3 (c * i + k) with e | e <;> rw [e]; exacts [by simpa using h.zero, by simpa using h]
  · simpa using h.zero
theorem sums_small {M : ℕ → ℕ → ℕ → ℤ} (h1 : ∀ i, Bit (b1 i)) (h2 : ∀ i, Bit (b2 i)) (h3 : ∀ i, Bit (b3 i))
    (h : ∀ run < n3, ∀ row < n2, ∀ column < n1, Small (M run row column) (y run row column)) (k) :
    Small ((∑ run ∈ range n3, ∑ row ∈ range n2, ∑ column ∈ range n1, M run row column) * (128 : ℕ) * (248 : ℕ))
      ((sums n1 n2 n3 b1 b2 b3 y).coeff k) := by
  simp only [sums, mixed, finsetSum_coeff, sum_mul]
  exact .sum fun i hi => .sum fun j hj => .sum fun t ht => three_small h1 h2 h3 (h i (mem_range.1 hi) j (mem_range.1 hj) t (mem_range.1 ht)) k
end Readable.Direct.Ring
