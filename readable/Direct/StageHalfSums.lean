-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The equations of step 6: corners, lanes, and syndromes by number. -/
import Direct.StageHalfMath
import Direct.IndexSums
import KL.CompleteCube
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open Finset KL Function
variable {F : Type} [Field F] {L : Layout} {all : List (Layout.Left F)} {X : Wide F}
namespace Layout
theorem squares_mix (f g : Row F) (c : F) : L.squares all (f + c • g) = L.squares all f + c * L.squares all g := by
  simp only [squares, ← List.sum_map_mul_left, ← List.sum_map_add, adds, places, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_add_distrib, ← mul_sum, mul_add, mul_left_comm _ c]
theorem linear_mix (card lane) (f g : Row F) (c : F) :
    L.linear all card lane (f + c • g) = L.linear all card lane f + c * L.linear all card lane g := by
  simp only [linear, ← List.sum_map_mul_left, ← List.sum_map_add, adds, places, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_add_distrib, mul_add, mul_left_comm _ c, ← mul_sum _ _ c]
  exact congrArg _ (List.map_congr_left fun _ _ => add_add_add_comm ..)
theorem squares_line (f g : Row F) (t : F) : L.squares all ((f + t • g) * (f + t • g)) =
    L.squares all (f * f) + 2 * t * L.squares all (f * g) + t ^ 2 * L.squares all (g * g) := by
  rw [← squares_mix, ← squares_mix]; congr 1; funext s x; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem onRows_add (a b : ℕ → F) (c : F) (card lane) :
    L.onRows (fun i => a i + c * b i) X card lane = L.onRows a X card lane + c • L.onRows b X card lane := by
  simp only [onRows, add_smul, sum_add_distrib, smul_sum, mul_smul]
/-- **a Q b + a l by the corners a + b and a - b.** -/
theorem by_corners (a b : ℕ → F) {half : F} (h : 2 * half = 1) : let u i := a i + b i; let v i := a i - b i
    L.Q all X a b + L.l all X a = half ^ 2 * L.Q all X u u - half ^ 2 * L.Q all X v v + (half * L.l all X u + half * L.l all X v) := by
  have u := onRows_add (L := L) (X := X) a b 1; have v := onRows_add (L := L) (X := X) a b (-1)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at u v
  simp only [Q, l, u, v, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, squares_line, linear_mix]
  refine sum_congr rfl fun card _ => sum_congr rfl fun lane _ => ?_
  linear_combination (-(1 + 2 * half) * L.squares all (L.onRows a X card lane * L.onRows b X card lane) -
    L.linear all card lane (L.onRows a X card lane)) * h
/-- What the rounds on lanes and cards leave of both terms, if the fold is f. -/
def folded (L : Layout) (all : List (Left F)) (ofQ ofL : F) (onCard onLane : ℕ → F) (f : Row F) : F := ofQ * L.squares all (f * f) +
  ofL * ∑ card ∈ range L.half, ∑ lane ∈ range 32, onCard card * onLane lane * L.linear all card lane f
end Layout

/-- Affine in each variable. -/
def AffineIn {α : Type} [AddCommGroup α] [Module F α] (f : (ℕ → F) → α) : Prop :=
  ∀ r i, ∃ u v, ∀ t, f (update r i t) = u + t • v
theorem affine_eqF (n h : ℕ) : AffineIn fun r : ℕ → F => eqF r n h := fun r i => by
  induction n with
  | zero => exact ⟨1, 0, by simp [eqF]⟩
  | succ n ih =>
    obtain ⟨u, v, k⟩ := ih
    simp only [eqF, prod_range_succ] at k ⊢
    obtain rfl | ne := eq_or_ne n i
    · have this t : ∏ b ∈ range n, lineWeights (update r n t b) (h / 2 ^ b % 2) = eqF r n h :=
        prod_congr rfl fun b hb => by rw [update_of_ne (mem_range.1 hb).ne]
      simp only [this, update_self]
      generalize eqF r n h = c
      unfold lineWeights; split
      exacts [⟨0, c, fun t => by simp [mul_comm]⟩, ⟨c, -c, fun t => by simp; ring⟩]
    · exact ⟨u * _, v * _, fun t => by rw [k, update_of_ne ne, add_mul, smul_mul_assoc]⟩
theorem AffineIn.sum {α : Type} [AddCommGroup α] [Module F α] {w : ℕ → (ℕ → F) → F} (h : ∀ j, AffineIn (w j)) (n) (x : ℕ → α) :
    AffineIn fun r => ∑ j ∈ range n, w j r • x j := fun r i => by
  choose u v k using fun j => h j r i
  exact ⟨∑ j ∈ range n, u j • x j, ∑ j ∈ range n, v j • x j, fun t => by simp [k, add_smul, sum_add_distrib, smul_sum, mul_smul]⟩
/-- Sums over cards and lanes, by the number whose bits the rounds bind. -/
theorem sum_lanes {α : Type} [AddCommMonoid α] (g : ℕ → ℕ → α) : ∑ card ∈ range L.half, ∑ lane ∈ range 32, g card lane =
    ∑ v ∈ range (2 ^ (5 + L.w)), g (v / 32) (8 * (v % 4) + v / 4 % 8) := by
  rw [pow_add, sum_blocks _ (2 ^ 5)]
  refine sum_congr rfl fun card _ => ?_
  rw [sum_blocks _ 8 4, sum_comm, show 2 ^ 5 = 4 * 8 from rfl, sum_blocks _ 4 8]
  exact sum_congr rfl fun low a => sum_congr rfl fun high b => by
    have := mem_range.1 a; have := mem_range.1 b
    rw [show (4 * 8 * card + (4 * low + high)) / 4 = 8 * card + low by omega]; congr 1 <;> omega
theorem eqF_lanes (r : ℕ → F) (w v : ℕ) : eqF (fun i => r (5 + i)) w (v / 32) * onLanes r (8 * (v % 4) + v / 4 % 8) = eqF r (5 + w) v := by
  conv_rhs => rw [show v = 2 ^ 2 * (2 ^ 3 * (v / 32) + v / 4 % 8) + v % 4 by omega, show 5 + w = 2 + (3 + w) by omega,
    eqF_add _ _ _ _ (by omega), eqF_add _ _ _ _ (by omega)]
  rw [onLanes, show (8 * (v % 4) + v / 4 % 8) / 8 = v % 4 by omega, show (8 * (v % 4) + v / 4 % 8) % 8 = v / 4 % 8 by omega]
  simp only [← add_assoc]; ring
theorem shallow_of {f : F → F} (a b c d : F) (h : ∀ t, f t = a + b * t + c * t ^ 2 + d * t ^ 3) : Shallow 3 f ∧ (d = 0 → Shallow 2 f) :=
  open Polynomial in ⟨⟨C a + C b * X + C c * X ^ 2 + C d * X ^ 3, by compute_degree, by simpa using h⟩,
    fun z => ⟨C a + C b * X + C c * X ^ 2, by compute_degree, by simpa [z] using h⟩⟩
/-- A corner of the cube. -/
def bitsAt (v b : ℕ) : F := (v / 2 ^ b % 2 : ℕ)
theorem sum_bitsAt {α : Type} [AddCommMonoid α] [Module F α] {n v} (h : v < 2 ^ n) (x : ℕ → α) :
    ∑ j ∈ range (2 ^ n), eqF (bitsAt v : ℕ → F) n j • x j = x v := by
  rw [sum_congr rfl fun j hj => by rw [eq_bits (w := bitsAt v) (mem_range.1 hj) h fun _ _ => rfl]]; simp [h]
namespace Layout
theorem Q_line (u v : ℕ → F) (t : F) : L.Q all X (u + t • v) (u + t • v) =
    L.Q all X u u + 2 * t * L.Q all X u v + t ^ 2 * L.Q all X v v := by
  simp only [Q, show u + t • v = fun i => u i + t * v i from rfl, onRows_add, squares_line, sum_add_distrib, mul_sum]
theorem l_line (u v : ℕ → F) (t : F) : L.l all X (u + t • v) = L.l all X u + t * L.l all X v := by
  simp only [l, show u + t • v = fun i => u i + t * v i from rfl, onRows_add, linear_mix, sum_add_distrib, mul_sum]
variable (L all X)
/-- The polynomial of the sum-check over the corners. -/
def atCorners (S : Samples F) (s s' r : ℕ → F) : F := (∑ j ∈ range 4, eqF r 2 j * s j) * L.Q all X (S.lambda L r) (S.lambda L r) +
  (∑ j ∈ range 4, eqF r 2 j * s' j) * L.l all X (S.lambda L r)
/-- The polynomial of the sum-check over lanes and cards. -/
def atLanes (ofQ ofL : F) (lambda r : ℕ → F) : F := let onCard := eqF (fun i => r (5 + i)) L.w
  L.folded all ofQ ofL onCard (onLanes r) (L.fold lambda onCard (onLanes r) X)
variable {L all X}
theorem lambda_eq (S : Samples F) (r) : S.lambda L r = ∑ j ∈ range (2 ^ 2), eqF r 2 j • S.corner L j := by
  funext row; simp only [Finset.sum_apply]; rfl
theorem corners_shallow (S s s' r i) : Shallow 3 fun t => L.atCorners all X S s s' (update r i t) := by
  obtain ⟨a, b, h⟩ := AffineIn.sum (affine_eqF 2) 4 s r i; obtain ⟨a', b', h'⟩ := AffineIn.sum (affine_eqF 2) 4 s' r i
  obtain ⟨u, v, k⟩ := AffineIn.sum (affine_eqF 2) (2 ^ 2) (S.corner L) r i
  simp only [smul_eq_mul] at h h'
  simp only [atCorners, lambda_eq, h, h', k, Q_line, l_line]
  generalize L.Q all X u u = x; generalize L.Q all X u v = y; generalize L.Q all X v v = w; generalize L.l all X u = m; generalize L.l all X v = n
  exact (shallow_of (a * x + a' * m) (2 * a * y + b * x + a' * n + b' * m) (a * w + 2 * b * y + b' * n) (b * w) fun t => by ring).1
theorem corners_sum (S : Samples F) {half : F} (h : 2 * half = 1) :
    ∑ v ∈ range (2 ^ 2), L.atCorners all X S ([half ^ 2, -half ^ 2].getD · 0) ([half, half].getD · 0) (bitsAt v) =
      L.Q all X S.a S.b + L.l all X S.a := by
  rw [sum_congr rfl fun v hv => by
    have k (x : ℕ → F) : ∑ j ∈ range 4, eqF (bitsAt v) 2 j * x j = x v := sum_bitsAt (F := F) (mem_range.1 hv) x
    rw [atCorners, lambda_eq, sum_bitsAt (mem_range.1 hv), k, k], by_corners _ _ h]
  have a : S.corner L 0 = fun i => S.a i + S.b i := rfl
  have b : S.corner L 1 = fun i => S.a i - S.b i := rfl
  simp [sum_range_succ, a, b]; ring
theorem atLanes_eq (ofQ ofL : F) (lambda r) : let card v := v / 32; let lane v := 8 * (v % 4) + v / 4 % 8
    let f := ∑ v ∈ range (2 ^ (5 + L.w)), eqF r (5 + L.w) v • L.onRows lambda X (card v) (lane v)
    L.atLanes all X ofQ ofL lambda r = ofQ * L.squares all (f * f) +
      ofL * ∑ v ∈ range (2 ^ (5 + L.w)), eqF r (5 + L.w) v • L.linear all (card v) (lane v) f := by
  simp only [atLanes, folded, fold, sum_lanes, eqF_lanes, smul_eq_mul]
theorem lanes_shallow (ofQ ofL lambda r i) : Shallow 2 fun t => L.atLanes all X ofQ ofL lambda (update r i t) := by
  have A {α : Type} [AddCommGroup α] [Module F α] (x : ℕ → ℕ → α) :=
    AffineIn.sum (affine_eqF (5 + L.w)) (2 ^ (5 + L.w)) (fun v => x (v / 32) (8 * (v % 4) + v / 4 % 8)) r i
  obtain ⟨u, v, k⟩ := A (L.onRows lambda X)
  obtain ⟨a, b, h⟩ := A (L.linear all · · u); obtain ⟨a', b', h'⟩ := A (L.linear all · · v)
  refine (shallow_of (ofQ * L.squares all (u * u) + ofL * a) (2 * ofQ * L.squares all (u * v) + ofL * (b + a'))
    (ofQ * L.squares all (v * v) + ofL * b') 0 fun t => ?_).2 rfl
  simp only [atLanes_eq, k, squares_line, linear_mix, smul_add, sum_add_distrib, h, ← mul_smul_comm, ← mul_sum, h']
  simp only [smul_eq_mul]; ring
theorem lanes_sum (ofQ ofL : F) (lambda) : ∑ v ∈ range (2 ^ (5 + L.w)), L.atLanes all X ofQ ofL lambda (bitsAt v) =
    ofQ * L.Q all X lambda lambda + ofL * L.l all X lambda := by
  simp only [Q, l, sum_lanes, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v hv => by simp only [atLanes_eq, sum_bitsAt (mem_range.1 hv)]
/-- The numbers of w bits that the table t spells, on (side, q). -/
def spelled (L : Layout) (t : Slab) (w : ℕ) (θ : Tabs F) : Wide F := fun card row lane side q =>
  ∑ b ∈ range w, 2 ^ b * θ t.id [L.half * side + card, 0, q, w * row + b, lane]
theorem read_spelled {t : Slab} {w} (room : L.rows * w ≤ t.J2 * t.rows) (θ : Tabs F) (lambda onCard onLane ζ onBit : ℕ → F)
    (h : ∀ k, onBit k = if k < L.rows * w then lambda (k / w) * 2 ^ (k % w) else 0) {side} (hs : side < L.sides) :
    ∑ card ∈ range L.half, ∑ j2 ∈ range t.J2, ∑ row ∈ range t.rows, onCard card * onBit (t.rows * j2 + row) *
      t.read L.cards (ζ · * onLane ·) θ [L.half * side + card, 0, j2, row] =
    ∑ q ∈ range t.A, ζ q * L.fold lambda onCard onLane (L.spelled t w θ) side q := by
  simp only [fold, onRows, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_comm (s := range t.A) (t := range L.half)]
  refine sum_congr rfl fun card hc => ?_
  have lt : L.half * side + card < L.cards := Run.below hs (mem_range.1 hc)
  rw [sum_congr rfl fun j2 a => sum_congr rfl fun row b => by
      have := mem_range.1 a; have := mem_range.1 b
      rw [Slab.read, clip_in _ (.cons (by omega) (.cons zero_le (.cons (by omega) (.cons (by omega) .nil))))]]
  simp only [Slab.entry, List.getD_cons_succ, List.getD_cons_zero]
  rw [← sum_blocks fun k => onCard card * onBit k * ∑ a ∈ range t.A, ∑ lane ∈ range 32, ζ a * onLane lane * θ t.id [_, 0, a, k, lane],
    ← sum_subset (range_mono (show w * L.rows ≤ _ by rwa [mul_comm, mul_comm t.rows])) fun k _ out => by
      rw [h, if_neg (by simpa [mul_comm] using out)]; simp, sum_blocks]
  simp only [mul_sum, spelled, sum_comm (t := range t.A), sum_comm (s := range w) (t := range 32), sum_comm (s := range L.rows) (t := range 32)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ a => sum_congr rfl fun _ b => ?_
  rw [h, if_pos (Run.below (mem_range.1 a) (mem_range.1 b)), (Run.split_at (mem_range.1 b)).1, (Run.split_at (mem_range.1 b)).2]; ring
end Layout
theorem samples_risk {p k g e : ℕ} [Big p] (hk : k ≤ 11) (hg : g ≤ 30) (he : e ≤ 2 ^ 20) :
    errPoints p k g (k + 6) + errPair p e ≤ slack * (2 : ℕ) / p := by
  have low := Big.low (p := p)
  have a : 2 * ((k + 2) * (g + k) ^ (k + 6)) ≤ p := le_trans (by
    calc _ ≤ 2 * (13 * 41 ^ (k + 6)) := by gcongr <;> omega
      _ ≤ 2 * (13 * 41 ^ 17) := by gcongr <;> omega) (by omega)
  have pos : (0 : ℚ≥0) < p := by exact_mod_cast (by omega : 0 < p)
  rw [errPoints, errPair, mul_div_assoc, div_eq_mul_one_div slack, ← mul_add, show ((2 : ℕ) : ℚ≥0) = 1 / 2 + 3 / 2 by norm_num, add_div]
  refine mul_le_mul_right (add_le_add ?_ ?_) _
  · rw [div_pow, ← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (le_of_eq (by ring)).trans ((Nat.mul_le_mul_left (p ^ (k + 5)) a).trans_eq (by ring))
  · rw [div_div, div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < p - e)) (by positivity)]
    exact_mod_cast (by omega : 1 * (2 * p) ≤ 3 * (p - e))
end Direct

namespace Matrix
open Direct Finset KL
variable {F : Type} [Field F] (A : Matrix) (v : ℕ)
/-- The held syndrome that has the samples' weight number n. -/
def heldAt (n : ℕ) : Option ℕ := let t := n / 2 ^ log2 (16 - v); let l := n % 2 ^ log2 (16 - v)
  if l < 16 - v ∧ t % 4 < 3 ∧ t / 8 < A.inHalf (t % 4) then some (A.syndrome (t % 4) (t / 4 % 2) (t / 8) (v + l)) else none
def heldRoom : ℕ := 2 ^ log2 (16 - v) * 4 * (2 * A.blocks)
/-- Numbers on (side, q) as numbers on the committed syndromes. -/
def bySyndrome (sides : ℕ) (y : (side q : ℕ) → F) (o : ℕ) : F :=
  if h : ∃ x : ℕ × ℕ, x.1 < sides ∧ x.2 < A.count v sides ∧ A.committedAt v sides x.1 x.2 = o then y h.choose.1 h.choose.2 else 0
variable {A v} {c : ℕ} (fits : A.Fits c)
include fits
theorem exists_syndrome {o} (h : o < A.syndromes) : ∃ j < 3, ∃ h < 2, ∃ b < A.inHalf j, A.syndrome j h b (o % 16) = o := by
  have k j (hj : j < 3) (a : A.firstBlock j ≤ o / 16) (b : o / 16 < A.firstBlock (j + 1)) : ∃ h < 2, ∃ b < A.inHalf j, A.syndrome j h b (o % 16) = o := by
    have := blocks_ok fits hj
    by_cases low : o / 16 < A.firstBlock j + A.inHalf j
    · exact ⟨0, by omega, o / 16 - A.firstBlock j, by omega, by rw [syndrome]; omega⟩
    · exact ⟨1, by omega, o / 16 - A.firstBlock j - A.inHalf j, by omega, by rw [syndrome]; omega⟩
  have := blocks_ok fits (j := 0) (by omega)
  by_cases a : o / 16 < A.firstBlock 1; · exact ⟨0, by omega, k 0 (by omega) (by simp [firstBlock]) a⟩
  by_cases b : o / 16 < A.firstBlock 2; · exact ⟨1, by omega, k 1 (by omega) (by omega) b⟩
  exact ⟨2, by omega, k 2 (by omega) (by omega) (by show _ < A.firstBlock 3; omega)⟩
theorem bySyndrome_at {sides o} (two : sides = 1 ∨ sides = 2) (h : o < A.syndromes) (low : o % 16 < v) :
    ∃ s < sides, ∃ q < A.count v sides, A.committedAt v sides s q = o ∧ ∀ y : ℕ → ℕ → F, A.bySyndrome v sides y o = y s q := by
  have : ∃ x : ℕ × ℕ, x.1 < sides ∧ x.2 < A.count v sides ∧ A.committedAt v sides x.1 x.2 = o := by
    obtain ⟨j, hj, h, hh, b, hb, e⟩ := exists_syndrome fits h
    obtain ⟨s, hs, h', hh', rfl⟩ : ∃ s < sides, ∃ h' < 2 / sides, h = 2 / sides * s + h' := by
      rcases two with rfl | rfl; exacts [⟨0, by omega, h, hh, by omega⟩, ⟨h, hh, 0, by omega, by omega⟩]
    exact ⟨(s, _), hs, (numberOf_lt fits two hj hh' hb low).2.2, (committedAt_number fits two s hj hh' hb low).trans e⟩
  exact ⟨_, this.choose_spec.1, _, this.choose_spec.2.1, this.choose_spec.2.2, fun y => dif_pos this⟩
omit fits in
theorem heldAt_eq {j h l} (b) (hj : j < 4) (hh : h < 2) (hl : l < 2 ^ log2 (16 - v)) : A.heldAt v (2 ^ log2 (16 - v) * (j + 4 * (2 * b + h)) + l) =
    if l < 16 - v ∧ j < 3 ∧ b < A.inHalf j then some (A.syndrome j h b (v + l)) else none := by
  simp only [heldAt, KL.Run.split_at hl, show (j + 4 * (2 * b + h)) % 4 = j by omega, show (j + 4 * (2 * b + h)) / 8 = b by omega,
    show (j + 4 * (2 * b + h)) / 4 % 2 = h by omega]
theorem held_covers {o} (h : o < A.syndromes) (high : v ≤ o % 16) : ∃ n < A.heldRoom v, A.heldAt v n = some o := by
  obtain ⟨j, hj, h, hh, b, hb, e⟩ := exists_syndrome fits h
  have lt : o % 16 - v < 2 ^ log2 (16 - v) := lt_of_lt_of_le (by omega) (Nat.le_pow_clog one_lt_two _)
  have := blocks_ok fits hj
  exact ⟨_, (KL.Run.below (show j + 4 * (2 * b + h) < 4 * (2 * A.blocks) by omega) lt).trans_eq (by rw [heldRoom]; ring),
    by rw [heldAt_eq b (by omega) hh lt, if_pos ⟨by omega, hj, hb⟩, Nat.add_sub_cancel' high, e]⟩
theorem sum_held (z y : ℕ → F) : ∑ n ∈ .range (A.heldRoom v), z n * (A.heldAt v n).elim 0 y = ∑ j ∈ .range 3, ∑ h ∈ .range 2,
    ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range (16 - v), z (2 ^ log2 (16 - v) * (j + 4 * (2 * b + h)) + l) * y (A.syndrome j h b (v + l)) := by
  rw [heldRoom, mul_assoc, sum_blocks, sum_blocks _ 4, sum_comm, sum_range_succ, sum_eq_zero (s := .range (2 * _)), add_zero]
  · refine sum_congr rfl fun j a => ?_
    replace a := mem_range.1 a
    rw [sum_blocks, sum_comm]
    refine sum_congr rfl fun h b => (sum_subset (range_mono (blocks_ok fits a).2.2.2.1) fun x _ out => sum_eq_zero fun l d => ?_).symm.trans
      (sum_congr rfl fun x d => (sum_subset (range_mono (Nat.le_pow_clog one_lt_two _)) fun l d out => ?_).symm.trans (sum_congr rfl fun l e => ?_))
    iterate 2 rw [add_comm _ j, heldAt_eq x (by omega) (mem_range.1 b) (mem_range.1 d), if_neg (by simp_all)]; simp
    rw [add_comm _ j, heldAt_eq x (by omega) (mem_range.1 b) ((mem_range.1 e).trans_le (Nat.le_pow_clog one_lt_two _)), if_pos (by simp_all)]; rfl
  · exact fun t _ => sum_eq_zero fun l d => by simp [heldAt, KL.Run.split_at (mem_range.1 d)]
end Matrix
end Readable
