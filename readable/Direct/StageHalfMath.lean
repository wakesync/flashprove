-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 6 of a stage on plain values: the samples carry nearness from the fold back to the matrix. -/
import Direct.Slab
import KL.HalfRule
import KL.ShortDraw
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open Finset KL
section
variable {F : Type} [Field F]
theorem eqF_add (z : ℕ → F) (a b : ℕ) {x : ℕ} (y : ℕ) (hx : x < 2 ^ a) :
    eqF z (a + b) (2 ^ a * y + x) = eqF z a x * eqF (fun i => z (a + i)) b y := by
  rw [eqF, prod_range_add]
  refine congrArg₂ _ (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i _ => ?_)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
    rw [show 2 ^ (i + d + 1) * y = 2 ^ i * (2 * (2 ^ d * y)) by ring, Nat.mul_add_div (by positivity), Nat.mul_add_mod]
  · rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hx, add_zero]
theorem sum_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∀ b, ∑ i ∈ range (a * b), f i = ∑ y ∈ range b, ∑ x ∈ range a, f (a * y + x)
  | 0 => rfl
  | b + 1 => by rw [mul_add_one, sum_range_add, sum_blocks f a b, sum_range_succ]
theorem sum_eqF (z : ℕ → F) : ∀ g, ∑ h ∈ range (2 ^ g), eqF z g h = 1
  | 0 => by simp [eqF]
  | g + 1 => by
    rw [pow_succ, sum_blocks, sum_congr rfl fun y _ => sum_congr rfl fun x hx => eqF_add z g 1 y (mem_range.1 hx)]
    simp only [← sum_mul, sum_eqF z g]; simp [eqF, lineWeights, sum_range_succ]
theorem folds_number {i : ℕ} : ∀ (ts : List F) {f : List ℕ → F} {g : ℕ → F},
    (∀ l, In l (.replicate ts.length 1) → f (i :: l) = g (Nat.ofDigits 2 l)) →
    foldsF ts f [i] = ∑ h ∈ range (2 ^ ts.length), eqF (ts.getD · 0) ts.length h * g h
  | [], _, _, h => by simpa [foldsF, eqF] using h [] .nil
  | t :: ts, f, g, h => by
    rw [folds_cons, folds_number ts (g := fun n => (1 - t) * g (2 * n) + t * g (2 * n + 1)) fun l hl => by
      rw [fold_line, h _ (.cons (by omega) hl), h _ (.cons le_rfl hl)]; simp [Nat.ofDigits_cons, add_comm],
      List.length_cons, pow_succ', sum_blocks, add_comm ts.length]
    refine sum_congr rfl fun y _ => ?_
    have k x hx := eqF_add ((t :: ts).getD · 0) 1 ts.length (x := x) y hx
    simp only [pow_one, add_comm 1, List.getD_cons_succ] at k
    rw [sum_range_succ, sum_range_one, add_comm 1, k 0 (by omega), k 1 (by omega)]
    simp [eqF, lineWeights]; ring

/-- Two row weights, the coins c, and for each sample g coins on the held syndromes and then those of its point. -/
structure Samples (F : Type) where
  (a b c : ℕ → F) (count g held : ℕ) (heldAt : ℕ → Option ℕ) (w : (j b : ℕ) → F)
/-- The rounds so far: each coin, with the samples' slopes (not read in the first two). -/
abbrev Rounds (F : Type) := List (F × (ℕ → F))
def onLanes (r : ℕ → F) (lane : ℕ) : F := eqF r 2 (lane / 8) * eqF (fun i => r (2 + i)) 3 (lane % 8)
/-- Lane and card as bits, in the order of the rounds. -/
def byBits (G : (card row lane i : ℕ) → F) (l : List ℕ) : F := let v := Nat.ofDigits 2 (l.drop 2)
  G (v / 32) (l.getD 1 0) (8 * (v % 4) + v / 4 % 8) (l.headD 0)
namespace Samples
variable (S : Samples F) (C : Checks F) (L : Layout) (e : ℕ) (R : Wide F) (Y : ℕ → ℕ → ℕ → Sums F)
def corner (j row : ℕ) : F := if j = 0 then S.a row + S.b row else if j = 1 then S.a row - S.b row else S.c (L.rows * (j - 2) + row)
def lambda (r : ℕ → F) (row : ℕ) : F := ∑ j ∈ range 4, eqF r 2 j * S.corner L j row
/-- Sample j of the held syndromes. -/
def take (j : ℕ) (y : Sums F) : F := ∑ h ∈ range S.held, eqF (S.w j) S.g h * (S.heldAt h).elim 0 y
/-- What the values at the corners and the slopes say of sample j. -/
def claimed (val : (j corner : ℕ) → F) (j b : ℕ) : Rounds F → F
  | [] => val j (2 * b)
  | [x] => (1 - x.1) * val j (2 * b) + x.1 * val j (2 * b + 1)
  | x :: y :: rest => ∑ i ∈ range 4, eqF ([x.1, y.1].getD · 0) 2 i * val j i +
      (rest.zipIdx.map fun q => (q.1.1 - S.w j (S.g + q.2)) * q.1.2 j).sum
def Covers : Prop := S.held ≤ 2 ^ S.g ∧ ∀ o < C.m, C.committed ≤ o % 16 → ∃ h < S.held, S.heldAt h = some o
def K (l : List ℕ) : F := let row := C.K (l.headD 0 / L.numbers) (l.headD 0 % L.numbers); let t := l.getD 1 0
  if t < C.m then if t % 16 < C.committed then row t else 0 else (S.heldAt (t - C.m)).elim 0 row
def r : List ℕ → F := byBits fun card row lane i => R card row lane (i / L.numbers) (i % L.numbers)
def y : List ℕ → F := byBits fun card row lane o => if o % 16 < C.committed then Y card row lane o - C.d o else 0
def M (l : List ℕ) : F := if l.headD 0 = 0 then S.a (l.getD 1 0) + S.b (l.getD 1 0) else S.a (l.getD 1 0) - S.b (l.getD 1 0)
abbrev corners := cornersF S.M S.c (L.rows - 1)
abbrev weights (s : Fin S.count × Fin 2) := heldF (S.K C L) C.m S.held S.g (S.w s.1)
abbrev point (s : Fin S.count × Fin 2) := pointF S.g (5 + L.w) (S.w s.1) s.2
def Tells : Prop := tellsF (S.corners L (r L R)) (S.corners L (y C Y)) (S.K C L) (L.sides * L.numbers) C.m e (5 + L.w + 2)
  (S.weights C L) (S.point L)
/-- The luck of the toss that gives c and the samples. -/
def Drawn : Prop := C.Far L C.committed (2 * e) → C.Far L 16 (3 * e) → S.Tells C L e R Y ∧
  (nearF (S.corners L (r L R)) (S.corners L (y C Y)) (S.K C L) (L.sides * L.numbers) C.m (1 :: 1 :: .replicate (5 + L.w) 1) e →
    nearF (r L R) (y C Y) (S.K C L) (L.sides * L.numbers) C.m ((L.rows - 1) :: .replicate (5 + L.w) 1) e)
def Level (val : ℕ → ℕ → F) (x : Rounds F) : Prop :=
  sampledF (S.corners L (r L R)) (S.corners L (y C Y)) (S.K C L) (L.sides * L.numbers) C.m e (5 + L.w + 2) (S.weights C L) (S.point L)
    (x.map (·.1)) fun s => S.claimed (fun j i => val j i - S.take j C.d * ∑ row ∈ range L.rows, S.corner L i row) s.1 s.2 x
/-- The luck of a round. -/
def Lucky (val : ℕ → ℕ → F) (x : Rounds F) (q : F × (ℕ → F)) : Prop :=
  S.Tells C L e R Y → S.Level C L e R Y val (x ++ [q]) → S.Level C L e R Y val x
/-- The fold under the coins of all rounds. -/
def fold {α : Type} [AddCommMonoid α] [Module F α] (r : ℕ → F) (X : ℕ → ℕ → ℕ → α) : α :=
  L.fold (S.lambda L r) (eqF (fun i => r (7 + i)) L.w) (onLanes fun i => r (2 + i)) X

variable {S C L e R Y}
theorem corners_fold (rows : 0 < L.rows) {ts : List F} (long : ts.length = 5 + L.w + 2) (G : ℕ → ℕ → ℕ → ℕ → F) (i) :
    foldsF ts (S.corners L (byBits G)) [i] = S.fold L (ts.getD · 0) G i := by
  rw [folds_number ts (g := fun n => ∑ row ∈ range L.rows, S.corner L (n % 4) row * G (n / 4 / 32) row (8 * (n / 4 % 4) + n / 4 / 4 % 8) i), long]
  · rw [show 5 + L.w + 2 = 2 + (2 + (3 + L.w)) by omega, pow_add, sum_blocks, pow_add, sum_blocks, pow_add, sum_blocks]
    simp only [fold, Layout.fold, Layout.onRows, Layout.half, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun card _ => ?_
    rw [sum_blocks _ 8 4, sum_comm]
    refine sum_congr rfl fun high hh => sum_congr rfl fun low hl => ?_
    replace hh := mem_range.1 hh; replace hl := mem_range.1 hl
    simp only [lambda, mul_sum, sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun row _ => sum_congr rfl fun j hj => ?_
    replace hj := mem_range.1 hj
    rw [eqF_add _ _ _ _ hj, eqF_add _ _ _ _ hh, eqF_add _ _ _ _ hl, onLanes]
    simp only [← add_assoc, Nat.reduceAdd, Nat.reducePow] at *
    rw [show (4 * (4 * (8 * card + low) + high) + j) % 4 = j by omega, show (4 * (4 * (8 * card + low) + high) + j) / 4 / 32 = card by omega,
      show (4 * (4 * (8 * card + low) + high) + j) / 4 % 4 = high by omega, show (4 * (4 * (8 * card + low) + high) + j) / 4 / 4 % 8 = low by omega,
      show (8 * high + low) / 8 = high by omega, show (8 * high + low) % 8 = low by omega]
    ring
  · rw [long]; rintro _ (_ | @⟨u, _, _, _, hu, _ | @⟨v, _, l, _, hv, -⟩⟩)
    simp only [cornersF, Nat.sub_add_cancel rows, byBits, Nat.ofDigits_cons]
    refine sum_congr rfl fun row _ => ?_
    generalize hn : Nat.ofDigits 2 l = n
    rw [show (u + 2 * (v + 2 * n)) / 4 = n by omega, show (u + 2 * (v + 2 * n)) % 4 = u + 2 * v by omega]
    interval_cases u <;> interval_cases v <;> simp [hn, M, corner]
theorem sum_places (g : Row F) : ∑ i ∈ range (L.sides * L.numbers), g (i / L.numbers) (i % L.numbers) =
    ∑ s ∈ range L.sides, ∑ x ∈ range L.numbers, g s x := by
  rw [mul_comm, sum_blocks]
  exact sum_congr rfl fun s _ => sum_congr rfl fun x hx => by
    have := mem_range.1 hx; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this, add_zero]
theorem but_iff {P : ℕ → ℕ → Prop} {d} : L.But d P ↔ ∃ B : Finset ℕ, #B ≤ d ∧ ∀ i < L.sides * L.numbers, i ∉ B → P (i / L.numbers) (i % L.numbers) := by
  refine ⟨fun ⟨B, a, h⟩ => ⟨B.image fun q => L.numbers * q.1 + q.2, card_image_le.trans a, fun i hi out => ?_⟩,
    fun ⟨B, a, h⟩ => ⟨B.image fun i => (i / L.numbers, i % L.numbers), card_image_le.trans a, fun s hs x hx out => ?_⟩⟩
  · exact h _ (Nat.div_lt_of_lt_mul (mul_comm L.sides _ ▸ hi)) _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)))
      fun m => out (mem_image.2 ⟨_, m, Nat.div_add_mod ..⟩)
  · have k := Lot.pair_div (a := s) hx
    simpa only [k] using h _ (Lot.pair_lt hs hx) fun m => out (mem_image.2 ⟨_, m, Prod.ext k.1 k.2⟩)
theorem of_apply (u : Row F) (weight : F) (o) : C.of L u weight o =
    ∑ i ∈ range (L.sides * L.numbers), u (i / L.numbers) (i % L.numbers) * C.K (i / L.numbers) (i % L.numbers) o + weight * C.d o := by
  rw [sum_places fun s x => u s x * C.K s x o]; simp [Checks.of]
theorem dist_of {v d m} (far : C.Far L v d) (h : ∀ o < C.m, o % 16 < v → ∃ t < m, ∀ i, S.K C L [i, t] = C.K (i / L.numbers) (i % L.numbers) o) :
    distF (S.K C L) (L.sides * L.numbers) m d := fun x B a zero off i hi => by
  obtain ⟨B, a, k⟩ := but_iff.1 (far (fun s y => x (L.numbers * s + y)) (but_iff.2 ⟨B, a, by simpa only [Nat.div_add_mod]⟩) fun o a b => by
    obtain ⟨t, c, k⟩ := h o a b
    simpa only [of_apply, Nat.div_add_mod, k, zero_mul, add_zero] using zero t c)
  simpa only [Nat.div_add_mod] using k i hi (by simp [card_eq_zero.1 (Nat.le_zero.1 a)])
theorem dist_near {d} (far : C.Far L C.committed d) : distF (S.K C L) (L.sides * L.numbers) C.m d :=
  dist_of far fun o a b => ⟨o, a, fun _ => by simp [K, a, b]⟩
theorem dist_far {d} (c : S.Covers C) (far : C.Far L 16 d) : distF (S.K C L) (L.sides * L.numbers) (C.m + S.held) d :=
  dist_of far fun o a _ => (lt_or_ge (o % 16) C.committed).elim (fun b => ⟨o, by omega, fun _ => by simp [K, a, b]⟩) fun b =>
    let ⟨h, c, k⟩ := c.2 o a b; ⟨C.m + h, by omega, fun _ => by simp [K, k]⟩
theorem bits_of : ∀ k, ∀ v < 2 ^ k, ∃ l, In l (.replicate k 1) ∧ Nat.ofDigits 2 l = v
  | 0, v, h => ⟨[], .nil, by simpa [eq_comm] using h⟩
  | k + 1, v, h => let ⟨l, a, b⟩ := bits_of k (v / 2) (by omega)
    ⟨v % 2 :: l, .cons (by omega) a, by rw [Nat.ofDigits_cons, b]; omega⟩
theorem near_of (h : nearF (r L R) (y C Y) (S.K C L) (L.sides * L.numbers) C.m ((L.rows - 1) :: .replicate (5 + L.w) 1) e) :
    C.Near L e R Y := by
  obtain ⟨x, sums, B, few, close⟩ := h
  choose! bits hb using bits_of (5 + L.w)
  have k card (a : card < L.half) row (b : row < L.rows) lane (c : lane < 32) : let l := row :: bits (32 * card + 4 * (lane % 8) + lane / 8)
      In l ((L.rows - 1) :: .replicate (5 + L.w) 1) ∧ ∀ (G : ℕ → ℕ → ℕ → ℕ → F) i, byBits G (i :: l) = G card row lane i := by
    obtain ⟨u, v⟩ := hb (32 * card + 4 * (lane % 8) + lane / 8) (by rw [Layout.half] at a; rw [pow_add]; omega)
    refine ⟨.cons (by omega) u, fun G i => ?_⟩
    simp only [byBits, List.drop_succ_cons, List.drop_zero, v]
    rw [show (32 * card + 4 * (lane % 8) + lane / 8) / 4 = 8 * card + lane % 8 by omega,
      show (32 * card + 4 * (lane % 8) + lane / 8) % 4 = lane / 8 by omega]; congr 1 <;> omega
  refine ⟨fun card row lane s i => x ((L.numbers * s + i) :: row :: bits (32 * card + 4 * (lane % 8) + lane / 8)),
    fun card a row b lane c o ho low => ?_, but_iff.2 ⟨B, few, fun i hi out card a row b lane c => ?_⟩⟩
  · have := sums o ho _ (k card a row b lane c).1
    simp only [y, (k card a row b lane c).2, K, low, ho, List.getD_cons_succ, List.getD_cons_zero, List.headD_cons, if_true] at this
    simp only [of_apply, Nat.div_add_mod, ← this]; ring
  · simpa only [r, (k card a row b lane c).2, Nat.div_add_mod] using close i hi out _ (k card a row b lane c).1
theorem sum_onLanes (r : ℕ → F) : ∑ lane ∈ range 32, onLanes r lane = 1 := by
  rw [sum_blocks _ 8 4, ← one_mul 1, ← sum_eqF r 2]; conv_rhs => rhs; rw [sum_eqF, ← sum_eqF (fun i => r (2 + i)) 3]
  rw [sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b hb => by
    have := mem_range.1 hb; rw [onLanes]; congr 2 <;> omega
theorem fold_apply (r : ℕ → F) {ι α : Type} [AddCommMonoid α] [Module F α] (X : ℕ → ℕ → ℕ → ι → α) (i) :
    S.fold L r X i = S.fold L r (X · · · i) := by simp [fold, Layout.fold, Layout.onRows]
theorem fold_congr (r : ℕ → F) {X X' : ℕ → ℕ → ℕ → F} (h : L.All fun a b c => X a b c = X' a b c) : S.fold L r X = S.fold L r X' := by
  unfold fold Layout.fold
  refine sum_congr rfl fun _ a => sum_congr rfl fun _ c => ?_
  rw [Layout.onRows, sum_congr rfl fun _ b => by rw [h _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 c)], Layout.onRows]
theorem fold_add (r : ℕ → F) (X : ℕ → ℕ → ℕ → F) (d : F) :
    S.fold L r (X · · · + d) = S.fold L r X + (∑ row ∈ range L.rows, S.lambda L r row) * d := by
  simp only [fold, Layout.fold, Layout.onRows, smul_eq_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, sum_onLanes, Layout.half,
    mul_one, sum_eqF, one_mul]
/-- Syndromes of the fold are the fold of the syndromes. -/
theorem of_fold (r : ℕ → F) (X : Wide F) (o) :
    C.of L (S.fold L r X) (∑ row ∈ range L.rows, S.lambda L r row) o = S.fold L r fun card row lane => C.of L (X card row lane) 1 o := by
  simp only [of_apply, fold_add, one_mul]
  simp only [fold, Layout.fold, Layout.onRows, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, mul_sum, sum_mul, mul_assoc]
  rw [add_left_inj, sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm

/-- **The core of step 6.** -/
theorem decoded_folds (rows : 0 < L.rows) {val} {x : Rounds F} (long : x.length = 5 + L.w + 2) (drawn : S.Drawn C L e R Y)
    (lucky : ∀ i (h : i < x.length), S.Lucky C L e R Y val (x.take i) x[i]) (near : C.Far L C.committed (2 * e)) (far : C.Far L 16 (3 * e))
    {u : Row F} {r} (hr : r = ((x.map (·.1)).getD · 0)) {weight} (hw : weight = ∑ row ∈ range L.rows, S.lambda L r row)
    (sums : C.Under C.committed fun o => C.of L u weight o = S.fold L r Y o)
    (samples : ∀ j < S.count, S.take j (C.of L u weight) = S.claimed val j 0 x) (close : L.But e fun s i => u s i = S.fold L r R s i) :
    C.Near L e R Y ∧ ∀ s < L.sides, ∀ i < L.numbers, u s i = S.fold L r (C.decoded L e R Y) s i := by
  obtain ⟨tells, pair⟩ := drawn near far
  have back : ∀ i ≤ x.length, S.Level C L e R Y val (x.take i) → S.Level C L e R Y val [] := fun i => i.rec (fun _ => id) fun i ih hi H =>
    ih (by omega) (lucky i hi tells (by rwa [List.take_append_getElem]))
  have long' : (x.map (·.1)).length = 5 + L.w + 2 := by rwa [List.length_map]
  have is : C.Near L e R Y := by
    refine near_of (pair ((back _ le_rfl ⟨fun l => u (l.headD 0 / L.numbers) (l.headD 0 % L.numbers), ?_, fun s => ?_⟩).imp fun _ => And.left)) <;>
      rw [List.take_length]
    · rw [levelF, long', Nat.sub_self]
      refine ⟨fun o ho l hl => ?_, (but_iff.1 close).imp fun B => .imp_right fun h i hi out l hl => ?_⟩ <;> cases hl
      · rw [y, corners_fold rows long', ← hr, fold_apply]
        by_cases low : o % 16 < C.committed
        · have := sums o ho low
          simp only [fold_apply, of_apply] at this
          simp only [low, if_true, sub_eq_add_neg, fold_add, ← this, ← hw]; simp [K, ho, low]
        · simp [low, K, ho, fold, Layout.fold, Layout.onRows]
      · rw [Samples.r, corners_fold rows long', ← hr]; simpa only [fold_apply] using! h i hi out
    · have := samples s.1 s.1.2
      rw [List.drop_of_length_le (by simp [pointF, long])]
      obtain _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩ := x <;> try (simp at long; done)
      have hw' : weight = ∑ i ∈ range 4, eqF ([x₀.1, x₁.1].getD · 0) 2 i * ∑ row ∈ range L.rows, S.corner L i row := by
        simp only [hw, lambda, mul_sum]; rw [sum_comm]; simp [hr, eqF, prod_range_succ]
      have split : S.take s.1 (C.of L u weight) = sampleF (S.weights C L s) (L.sides * L.numbers) []
          (fun l => u (l.headD 0 / L.numbers) (l.headD 0 % L.numbers)) + S.take s.1 C.d * weight := by
        simp only [take, sampleF, heldF, mul_sum, sum_mul]; rw [sum_comm, ← sum_add_distrib]
        refine sum_congr rfl fun h _ => ?_
        cases k : S.heldAt h <;> simp [K, k, foldsF, of_apply, mul_add, mul_sum, mul_left_comm, mul_comm, mul_assoc]
      simp only [claimed, mul_sub, sum_sub_distrib, mul_left_comm _ (S.take _ _), ← mul_sum, ← hw'] at this ⊢
      linear_combination this - split
  have ⟨fits, B', few', close'⟩ : C.Fits L (C.decoded L e R Y) Y ∧ L.Close e (C.decoded L e R Y) R := by
    rw [Checks.decoded, dif_pos is]; exact is.choose_spec
  obtain ⟨B, few, close⟩ := close
  obtain ⟨B, none, all⟩ := near (u - S.fold L r (C.decoded L e R Y)) ⟨B ∪ B', (card_union_le ..).trans (by omega), fun s a i b out => by
      rw [mem_union, not_or] at out
      rw [Pi.sub_apply, Pi.sub_apply, close s a i b out.1]
      simp only [fold_apply, fold_congr r (close' s a i b out.2), sub_self]⟩ fun o a b => by
    have := (sums o a b).trans ((fold_apply ..).trans ((fold_congr r fun _ u _ v _ w => fits _ u _ v _ w o a b).symm.trans (of_fold ..).symm))
    simp only [of_apply, ← hw, Pi.sub_apply, sub_mul, sum_sub_distrib] at this ⊢
    linear_combination this
  exact ⟨is, fun s a i b => sub_eq_zero.1 (all s a i b (by simp [card_eq_zero.1 (Nat.le_zero.1 none)]))⟩
end Samples
end

variable {p : ℕ} [Big p] (S : Samples (ZMod p)) {C : Checks (ZMod p)} {L : Layout} {e : ℕ} {R Y}
/-- The run of coin b of sample j, behind the run of c. -/
def sampleRun (count g k j b : ℕ) : ℕ := if b < g then 1 + g * j + b else 1 + count * g + k * j + (b - g)
def Samples.at (k : ℕ) (raw : Raw) : Samples (ZMod p) :=
  { S with c := coinsOf p raw 0, w := fun j b => coinsOf p raw (sampleRun S.count S.g k j b) 0 }
theorem Samples.drawn_luck (c : S.Covers C) (rows : 0 < L.rows) (low : e < p) (few : 2 * L.rows + S.count * (S.g + (5 + L.w)) ≤ 2 ^ 60) :
    Pr (2 * L.rows :: .replicate (S.count * (S.g + (5 + L.w))) 1) (fun raw => ¬ (S.at (5 + L.w) raw).Drawn C L e R Y) ≤
      up (errPoints p (5 + L.w) S.g S.count + errPair p e) := by
  generalize hk : 5 + L.w = k at *
  have a : 2 * (L.rows - 1 + 1) ≤ (2 * L.rows :: .replicate (S.count * (S.g + k)) 1).getD 0 0 := by simp; omega
  have few' : (2 * L.rows :: .replicate (S.count * (S.g + k)) 1).sum ≤ 2 ^ 60 := by simpa using few
  have lt {j b n} (hj : j < S.count) (hb : b < n) : n * j + b < S.count * n := mul_comm n j ▸ Lot.pair_lt hj hb
  refine (Pr_mono fun raw bad => ?_).trans (Pr_unless (P := ¬ (C.Far L C.committed (2 * e) ∧ C.Far L 16 (3 * e))) fun far =>
    up_add _ _ ▸ (Pr_or _ _).trans (add_le_add
      (half_points (r := r L R) (y := y C Y) 0 _ (sampleRun S.count S.g k) a (fun j hj b hb => ?_) ?_ few' S.M
        (dist_near (not_not.1 far).1) (dist_far c (not_not.1 far).2) c.1)
      (half_pair (r := r L R) (y := y C Y) 0 _ a few' S.M (.replicate k 1) low (dist_near (S := S) (not_not.1 far).1))))
  · subst hk; simp only [Drawn, Classical.not_imp, not_and_or] at bad
    exact ⟨bad.2.2, not_not.2 ⟨bad.1, bad.2.1⟩⟩
  · obtain ⟨n, h, lt⟩ : ∃ n, sampleRun S.count S.g k j b = n + 1 ∧ n < S.count * (S.g + k) := by
      unfold sampleRun; rw [mul_add]; split
      · exact ⟨S.g * j + b, by omega, by have := lt hj ‹_›; omega⟩
      · exact ⟨S.count * S.g + k * j + (b - S.g), by omega, by have := lt hj (show b - S.g < k by omega); omega⟩
    simp [h, lt]
  · refine List.nodup_cons.2 ⟨?_, .map_on ?_ (List.nodup_range.product List.nodup_range)⟩
    · simp only [List.mem_map, not_exists, not_and, Function.uncurry, sampleRun]; intro _ _; split <;> omega
    · simp only [Prod.forall, List.mem_product, List.mem_range, Function.uncurry, sampleRun, Prod.mk.injEq]
      intro j b ⟨hj, hb⟩ j' b' ⟨hj', hb'⟩ h
      have one {n j b j' b' : ℕ} (h : b < n) (h' : b' < n) (q : n * j + b = n * j' + b') : j = j' ∧ b = b' := by
        have u := Lot.pair_div (a := j) h; have v := Lot.pair_div (a := j') h'
        rw [mul_comm, q] at u; rw [mul_comm] at v; exact ⟨u.1.symm.trans v.1, u.2.symm.trans v.2⟩
      split_ifs at h with u v v
      · exact one u v (by omega)
      · have := lt hj u; omega
      · have := lt hj' v; omega
      · have := one (n := k) (j := j) (j' := j') (b := b - S.g) (b' := b' - S.g) (by omega) (by omega) (by omega); omega
theorem Samples.round_luck (val) (x : Rounds (ZMod p)) (low : x.length < 5 + L.w + 2) (slope) :
    Pr [1] (fun raw => ¬ S.Lucky C L e R Y val x (coinOf p (raw 0 0), slope)) ≤ up (errLine p e) := by
  unfold Lucky Level
  generalize (fun j i => val j i - S.take j C.d * ∑ row ∈ range L.rows, S.corner L i row) = val
  obtain ⟨v, hv⟩ : ∃ v : Fin S.count × Fin 2 → ZMod p, ∀ t s, S.claimed val s.1 s.2 (x ++ [(t, slope)]) =
      S.claimed val s.1 s.2 x + (t - (S.point L s).getD (x.map (·.1)).length 0) * v s := by
    obtain _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩ := x
    · exact ⟨fun s => val s.1 (2 * s.2 + 1) - val s.1 (2 * s.2), fun t s => by simp [claimed, pointF]; ring⟩
    · refine ⟨fun s => S.claimed val s.1 1 [x₀] - S.claimed val s.1 0 [x₀], fun t ⟨j, b⟩ => ?_⟩
      fin_cases b <;> simp [claimed, pointF, sum_range_succ, eqF, prod_range_succ, lineWeights] <;> ring
    · exact ⟨fun s => slope s.1, fun t s => by
        simp [claimed, pointF, List.zipIdx_append, show rest.length < 5 + L.w by simpa using low, add_assoc]⟩
  have few : [1].sum ≤ 2 ^ 60 := by decide +kernel
  have k (tells : ¬¬ S.Tells C L e R Y) := half_round (counts := [1]) 0 one_pos few (ts := x.map (·.1))
    (by rw [not_not, Tells] at tells; exact tells) (by simp [pointF]) (by simpa using low) (fun s => S.claimed val s.1 s.2 x) v
  refine (Pr_mono fun raw bad => ?_).trans (Pr_unless k)
  simp only [Classical.not_imp, hv, List.map_append, List.map_singleton] at bad
  exact ⟨bad.2, not_not.2 bad.1⟩
end Readable.Direct
