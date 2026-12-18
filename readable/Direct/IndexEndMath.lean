-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The equations behind the four sum-checks on the index. -/
import Direct.IndexMeaning
import Direct.IndexBits
noncomputable section
namespace Readable.IndexEnd
open KL KL.Run Finset
variable {R κ : Type} [CommRing R] {A : Matrix} {c : ℕ} (fits : A.Fits c) (string : Raw) (s : ℕ) {j : ℕ} (hj : j < 3)
section
include fits hj
theorem deal_ok : let D := (A.side string s).deal j
    D.Good A.places ∧ D.k = A.dealings[j]!.1 ∧ 16 * D.blocks = A.sums[j]! ∧ (j = 0 → ∀ x < A.places, D.sl x / 2 = x) := by
  obtain ⟨a, b, e, f⟩ := dealt_ok fits.1 (bytesOf (string (matrices.idxOf A))) (0 + s) j
  obtain ⟨x, y, z, d⟩ := List.length_eq_three.1 fits.2.1
  refine ⟨a, b.trans ?_, (congrArg _ e).trans ?_, f⟩ <;> interval_cases j <;>
    simp [Shape.deal, MatKind.shape, Matrix.kind, d, blocksOf, Matrix.sums, Matrix.firstSums, ceilDiv, mul_comm]
theorem gathers_at : (A.gathers c)[j]! = (⟨A.dealings[j]!.1 + 1, A.places / 2 ^ A.dealings[j]!.1 / c, c⟩, ⟨16, A.sums[j]! / 32, 2⟩) ∧
    32 ∣ A.sums[j]! ∧ 2 ^ A.dealings[j]!.1 * c ∣ A.places ∧ A.sums[j]! / 32 ≤ A.blocks := by
  obtain ⟨x, y, z, d⟩ := List.length_eq_three.1 fits.2.1
  obtain ⟨-, -, -, -, -, a, b⟩ := fits
  simp only [Matrix.gathers, Matrix.blocks, Matrix.sums, d] at a b ⊢
  interval_cases j <;> simp_all <;> exact Nat.div_le_div_right (by omega)
/-- A dealing's columns, by first sums. -/
theorem entry_eq {x h b e} (hx : x < A.places) (hh : h < 2) (hb : b < A.sums[j]! / 32) (he : e < 16) : let D := (A.side string s).deal j
    A.entry string s x (A.syndrome j h b e) = ∑ q ∈ range (D.k + 1), D.share x q *
      let f := (D.k + 1) * D.cube x + q; if D.blockOf f = A.sums[j]! / 32 * h + b then D.letterOf f e else 0 := by
  intro D
  have b0 := (deal_ok fits string s (j := 0) (by omega)).2.2.1
  have b1 := (deal_ok fits string s (j := 1) (by omega)).2.2.1
  have lt : 16 * (A.sums[j]! / 32 * h + b) + e < A.sums[j]! := by interval_cases h <;> omega
  have : A.entry string s x (A.syndrome j h b e) = D.entry x (16 * (A.sums[j]! / 32 * h + b) + e) := by
    obtain ⟨x, y, z, d⟩ := List.length_eq_three.1 (show A.sums.length = 3 from (List.length_map _).trans fits.2.1)
    simp only [Matrix.entry, entryK, Matrix.syndrome, D, if_pos hx, add_assoc]
    generalize 16 * (_ + b) + e = t at lt ⊢
    rw [d] at b0 b1 lt ⊢
    interval_cases j <;> simp [Run.Side.deal, -ite_eq_left_iff, -ite_eq_right_iff] at b0 b1 lt ⊢ <;> split_ifs <;> first | omega | (congr 1; omega)
  rw [this, Deal.entry, Deal.row, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [Deal.share, Deal.mix, split_at he, Deal.cube, Deal.blockOf, Deal.letterOf, Deal.sign, mul_comm (D.k + 1)]
  split_ifs <;> simp
/-- Weights on a dealing's syndromes, against the row of a place. -/
theorem row_eq {x} (hx : x < A.places) (u v w : ℕ → R) : let D := (A.side string s).deal j; let n := A.sums[j]! / 32
    ∑ h ∈ range 2, ∑ b ∈ range n, ∑ e ∈ range 16, u h * v b * w e * A.entry string s x (A.syndrome j h b e) =
      ∑ q ∈ range (D.k + 1), D.share x q * let f := (D.k + 1) * D.cube x + q
        (∑ e ∈ range 16, w e * D.letterOf f e) * v (D.blockOf f % n) * u (D.blockOf f / n) := by
  intro D n
  obtain ⟨good, -, blocks, -⟩ := deal_ok fits string s hj
  have two := (gathers_at fits hj).2.1
  rw [sum_congr rfl fun h a => sum_congr rfl fun b a' => sum_congr rfl fun e a'' => by
    rw [entry_eq fits string s hj hx (mem_range.1 a) (mem_range.1 a') (mem_range.1 a''), Int.cast_sum, mul_sum]]
  simp only [D, sum_comm (t := range (Deal.k _ + 1))]
  refine sum_congr rfl fun q _ => ?_
  rw [show (A.side string s).deal j = D from rfl]
  have lt : D.blockOf ((D.k + 1) * D.cube x + q) < n * 2 := (good.block _).trans_le (by omega)
  generalize (D.k + 1) * _ + q = f at *
  have pos : 0 < n := by omega
  rw [sum_eq_single_of_mem _ (mem_range.2 (Nat.div_lt_of_lt_mul lt)) fun h _ ne => sum_eq_zero fun b a => sum_eq_zero fun e _ => by
      rw [if_neg fun g => ne (by rw [g, (split_at (mem_range.1 a)).1])]; simp,
    sum_eq_single_of_mem _ (mem_range.2 (Nat.mod_lt (D.blockOf f) pos)) fun b a ne => sum_eq_zero fun e _ => by
      rw [if_neg fun g => ne (Nat.add_left_cancel (g.symm.trans (Nat.div_add_mod _ n).symm))]; simp]
  simp only [Nat.div_add_mod, if_true, sum_mul, mul_sum, n]
  exact sum_congr rfl fun e _ => by push_cast; ring
theorem cube_lt {x} (hx : x < A.places) : ((A.side string s).deal j).cube x / c < (A.gathers c)[j]!.1.cells := by
  obtain ⟨good, k, -⟩ := deal_ok fits string s hj
  obtain ⟨e, -, d, -⟩ := gathers_at fits hj
  rw [e, Deal.cube, k, Nat.div_div_eq_div_mul (_ / 2), Nat.div_div_eq_div_mul A.places]
  exact Nat.div_lt_div_of_lt_of_dvd d (good.slot x hx)
end
theorem cards_pos (fits : A.Fits c) : 0 < c := Nat.pos_of_dvd_of_pos fits.2.2.1 (by decide)
theorem placeAt_eq (fits : A.Fits c) (card high) {low} (h : low < block / c) :
    placeAt c card (block / c * high + low) = block * high + block / c * card + low := by simp only [placeAt, split_at h]
theorem run_pos (fits : A.Fits c) : 0 < block / c := Nat.div_pos (Nat.le_of_dvd (by decide) fits.2.2.1) (cards_pos fits)
theorem placeAt_ok (fits : A.Fits c) {card col} (h : card < c) (h' : col < A.places / c) (σ : List ℕ → R) :
    placeAt c card col < A.places ∧ signAt c σ (placeAt c card col) = σ [card, col % period] := by
  have lt := Nat.mod_lt col (run_pos fits)
  have whole : c * (block / c) = block := Nat.mul_div_cancel' fits.2.2.1
  have low : block / c * card + col % (block / c) < block := (below h lt).trans_eq whole
  constructor
  · obtain ⟨m, e⟩ := fits.2.2.2.1
    have : A.places = 2 * c * m * block := by rw [e, period]; ring
    rw [placeAt, add_assoc, this]
    refine below (Nat.div_lt_of_lt_mul (h'.trans_eq ?_)) low
    rw [e, mul_assoc, Nat.mul_div_cancel_left _ (cards_pos fits), period]
    conv_lhs => rw [← whole]
    ring
  · have : placeAt c card col % (block / c) = col % (block / c) := by
      rw [placeAt, ← congrArg (· * (col / (block / c))) whole, mul_comm c, mul_assoc, ← mul_add, Nat.mul_add_mod, Nat.mod_mod]
    simp only [signAt, this]
    simp only [placeAt, add_assoc, split_at low, split_at lt, Nat.div_add_mod]

theorem bits_sum (g : Gather) : g.bits.sum = log2 g.cells := by
  rcases Nat.eq_zero_or_pos (log2 g.cells) with h | h
  · simp [Gather.bits, h, digitBits, ceilDiv]
  · exact digitBits_sum _ (by unfold ceilDiv; omega)
/-- The runs of planes under their weights. -/
def runSums (plane : ℕ → R) (first : ℕ) (ws : List (ℕ × (ℕ → R))) : List R :=
  (ws.zip (starts (ws.map (·.1)) first)).map fun q => ∑ v ∈ range q.1.1, q.1.2 v * plane (q.2 + v)
theorem runSums_cons (plane : ℕ → R) (first w ws) :
    runSums plane first (w :: ws) = (∑ v ∈ range w.1, w.2 v * plane (first + v)) :: runSums plane (first + w.1) ws := by simp [runSums]
theorem digits_prod (val : κ → R) (r : List κ) {plane : ℕ → R} (cell : ℕ) (on : ℕ × ℕ → ℕ → R)
    (h : ∀ q, ∀ v < 2 ^ q.1, on q v = eqBy val ((r.drop q.2).take q.1) v) (more) : ∀ (bits : List ℕ) low first,
    (∀ i < bits.length, ∀ v < 2 ^ bits[i]!, plane (first + ((bits.map (2 ^ ·)).take i).sum + v) =
      if cell / 2 ^ (low + (bits.take i).sum) % 2 ^ bits[i]! = v then 1 else 0) →
    (runSums plane first ((bits.zip (starts bits low)).map (fun q => (2 ^ q.1, on q)) ++ more)).prod =
      ((bits.zip (starts bits low)).map fun q => eqBy val ((r.drop q.2).take q.1) (cell / 2 ^ q.2 % 2 ^ q.1)).prod *
        (runSums plane (first + (bits.map (2 ^ ·)).sum) more).prod
  | [], _, _, _ => by simp
  | n :: bits, low, first, g => by
    have lt := Nat.mod_lt (cell / 2 ^ low) (Nat.two_pow_pos n)
    have := digits_prod val r cell on h more bits (low + n) (first + 2 ^ n) fun i a v b => by
      simpa [add_assoc] using g (i + 1) (by simpa using a) v (by simpa using b)
    simp only [starts_cons, List.zip_cons_cons, List.map_cons, List.cons_append, runSums_cons, List.prod_cons, this, List.sum_cons,
      add_assoc, mul_assoc]
    rw [sum_congr rfl fun v a => by
      rw [show plane (first + v) = _ by simpa using g 0 (by simp) v (by simpa using a), mul_comm], sum_same' lt, h _ _ lt]
/-- **A gather at a point** is the product of its runs. -/
theorem gathered {g : Gather} {first} {plane : ℕ → R} {value cell part} (h : g.Spells first plane value cell part)
    (hc : cell < g.cells) (hp : part < g.parts) (val : κ → R) (r : List κ) (coef : R) (u entry w : ℕ → R) (on : ℕ × ℕ → ℕ → R)
    (hu : ∀ v < g.values, u v = coef * eqBy val (r.drop g.bits.sum) 0 * entry v)
    (hon : ∀ q, ∀ v < 2 ^ q.1, on q v = eqBy val ((r.drop q.2).take q.1) v) :
    (runSums plane first ((g.values, u) :: (g.bits.zip (starts g.bits)).map (fun q => (2 ^ q.1, on q)) ++ [(g.parts, w)])).prod =
      coef * ((∑ v ∈ range g.values, entry v * value v) * eqBy val r cell * w part) := by
  have e := eqBy_digits val r cell g.bits 0
  rw [zero_add, Nat.div_eq_of_lt (b := 2 ^ g.bits.sum) (bits_sum g ▸ hc.trans_le (le_log2 _)), List.drop_zero, pow_zero, Nat.div_one] at e
  rw [List.cons_append, runSums_cons, List.prod_cons, digits_prod val r cell on hon _ _ _ _ fun i a v b => by
    simpa [Gather.runs, List.take_append_of_le_length, a.le, add_assoc] using h.digits i a v b, e, runSums_cons]
  have a := sum_congr (s₁ := range g.values) rfl fun v a => show u v * plane (first + v) = _ by
    rw [hu v (mem_range.1 a), h.values v (mem_range.1 a), mul_assoc]
  have b := sum_congr (s₁ := range g.parts) rfl fun v a => show w v * plane (first + g.values + (g.bits.map (2 ^ ·)).sum + v) = _ by
    rw [show plane _ = _ by simpa only [Gather.runs, List.dropLast_concat, List.sum_cons, add_assoc] using h.part v (mem_range.1 a), mul_comm]
  simp only [a, b, ← mul_sum, sum_same' hp]
  simp [runSums]; ring
/-- Weights on rows that give each run a coefficient. -/
theorem onRuns (plane : ℕ → R) {rows} : ∀ (ws : List (ℕ × (ℕ → R))) (coefs : List R) first, first + (ws.map (·.1)).sum ≤ rows →
    ∑ row ∈ range rows, ((ws.zip (coefs.zip (starts (ws.map (·.1)) first))).map fun q =>
      ∑ v ∈ range q.1.1, (if row = q.2.2 + v then 1 else 0) * q.2.1 * q.1.2 v).sum * plane row =
    (coefs.zipWith (· * ·) (runSums plane first ws)).sum
  | [], _, _, _ => by simp [runSums]
  | _ :: _, [], _, _ => by simp
  | w :: ws, a :: coefs, first, le => by
    rw [List.map_cons, List.sum_cons] at le
    simp only [List.map_cons, starts_cons, List.zip_cons_cons, List.sum_cons, add_mul, sum_add_distrib, runSums_cons,
      List.zipWith_cons_cons, onRuns plane ws coefs (first + w.1) ((add_assoc ..).trans_le le), sum_mul, mul_sum]
    rw [sum_comm]; congr 1
    refine sum_congr rfl fun v m => ?_
    have := mem_range.1 m
    simp only [mul_assoc]; exact sum_same (by omega) _

/-! ## The operands -/
variable (A c) (σ : List ℕ → R)
/-- a x signs x A, on (half, dealing, block, syndrome in it). -/
def weighed (sides : ℕ) (a : List ℕ → R) (h j b e : ℕ) : R := if b < A.sums[j]! / 32 then
  ∑ s ∈ range sides, ∑ card ∈ range c, ∑ i ∈ range (A.places / c),
    a [s, card, i] * σ [card, i % period] * A.entry string s (placeAt c card i) (A.syndrome j h b e) else 0
/-- A x weights w on the four axes, on (card, column). -/
def column (w : ℕ → ℕ → R) (card i : ℕ) : R := ∑ j ∈ range 3, w 1 j * ∑ h ∈ range 2, ∑ b ∈ range (A.sums[j]! / 32), ∑ e ∈ range 16,
  w 0 h * w 2 b * w 3 e * A.entry string s (placeAt c card i) (A.syndrome j h b e)
/-- The first sums of P in dealing j, on (card, cube, first sum). -/
def firstSums (j : ℕ) (P : ℕ → ℕ → R) (owner cube q : ℕ) : R := let D := (A.side string s).deal j
  ∑ card ∈ range c, ∑ i ∈ range (A.places / c), let x := placeAt c card i
    if D.cube x % c = owner ∧ D.cube x / c = cube ∧ q ≤ D.k then P card i * D.share x q else 0
variable {A c}
theorem sum_below {n m} (h : n ≤ m) (f : ℕ → R) : ∑ i ∈ range m, (if i < n then f i else 0) = ∑ i ∈ range n, f i := by
  rw [← sum_filter]; congr 1; ext; simp; omega
include fits
theorem weighed_sum {B} (le : A.blocks ≤ B) (sides a) (W : ℕ → ℕ → ℕ → ℕ → R) :
    ∑ h ∈ range 2, ∑ j ∈ range 3, ∑ b ∈ range B, ∑ e ∈ range 16, W h j b e * weighed A c string σ sides a h j b e =
    ∑ s ∈ range sides, ∑ card ∈ range c, ∑ i ∈ range (A.places / c), a [s, card, i] * (σ [card, i % period] * ∑ j ∈ range 3, ∑ h ∈ range 2,
      ∑ b ∈ range (A.sums[j]! / 32), ∑ e ∈ range 16, W h j b e * A.entry string s (placeAt c card i) (A.syndrome j h b e)) := by
  simp only [weighed, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero]
  rw [sum_comm, sum_congr rfl fun j m => sum_congr rfl fun h _ => sum_below ((gathers_at fits (mem_range.1 m)).2.2.2.trans le) _]
  simp only [mul_sum, sum_comm (t := range sides)]
  refine sum_congr rfl fun s _ => ?_
  simp only [sum_comm (t := range c)]
  refine sum_congr rfl fun s _ => ?_
  simp only [sum_comm (t := range (A.places / c))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem term_eq {B} (le : A.blocks ≤ B) (sides a W) : A.term string c σ sides a W = ∑ h ∈ range 2, ∑ j ∈ range 3, ∑ b ∈ range B,
    ∑ e ∈ range 16, (if b < A.blocks then W [h, j, b, e] else 0) * weighed A c string σ sides a h j b e := by
  rw [weighed_sum fits string σ le]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ m => sum_congr rfl fun _ m' => congrArg _ ?_
  simp only [Matrix.dot, Matrix.signed, (placeAt_ok fits (mem_range.1 m) (mem_range.1 m') σ).2, mul_sum]
  refine sum_congr rfl fun _ m => sum_congr rfl fun _ _ => sum_congr rfl fun _ m' => sum_congr rfl fun _ _ => ?_
  rw [if_pos ((mem_range.1 m').trans_le (gathers_at fits (mem_range.1 m)).2.2.2)]; ring
theorem weighed_eq {B} (le : A.blocks ≤ B) (sides a) (w : ℕ → ℕ → R) :
    ∑ h ∈ range 2, ∑ j ∈ range 3, ∑ b ∈ range B, ∑ e ∈ range 16, w 0 h * w 1 j * w 2 b * w 3 e * weighed A c string σ sides a h j b e =
    ∑ s ∈ range sides, ∑ card ∈ range c, ∑ i ∈ range (A.places / c),
      a [s, card, i] * (σ [card, i % period] * column A c string s w card i) := by
  rw [weighed_sum fits string σ le]
  simp only [column, mul_sum, mul_assoc, mul_left_comm (w 0 _)]
include hj in
theorem firstSums_sum (P) (Y : ℕ → ℕ → ℕ → R) : let D := (A.side string s).deal j
    ∑ owner ∈ range c, ∑ cube ∈ range (A.gathers c)[j]!.1.room, ∑ q ∈ range 16, firstSums A c string s j P owner cube q * Y owner cube q =
    ∑ card ∈ range c, ∑ i ∈ range (A.places / c), let x := placeAt c card i
      P card i * ∑ q ∈ range (D.k + 1), D.share x q * Y (D.cube x % c) (D.cube x / c) q := by
  intro D
  simp only [firstSums, sum_mul]
  rw [sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm, sum_comm]
  refine sum_congr rfl fun card m => ?_
  simp only [sum_comm (t := range (A.places / c))]
  refine sum_congr rfl fun i m' => ?_
  have lt := (cube_lt fits string s hj (placeAt_ok fits (mem_range.1 m) (mem_range.1 m') σ0).1).trans_le (le_log2 _)
  have k := (deal_ok fits string s hj).1.sizes.2.1
  simp only [ite_and, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_range, Nat.mod_lt _ (cards_pos fits),
    Gather.room, lt, if_true, ← Nat.lt_succ_iff, mul_sum, mul_assoc]
  exact sum_below (by omega) _
where σ0 : List ℕ → ℤ := 0
/-- What the sum-check over places and signs leaves, as sums over first sums. -/
theorem column_eq (P w : ℕ → ℕ → R) (coef : R) (Y : ℕ → ℕ → ℕ → ℕ → R)
    (h : ∀ j < 3, ∀ owner < c, ∀ cube < (A.gathers c)[j]!.1.cells, ∀ q, let D := (A.side string s).deal j
      let f := (D.k + 1) * (c * cube + owner) + q; let n := A.sums[j]! / 32; q ≤ D.k → Y j owner cube q =
        coef * w 1 j * ((∑ e ∈ range 16, w 3 e * D.letterOf f e) * w 2 (D.blockOf f % n) * w 0 (D.blockOf f / n))) :
    coef * ∑ card ∈ range c, ∑ i ∈ range (A.places / c), P card i * column A c string s w card i = ∑ j ∈ range 3, ∑ owner ∈ range c,
      ∑ cube ∈ range (A.gathers c)[j]!.1.room, ∑ q ∈ range 16, firstSums A c string s j P owner cube q * Y j owner cube q := by
  rw [sum_congr rfl fun j m => firstSums_sum fits string s (mem_range.1 m) P (Y j), sum_comm (s := range 3), mul_sum]
  refine sum_congr rfl fun card m => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i m' => ?_
  have hx := (placeAt_ok fits (mem_range.1 m) (mem_range.1 m') firstSums_sum.σ0).1
  rw [column, mul_left_comm, ← mul_sum, mul_sum]
  refine congrArg _ (sum_congr rfl fun j m => ?_)
  rw [row_eq fits string s (mem_range.1 m) hx, mul_sum, mul_sum]
  refine sum_congr rfl fun q m' => ?_
  rw [h j (mem_range.1 m) _ (Nat.mod_lt _ (cards_pos fits)) _ (cube_lt fits string s (mem_range.1 m) hx) q (Nat.lt_succ_iff.1 (mem_range.1 m')),
    Nat.div_add_mod]
  ring
/-- Dealing 0 takes the places in order. -/
theorem dealt_in_order {card cube owner b i} (h0 : card < c) (h1 : cube < (A.gathers c)[0]!.1.cells) (h2 : owner < c)
    (h3 : b < 2 ^ A.dealings[0]!.1 / block) (h4 : i < block / c) : let D := (A.side string s).deal 0
    let x := placeAt c card (block / c * (2 ^ D.k / block * (c * cube + owner) + b) + i)
    D.cube x = c * cube + owner ∧ D.sl x / 2 % 2 ^ D.k = block * b + block / c * card + i := by
  intro D x
  obtain ⟨-, k, -, order⟩ := deal_ok fits string s (j := 0) (by omega)
  obtain ⟨e, -, d, -⟩ := gathers_at fits (j := 0) (by omega)
  have d' := fits.2.2.2.2.1
  rw [e] at h1; dsimp only at h1; rw [← k] at h1 h3 d d'
  have whole : block * (2 ^ D.k / block) = 2 ^ D.k := Nat.mul_div_cancel' d'
  have low : block * b + (block / c * card + i) < 2 ^ D.k :=
    (below h3 ((below h0 h4).trans_eq (Nat.mul_div_cancel' fits.2.2.1))).trans_eq ((mul_comm ..).trans whole)
  have : x = 2 ^ D.k * (c * cube + owner) + (block * b + (block / c * card + i)) := by
    simp only [x, placeAt_eq fits _ _ h4, mul_add block, ← mul_assoc block, whole, add_assoc]
  have lt : x < A.places := this ▸ (below (below h1 h2) low).trans_eq (by
    rw [Nat.div_div_eq_div_mul, mul_assoc, mul_comm c]; exact Nat.div_mul_cancel d)
  rw [Deal.cube, order rfl x lt, this, add_assoc]; exact split_at low
omit fits in
theorem halves_eq {k q a} (pos : 0 < k) (hq : q ≤ k) (ha : a < 2 ^ k) : ((List.range (k + 1)).map fun n => ∑ u ∈ range (2 ^ (k - 1 - n % k)),
    ∑ w ∈ range (2 ^ (n % k)), (if q = n then 1 else 0) * if a = 2 ^ (n % k + 1) * u + (if n < k then 2 ^ n else 0) + w then (1 : R) else 0).sum =
    if inHalf k a q then 1 else 0 := by
  simp only [← mul_sum]
  refine (sum_same' (Nat.lt_succ_of_le hq) _).trans ?_
  have lt := Nat.mod_lt q pos
  obtain ⟨t, e, e', t2⟩ : ∃ t, (if q < k then 2 ^ q else 0) = 2 ^ (q % k) * t ∧ (inHalf k a q ↔ a / 2 ^ (q % k) % 2 = t) ∧ t < 2 := by
    obtain rfl | h := hq.eq_or_lt
    · exact ⟨0, by simp [inHalf]⟩
    · exact ⟨1, by simp [inHalf, h, h.ne, Nat.mod_eq_of_lt, Nat.testBit_eq_decide_div_mod_eq]⟩
  generalize q % k = n at *
  have same u w (m : w ∈ range (2 ^ n)) : a = 2 ^ (n + 1) * u + 2 ^ n * t + w ↔ a / 2 ^ n % 2 = t ∧ a / 2 ^ n / 2 = u ∧ a % 2 ^ n = w := by
    rw [pow_succ, mul_assoc, ← mul_add]
    refine ⟨fun g => by simp only [g, split_at (mem_range.1 m), split_at t2, and_self], fun ⟨x, y, z⟩ => ?_⟩
    rw [← x, ← y, ← z, Nat.div_add_mod, Nat.div_add_mod]
  have : a / 2 ^ n / 2 < 2 ^ (k - 1 - n) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact ha.trans_eq (by congr 1; omega))
  rw [e, sum_congr rfl fun u _ => sum_congr rfl fun w m => if_congr (same u w m) rfl rfl]
  simp [ite_and, e', this, Nat.mod_lt]
end Readable.IndexEnd
