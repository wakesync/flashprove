-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The fingerprint's weights, factor by factor. -/
import Direct.FingerprintMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
theorem sum_divMod {R : Type} [AddCommMonoid R] (c n : ℕ) (f : ℕ → ℕ → ℕ → R) :
    ∑ card ∈ range c, ∑ i ∈ range n, f (n * card + i) card i = ∑ j ∈ range (c * n), f j (j / n) (j % n) := by
  rw [sum_range_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this, add_zero]
section
variable {R : Type} [CommSemiring R]
theorem pick_digits (m n a : ℕ) (f : ℕ → ℕ → R) :
    ∑ u ∈ range m, ∑ i ∈ range n, (if a = n * u + i then 1 else 0) * f u i = if a < m * n then f (a / n) (a % n) else 0 := by
  rw [sum_divMod m n fun j u i => (if a = j then 1 else 0) * f u i]; simp
theorem onPlace_eq {A a : ℕ} (h : a < A) (b1 b2 : ℕ → R) :
    ∑ run ∈ range (A / 4096), ∑ i ∈ range 4096, (if a = 4096 * run + i then 1 else 0) * b1 i * b2 run +
      ∑ i ∈ range (A % 4096), (if a = A / 4096 * 4096 + i then 1 else 0) * b1 i * b2 (A / 4096) = b1 (a % 4096) * b2 (a / 4096) := by
  simp only [mul_assoc]; rw [pick_digits]; split
  · rw [sum_eq_zero fun i _ => by rw [if_neg (by omega), zero_mul], add_zero]
  · rw [zero_add, sum_eq_single (a % 4096) (fun i _ _ => by rw [if_neg (by omega), zero_mul]) fun no => absurd (mem_range.2 (by omega)) no,
      if_pos (by omega), one_mul, show A / 4096 = a / 4096 by omega]
/-- A sum over rows under weights on pairs and halves. -/
theorem sum_pairs (rows : ℕ) (w : ℕ → ℕ → R) (z : ℕ → R) :
    ∑ row ∈ range rows, (∑ q ∈ range (rows / 2), ∑ half ∈ range 2, (if row = 2 * q + half then 1 else 0) * w q half) * z row =
      ∑ q ∈ range (rows / 2), ∑ half ∈ range 2, w q half * z (2 * q + half) := by
  simp only [sum_mul]; rw [sum_comm]; refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]; refine sum_congr rfl fun half hh => ?_
  rw [mem_range] at hq hh
  simp [show 2 * q + half < rows by omega]
theorem print_factors {ts c} {k k' : Factors (ℕ → R)} {pair} (b1 : ∀ i < 4096, k.b1 i = k'.b1 i) (c1 : ∀ i < c, k.c1 i = k'.c1 i)
    (h : ∀ t ∈ ts, (∀ a < t.A, k.b2 (a / 4096) = k'.b2 (a / 4096)) ∧ (∀ q < t.rows / 2, k.d q = k'.d q) ∧ ∀ i < t.first + t.J1 * t.J2, k.c2 i = k'.c2 i) :
    print ts c k pair = print ts c k' pair := congrArg List.sum <| List.map_congr_left fun t m => sum_congr rfl fun _ a => sum_congr rfl fun _ b =>
  sum_congr rfl fun _ c => sum_congr rfl fun _ d => sum_congr rfl fun _ e => by
    simp only [mem_range] at *
    rw [b1 _ (Nat.mod_lt _ (by decide)), c1 _ a, (h t m).1 _ c, (h t m).2.1 _ e, (h t m).2.2 _ (by nlinarith)]
end
variable {p : ℕ} [Big p]
/-- A table under weights on (card, j1, j2), rows, places and lanes. -/
def Slab.weigh (t : Slab) (c : ℕ) (onChunk : List ℕ → ZMod p) (onRow onA onLane : ℕ → ZMod p) (θ : Tabs (ZMod p)) : ZMod p :=
  ∑ card ∈ range c, ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2, ∑ row ∈ range t.rows, onChunk [card, j1, j2] * onRow row *
    ∑ a ∈ range t.A, ∑ lane ∈ range 32, onA a * onLane lane * t.entry θ card j1 a j2 row lane
theorem Slab.weigh_print (t : Slab) {c onChunk onRow onA onLane} (θ) (k : Factors (ℕ → ZMod p)) (coin u v : ZMod p)
    (chunk : ∀ card j1 j2, onChunk [card, j1, j2] = k.c1 card * k.c2 (t.first + t.J2 * j1 + j2))
    (row : ∀ r < t.rows, onRow r = ∑ q ∈ range (t.rows / 2), ∑ half ∈ range 2, (if r = 2 * q + half then 1 else 0) * (coin * k.d q * v ^ (32 * half)))
    (place : ∀ a < t.A, onA a = k.b1 (a % 4096) * k.b2 (a / 4096)) (lane : ∀ l < 32, onLane l = v ^ l) :
    t.weigh c onChunk onRow onA onLane θ =
      coin * t.print c k fun card j1 a j2 q => ∑ j ∈ range 64, t.pair θ card j1 a j2 q j * (u ^ (j / 64) * v ^ (j % 64)) := by
  simp only [weigh, print, mul_sum (a := coin)]
  refine sum_congr rfl fun card _ => sum_congr rfl fun j1 _ => ?_
  rw [sum_comm (s := range t.A)]; refine sum_congr rfl fun j2 _ => ?_
  rw [sum_congr rfl fun r hr => by rw [row r (mem_range.1 hr), mul_comm (onChunk _), mul_assoc], sum_pairs, sum_comm (s := range t.A)]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_sum (s := range t.A)]; rw [sum_comm]; refine sum_congr rfl fun a ha => ?_
  rw [show range 64 = range (2 * 32) from rfl, sum_range_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun half hh => sum_congr rfl fun l hl => ?_
  rw [mem_range] at hh hl
  rw [place a (mem_range.1 ha), lane l hl, chunk, pair, show (32 * half + l) / 64 = 0 by omega, show (32 * half + l) % 64 = 32 * half + l by omega,
    show (32 * half + l) / 32 = half by omega, show (32 * half + l) % 32 = l by omega]
  ring
theorem Slab.weigh_congr (t : Slab) {c onChunk onA onLane} {u v : ℕ → ZMod p} {θ θ'} (row : ∀ r < t.rows, u r = v r)
    (is : ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, ∀ r < t.rows, ∀ lane < 32, t.entry θ' card j1 a j2 r lane = t.entry θ card j1 a j2 r lane) :
    t.weigh c onChunk u onA onLane θ = t.weigh c onChunk v onA onLane θ' := by
  refine sum_congr rfl fun _ h0 => sum_congr rfl fun _ h1 => sum_congr rfl fun _ h3 => sum_congr rfl fun _ h4 => ?_
  rw [row _ (mem_range.1 h4), sum_congr rfl fun _ h2 => sum_congr rfl fun _ h5 => by
    rw [← is _ (mem_range.1 h0) _ (mem_range.1 h1) _ (mem_range.1 h2) _ (mem_range.1 h3) _ (mem_range.1 h4) _ (mem_range.1 h5)]]
theorem sum_forms {R : Type} [CommSemiring R] {rows slots n width} (a : slots * width ≤ rows) (b : slots * n ≤ rows) (coef) {u v : ℕ → R}
    (same : ∀ r < slots * n, u r = v r) (x : ℕ → R) : ∑ row ∈ range rows, (∑ slot ∈ range slots, ∑ form ∈ range n, ∑ plane ∈ range width,
      (if row = width * slot + plane then 1 else 0) * u (n * slot + form) * coef form plane) * x row = ∑ row ∈ range rows, v row * formRow slots n width coef x row := by
  simp only [formRow, sum_mul, mul_sum, sum_comm (s := range rows)]
  refine sum_congr rfl fun slot h => sum_congr rfl fun form g => sum_congr rfl fun plane e => ?_
  rw [mem_range] at h g e
  have : n * slot + form < slots * n := by nlinarith
  simp [show width * slot + plane < rows by nlinarith, this.trans_le b, same _ this, mul_assoc]
/-- Weights on the forms, moved to the planes. -/
theorem Slab.weigh_forms (t : Slab) {c onChunk onRow onA onLane} {slots n width : ℕ} {θ θ' : Tabs (ZMod p)} (a : slots * width ≤ t.rows) (b : slots * n ≤ t.rows)
    {coef : ℕ → ℕ → ZMod p} {u v : ℕ → ZMod p} (same : ∀ r < slots * n, u r = v r) (row : ∀ r < t.rows, onRow r = ∑ slot ∈ range slots, ∑ form ∈ range n, ∑ plane ∈ range width,
      (if r = width * slot + plane then 1 else 0) * u (n * slot + form) * coef form plane)
    (is : ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, ∀ r < t.rows, ∀ lane < 32,
      t.entry θ' card j1 a j2 r lane = formRow slots n width coef (t.entry θ card j1 a j2 · lane) r) :
    t.weigh c onChunk onRow onA onLane θ = t.weigh c onChunk v onA onLane θ' := by
  refine sum_congr rfl fun card h0 => sum_congr rfl fun j1 h1 => sum_congr rfl fun j2 h3 => ?_
  simp only [mul_sum, sum_comm (s := range t.rows)]
  refine sum_congr rfl fun e h2 => sum_congr rfl fun lane h5 => ?_
  simp only [mem_range] at h0 h1 h2 h3 h5
  have := congrArg (onChunk [card, j1, j2] * (onA e * onLane lane) * ·) (sum_forms a b coef same (t.entry θ card j1 e j2 · lane))
  simp only [mul_sum (s := range t.rows)] at this
  refine (sum_congr rfl fun r m => ?_).trans (this.trans (sum_congr rfl fun r m => ?_))
  · rw [row r (mem_range.1 m)]; ring
  · rw [is _ h0 _ h1 _ h2 _ h3 _ (mem_range.1 m) _ h5]; ring
/-- The same for plain words on (card, place, word). -/
theorem Slab.weigh_words (t : Slab) (one : t.J2 = 1) {c} (onChunk : List ℕ → ZMod p) (onRow onA onLane : ℕ → ZMod p) {θ} {X : ℕ → ℕ → ℕ → ZMod p}
    (is : ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ row < t.rows, ∀ lane < 32, t.entry θ card j1 a 0 row lane = X card (t.A * j1 + a) (32 * row + lane)) :
    ∑ card ∈ range c, ∑ q ∈ range (t.J1 * t.A * t.J2), ∑ w ∈ range (t.rows * 32),
      (∑ j1 ∈ range t.J1, ∑ a ∈ range t.A, (if q = t.A * j1 + a then 1 else 0) * onChunk [card, j1, 0] * onA a) *
      (∑ row ∈ range t.rows, ∑ lane ∈ range 32, (if w = 32 * row + lane then 1 else 0) * onRow row * onLane lane) * X card q w =
    t.weigh c onChunk onRow onA onLane θ := by
  simp only [weigh, one, mul_one, range_one, sum_singleton, mul_assoc (ite _ _ _), pick_digits]
  refine sum_congr rfl fun card hc => ?_
  rw [sum_congr rfl fun q hq => sum_congr rfl fun w hw => by rw [if_pos (mem_range.1 hq), if_pos (mem_range.1 hw)],
    ← sum_divMod t.J1 t.A fun q j1 a => ∑ w ∈ range (t.rows * 32), onChunk [card, j1, 0] * onA a * (onRow (w / 32) * onLane (w % 32) * X card q w)]
  refine sum_congr rfl fun j1 hj => ?_
  simp only [mul_sum]; rw [sum_comm (s := range t.rows)]; refine sum_congr rfl fun a ha => ?_
  rw [← sum_divMod t.rows 32 fun w row lane => onChunk [card, j1, 0] * onA a * (onRow row * onLane lane * X card (t.A * j1 + a) w)]
  refine sum_congr rfl fun row hr => sum_congr rfl fun l hl => ?_
  simp only [mem_range] at *
  rw [is _ hc _ hj _ ha _ hr _ hl]; ring
end Readable.Direct
