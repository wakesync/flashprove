-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The chain on a stage's tables: luck, honest range, and the identities behind its sum-checks. -/
import Direct.StageChainLuck
import Direct.StageRingMath
import Direct.IndexBits
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open Finset KL Function
variable {F : Type} [Field F]

theorem sum_strides (f : ℕ → F) (n : ℕ) : ∀ s, ∑ c ∈ range (n * s), f c = ∑ i ∈ range s, ∑ k ∈ range n, f (n * i + k)
  | 0 => by simp
  | s + 1 => by rw [Nat.mul_succ, sum_range_add, sum_strides f n s, sum_range_succ]
section
variable {a b c d e : Finset ℕ}
theorem third_first (f : ℕ → ℕ → ℕ → F) : ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, f i j k = ∑ k ∈ c, ∑ i ∈ a, ∑ j ∈ b, f i j k :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
theorem fourth_first (f : ℕ → ℕ → ℕ → ℕ → F) : ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, f i j k l = ∑ l ∈ d, ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, f i j k l :=
  (sum_congr rfl fun _ _ => third_first _).trans sum_comm
theorem fifth_first (f : ℕ → ℕ → ℕ → ℕ → ℕ → F) :
    ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, ∑ m ∈ e, f i j k l m = ∑ m ∈ e, ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, ∑ l ∈ d, f i j k l m :=
  (sum_congr rfl fun _ _ => fourth_first _).trans sum_comm
end
local macro "next_sum" : tactic => `(tactic| refine sum_congr rfl fun _ _ => ?_)
theorem Small.bit {R : ℤ} {b x : F} (hb : Bit b) (h : Small R x) : Small R (b * x) := by
  rcases hb with rfl | rfl; exacts [by simpa using h.zero, by simpa using h]
theorem Small.many {R : ℤ} {n : ℕ} {x : ℕ → F} (h : ∀ i < n, Small R (x i)) : Small (n * R) (∑ i ∈ range n, x i) := by
  simpa using Small.sum (s := range n) (R := fun _ => R) fun i m => h i (mem_range.1 m)

namespace Layout
variable (L : Layout) (X : Wide F)
/-- Each table with the number of its first chunk. -/
def chunked (ts : List Slab) (first : ℕ) : List (Slab × ℕ) := ts.zip (starts (ts.map fun t => t.J1 * t.J2) first)
/-- The tables' chunks one behind the other, filled up with zeros. -/
def stacked (ts : List Slab) (first : ℕ) (card chunk row a lane : ℕ) : F := ((chunked ts first).map fun q => ∑ j1 ∈ range q.1.J1,
  ∑ j2 ∈ range q.1.J2, if chunk = q.2 + q.1.J2 * j1 + j2 ∧ row < q.1.rows ∧ a < q.1.A then L.part X q.1 card j1 a j2 row lane else 0).sum
variable {L X} {card lane : ℕ}
theorem chunk_lt {t : Slab} {j1 j2} (a : j1 < t.J1) (b : j2 < t.J2) : t.J2 * j1 + j2 < t.J1 * t.J2 := mul_comm j1 _ ▸ Lot.pair_lt a b
theorem chunked_mem : ∀ {ts first q}, q ∈ chunked ts first → q.1 ∈ ts ∧ first ≤ q.2 ∧ q.2 + q.1.J1 * q.1.J2 ≤ first + (ts.map fun t => t.J1 * t.J2).sum
  | t :: ts, first, q, h => by
    simp only [chunked, List.map_cons, starts_cons, List.zip_cons_cons, List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | h
    · simp
    · have := chunked_mem h; exact ⟨.inr this.1, by omega⟩
theorem stacked_at {j1 j2 a row} {t : Slab} (h1 : j1 < t.J1) (h2 : j2 < t.J2) (ha : a < t.A) (hr : row < t.rows) : ∀ {ts} first, t ∈ ts →
    ∃ chunk, first ≤ chunk ∧ chunk < first + (ts.map fun t => t.J1 * t.J2).sum ∧ L.stacked X ts first card chunk row a lane = L.part X t card j1 a j2 row lane
  | s :: ts, first, h => by
    simp only [stacked, chunked, List.map_cons, starts_cons, List.zip_cons_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have := chunk_lt h1 h2
      refine ⟨first + t.J2 * j1 + j2, by omega, by omega, ?_⟩
      rw [List.sum_eq_zero (List.forall_mem_map.2 fun q m => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (by have := (chunked_mem m).2.1; omega)), add_zero,
        sum_eq_single_of_mem j1 (mem_range.2 h1) fun i _ ne => sum_eq_zero fun j m => if_neg fun e => ne ((digit_eq (mem_range.1 m) h2).1 (by omega)).1,
        sum_eq_single_of_mem j2 (mem_range.2 h2) fun i _ ne => if_neg (by omega), if_pos ⟨rfl, hr, ha⟩]
    · obtain ⟨c, a, b, e⟩ := stacked_at h1 h2 ha hr (first + s.J1 * s.J2) h
      refine ⟨c, by omega, by omega, ?_⟩
      rw [sum_eq_zero fun i m => sum_eq_zero fun j n => if_neg (by have := chunk_lt (mem_range.1 m) (mem_range.1 n); omega), zero_add]; exact e
theorem weigh_stacked {ts chunks rows n} (room : (ts.map fun t => t.J1 * t.J2).sum ≤ chunks) (fit : ∀ t ∈ ts, t.rows ≤ rows ∧ t.A ≤ n) (w : ℕ → ℕ → ℕ → F) :
    ∑ chunk ∈ range chunks, ∑ row ∈ range rows, ∑ a ∈ range n, w chunk row a * L.stacked X ts 0 card chunk row a lane =
      ((chunked ts 0).map fun q => ∑ j1 ∈ range q.1.J1, ∑ j2 ∈ range q.1.J2, ∑ row ∈ range q.1.rows, ∑ a ∈ range q.1.A,
        w (q.2 + q.1.J2 * j1 + j2) row a * L.part X q.1 card j1 a j2 row lane).sum := by
  have all := @chunked_mem ts 0
  unfold stacked; generalize chunked ts 0 = l at all
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih fun h => all (.tail _ h), mul_sum]
    obtain ⟨m, -, le⟩ := all (.head _)
    refine congrArg (· + _) ?_
    rw [fourth_first]; refine sum_congr rfl fun j1 h1 => ?_
    rw [fourth_first]; refine sum_congr rfl fun j2 h2 => ?_
    have := chunk_lt (mem_range.1 h1) (mem_range.1 h2)
    rw [sum_eq_single_of_mem (q.2 + q.1.J2 * j1 + j2) (mem_range.2 (by omega)) fun c _ ne => by simp [ne]]
    refine (sum_subset_zero_on_sdiff (range_mono (fit _ m).1) (fun r h => by simp at h; simp [h.2.not_gt]) fun r h => ?_).symm
    exact sum_subset_zero_on_sdiff (range_mono (fit _ m).2) (fun r h => by simp at h; simp [h.2.not_gt]) fun a g => by simp [mem_range.1 h, mem_range.1 g]
end Layout

namespace Sifting
variable (x : Sifting F) (L : Layout) (X : Wide F) (y : (card chunk row a lane : ℕ) → F)
/-- The chain's sizes fit the tables. -/
structure Fits : Prop extends x.Ok where
  same : x.cards = L.cards
  room : (L.tables.map fun t => t.J1 * t.J2).sum ≤ x.chunks
  each : ∀ t ∈ L.tables, t.rows ≤ x.rows ∧ t.A ≤ 2048 * x.periods
/-- **The true sums**, by number 12 g + k and k'. -/
def Z (n k' : ℕ) : F := x.S4 (L.stacked X L.tables 0) (n / 12) (n % 12) k'
/-- If the sums are small, so are all entries. -/
def Lucky (R : ℤ) : Prop := (∀ n < 192, ∀ k' < 12, Small R (x.Z L X n k')) → L.Entries X (Small (16 * R))
def twoLevels (g k a lane : ℕ) : F := ∑ k' ∈ range 8, x.B2 (at2 g k (a / 2048) k') * x.B1 (at1 g k' a lane)
/-- **The weights that stay masked.** -/
def v (onSums : ℕ → ℕ → F) (a lane : ℕ) : F := ∑ g ∈ range 16, ∑ k ∈ range 10, onSums g k * x.twoLevels g k a lane
theorem S2_eq (g k card chunk row) : x.S2 y g k card chunk row =
    ∑ lane ∈ range 32, ∑ a ∈ range (2048 * x.periods), x.twoLevels g k a lane * y card chunk row a lane := by
  simp only [S2, S1, twoLevels, sum_strides, mul_sum, sum_mul]
  rw [fourth_first]; next_sum; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun a h => ?_
  have := mem_range.1 h
  next_sum
  rw [at1, at1, show (2048 * i + a) / 2048 = i by omega, show (2048 * i + a) % 4 = a % 4 by omega, Nat.mul_add_mod, mul_assoc]
/-- The operands of the first sum-check on (card, chunk, group), and of the second on (group, sum, row). -/
def upper (g3 : ℕ → F) (card chunk g : ℕ) : F := ∑ k ∈ range 12, g3 k * x.S3 y g k card chunk
def upperBits (g4 : ℕ → F) (card chunk g : ℕ) : F := ∑ k ∈ range 12, g4 (12 * g + k) * x.B4 (x.at4 g k card chunk)
def lower (c : F) (e0 e1 : ℕ → F) (g k row : ℕ) : F := ∑ card ∈ range x.cards, ∑ chunk ∈ range x.chunks, c * e0 card * e1 chunk * x.S2 y g k card chunk row
def lowerBits (e2 g3 : ℕ → F) (g k' row : ℕ) : F := ∑ k ∈ range 12, e2 g * g3 k * x.B3 (x.at3 g k k' row)
theorem upper_eq (g4 g3 : ℕ → F) : ∑ n ∈ range 192, ∑ k ∈ range 12, g4 n * g3 k * x.S4 y (n / 12) (n % 12) k =
    ∑ card ∈ range x.cards, ∑ chunk ∈ range x.chunks, ∑ g ∈ range 16, x.upper y g3 card chunk g * x.upperBits g4 card chunk g := by
  rw [sum_strides _ 12 16]
  simp only [S4, upper, upperBits, mul_sum, sum_mul]
  rw [fourth_first]; next_sum; rw [fourth_first]; next_sum
  refine sum_congr rfl fun g _ => sum_congr rfl fun k h => ?_
  have := mem_range.1 h
  next_sum
  rw [show (12 * g + k) / 12 = g by omega, show (12 * g + k) % 12 = k by omega]; ring
theorem lower_eq (c : F) (e0 e1 e2 g3 : ℕ → F) :
    c * ∑ card ∈ range x.cards, ∑ chunk ∈ range x.chunks, ∑ g ∈ range 16, e0 card * e1 chunk * e2 g * x.upper y g3 card chunk g =
    ∑ g ∈ range 16, ∑ k ∈ range 10, ∑ row ∈ range x.rows, x.lower y c e0 e1 g k row * x.lowerBits e2 g3 g k row := by
  simp only [S3, upper, lower, lowerBits, mul_sum, sum_mul]
  rw [third_first]; next_sum; rw [fourth_first]; next_sum; rw [fourth_first]; next_sum; rw [third_first]
  next_sum; next_sum; next_sum; ring
variable {x L X}
theorem list_sum_comm {α : Type} (s : Finset ℕ) (l : List α) (f : ℕ → α → F) : ∑ i ∈ s, (l.map (f i)).sum = (l.map fun a => ∑ i ∈ s, f i a).sum := by
  induction l <;> simp [sum_add_distrib, *]
theorem last_eq (fit : x.Fits L) (c' c : F) (e0 e1 f0 f1 f2 : ℕ → F) :
    c' * ∑ g ∈ range 16, ∑ k ∈ range 10, ∑ row ∈ range x.rows, f0 g * f1 k * f2 row * x.lower (L.stacked X L.tables 0) c e0 e1 g k row =
    ((Layout.chunked L.tables 0).map fun q => ∑ card ∈ range x.cards, ∑ j1 ∈ range q.1.J1, ∑ j2 ∈ range q.1.J2, ∑ row ∈ range q.1.rows,
      c' * c * e0 card * e1 (q.2 + q.1.J2 * j1 + j2) * f2 row * L.values X q.1 (x.v (f0 · * f1 ·)) card j1 j2 row).sum := by
  rw [← list_sum_comm]
  simp only [lower, S2_eq, mul_sum]
  rw [fourth_first]; refine sum_congr rfl fun card _ => ?_
  rw [fifth_first]
  trans ∑ lane ∈ range 32, ∑ chunk ∈ range x.chunks, ∑ row ∈ range x.rows, ∑ a ∈ range (2048 * x.periods),
    (c' * c * e0 card * e1 chunk * f2 row * x.v (f0 · * f1 ·) a lane) * L.stacked X L.tables 0 card chunk row a lane
  · next_sum; rw [fourth_first]; next_sum; rw [third_first]; next_sum; rw [third_first]; next_sum
    simp only [v, mul_sum, sum_mul]; next_sum; next_sum; ring
  · simp only [Layout.weigh_stacked fit.room fit.each, list_sum_comm, Layout.values, mul_sum]
    refine congrArg _ (List.map_congr_left fun q _ => ?_)
    rw [← fifth_first]; simp only [mul_assoc]
/-- Honest bits keep the sums in range. -/
theorem Z_small (fit : x.Fits L) (bits : ∀ i, Bit (x.B1 i) ∧ Bit (x.B2 i) ∧ Bit (x.B3 i) ∧ Bit (x.B4 i)) (h : L.Entries X Bit) (n k') :
    Small (8 * 10 * 32 * L.cards * (L.tables.map fun t => t.J1 * t.A * t.J2 * t.rows).sum : ℕ) (x.Z L X n k') := by
  have e : x.Z L X n k' = ∑ card ∈ range x.cards, ∑ lane ∈ range 32, ∑ chunk ∈ range x.chunks, ∑ row ∈ range x.rows, ∑ a ∈ range (2048 * x.periods),
      (x.B4 (x.at4 (n / 12) (n % 12) card chunk) * ∑ k ∈ range 10, x.B3 (x.at3 (n / 12) k' k row) * x.twoLevels (n / 12) k a lane) *
        L.stacked X L.tables 0 card chunk row a lane := by
    simp only [Z, S4, S3, S2_eq, mul_sum, sum_mul]
    next_sum; rw [fourth_first]; next_sum; next_sum; rw [← third_first]; simp only [mul_assoc]
  have one : Small 1 (1 : F) := ⟨1, by simp⟩
  rw [e, fit.same]
  refine (Small.many (R := 32 * (80 * (L.tables.map fun t => t.J1 * t.A * t.J2 * t.rows).sum : ℕ)) fun card hc => Small.many fun lane hl => ?_).mono (by push_cast; linarith)
  rw [Layout.weigh_stacked fit.room fit.each]
  have all := @Layout.chunked_mem L.tables 0
  rw [show (L.tables.map fun t => t.J1 * t.A * t.J2 * t.rows) = (Layout.chunked L.tables 0).map fun q => q.1.J1 * q.1.A * q.1.J2 * q.1.rows by
    conv_lhs => rw [← List.map_fst_zip (l₁ := L.tables) (l₂ := starts (L.tables.map fun t => t.J1 * t.J2) 0) (by simp), List.map_map]
    rfl]
  generalize Layout.chunked L.tables 0 = l at all
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons q l ih =>
    obtain ⟨a, a1, a2, ha⟩ := ih fun h => all (.tail _ h)
    obtain ⟨b, b1, b2, hb⟩ := Small.many fun j1 h1 => Small.many fun j2 h2 => Small.many fun row hr => Small.many fun a ha =>
      mul_comm (L.part X q.1 card j1 a j2 row lane) _ ▸ Small.bit (h q.1 j1 j2 a ⟨(all (.head _)).1, h1, h2, ha⟩ card hc row hr lane hl)
        (Small.bit (bits (x.at4 (n / 12) (n % 12) card (q.2 + q.1.J2 * j1 + j2))).2.2.2 (Small.many (n := 10) fun k _ => Small.bit (bits (x.at3 (n / 12) k' k row)).2.2.1
          (show Small _ (x.twoLevels (n / 12) k a lane) from Small.many fun k'' _ => Small.bit (bits _).2.1 (mul_one (x.B1 _) ▸ Small.bit (bits _).1 one))))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨b + a, ?_, ?_, by rw [ha, hb, Int.cast_add]⟩ <;> push_cast at * <;> linarith
theorem S4_congr {B1 B2 B3 B4 y g k k'} (ok : x.Ok) (h1 : ∀ i < 3 ^ 7 * 2048 / 4, x.B1 i = B1 i) (h2 : ∀ i < 16 * 10 * 8 * x.periods, x.B2 i = B2 i)
    (h3 : ∀ i < 3 ^ 7 * stride (10 * x.rows), x.B3 i = B3 i) (h4 : ∀ i < 3 ^ 7 * stride (x.chunks * x.cards), x.B4 i = B4 i)
    (hg : g < 16) (hk : k < 12) (hk' : k' < 12) : x.S4 y g k k' = S4 { x with B1, B2, B3, B4 } y g k k' := by
  obtain ⟨b3, b4⟩ := ok.bounds
  refine sum_congr rfl fun c m => sum_congr rfl fun h n => congrArg₂ _ (h4 _ (windowAt_lt hk (b4 _ (mem_range.1 m) _ (mem_range.1 n)).1)) ?_
  refine sum_congr rfl fun k2 m => sum_congr rfl fun r n => congrArg₂ _ (h3 _ (windowAt_lt hk' (b3 _ (mem_range.1 m) _ (mem_range.1 n)))) ?_
  refine sum_congr rfl fun i u => sum_congr rfl fun k1 n => congrArg₂ _ (h2 _ ?_) ?_
  · simp only [mem_range] at m n u; unfold at2; omega
  · simp only [S1, h1 _ (at1_lt ..)]

section
variable {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) (cards periods rows chunks : ℕ)
/-- The bits as the four runs of a toss give them. -/
def pooled (raw : Raw) : Sifting (ZMod p) :=
  ⟨Ring.pool gen (3 ^ 7 * 2048 / 4) (raw 0), Ring.pool gen (16 * 10 * 8 * periods) (raw 1), Ring.pool gen (3 ^ 7 * stride (10 * rows)) (raw 2),
    Ring.pool gen (3 ^ 7 * stride (chunks * cards)) (raw 3), cards, periods, rows, chunks⟩
theorem lucky {X : Wide (ZMod p)} (fit : (pooled gen cards periods rows chunks 0).Fits L) (R : ℤ) :
    Pr ((sizes cards periods rows chunks).map (ceilDiv · 256)) (fun raw => ¬ (pooled gen cards periods rows chunks raw).Lucky L X R) ≤ up risk := by
  refine (Pr_mono fun raw h => ?_).trans (catches (L.stacked X L.tables 0) ⟨fit.cards, fit.rows, fit.chunks⟩ R)
  refine (Classical.not_imp.1 h).imp (fun h g hg k hk k' hk' => ?_) (mt fun h t j1 j2 a ⟨m, h1, h2, ha⟩ card hc row hr lane hl => ?_)
  · have := h (12 * g + k) (by omega) k' hk'
    rw [Z, show (12 * g + k) / 12 = g by omega, show (12 * g + k) % 12 = k by omega] at this
    exact S4_congr (x := pooled gen cards periods rows chunks raw) ⟨fit.cards, fit.rows, fit.chunks⟩ (fun _ => Ring.pool_eq gen raw) (fun _ => Ring.pool_eq gen raw)
      (fun _ => Ring.pool_eq gen raw) (fun _ => Ring.pool_eq gen raw) hg hk hk' ▸ this
  · obtain ⟨c, -, b, e⟩ := Layout.stacked_at (L := L) (X := X) (card := card) (lane := lane) h1 h2 ha hr 0 m
    exact e ▸ h card (hc.trans_eq fit.same.symm) c (by have := fit.room; simp only [pooled] at this; omega) row (hr.trans_le (fit.each t m).1) a (ha.trans_le (fit.each t m).2) lane hl
end
end Sifting
end Readable.Direct
