-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums over the words of u. -/
import Direct.Slab
import Direct.IndexBits
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct
open Finset KL
variable {F : Type} [Field F]
theorem sum_pieces {M : Type} [AddCommMonoid M] (m n : ℕ) (f : ℕ → M) :
    ∑ x ∈ range (m * n), f x = ∑ a ∈ range m, ∑ b ∈ range n, f (n * a + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm m n]
theorem Slab.blocks_near (t : Slab) : t.A ≤ t.blocks * 512 ∧ t.blocks * 512 < t.A + 512 := by unfold blocks ceilDiv; omega
def Slab.blockAt (t : Slab) (j1 j2 b : ℕ) : ℕ := t.first / 512 + (t.blocks * (t.J2 * j1 + j2) + b)
theorem Slab.number_under (t : Slab) {j1 j2 a} (h1 : j1 < t.J1) (h2 : j2 < t.J2) (ha : a < t.blocks * 512) :
    t.number j1 j2 a < t.first + t.span := by
  have : j1 * t.J2 + j2 + 1 ≤ t.J1 * t.J2 := by nlinarith
  have := Nat.mul_le_mul_right (t.blocks * 512) this
  unfold number span; nlinarith
namespace Layout
variable {L : Layout} (ok : L.Ok) {t : Slab} {u : List ℕ → F}
/-- u is 0 at the numbers without a place. -/
def Absent (L : Layout) (r : Row F) : Prop := ∀ side < L.sides, ∀ x < L.numbers, ¬L.Placed x → r side x = 0
include ok
theorem run_eq : L.cards * (512 / L.cards) = 512 := Nat.mul_div_cancel' (ok.cards.trans (by decide))
theorem row_at (side b) {card i} (hc : card < L.cards) (hi : i < 512 / L.cards) :
    L.row u side (512 * b + (512 / L.cards * card + i)) = u [card, side, b, i] := by
  have e := run_eq ok
  unfold row
  generalize 512 / L.cards = n at *
  have : n * card + i < 512 := by nlinarith
  have a : (512 * b + (n * card + i)) % n = i := by
    rw [← e, mul_comm L.cards, mul_assoc, ← add_assoc, ← mul_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [a, Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt this]; rfl
theorem sum_block (side b) (g : ℕ → F → F) : ∑ card ∈ range L.cards, ∑ i ∈ range (512 / L.cards),
    g (512 / L.cards * card + i) (u [card, side, b, i]) = ∑ a ∈ range 512, g a (L.row u side (512 * b + a)) := by
  conv_rhs => rw [← run_eq ok, sum_pieces, run_eq ok]
  exact sum_congr rfl fun _ hc => sum_congr rfl fun _ hi => by rw [row_at ok _ _ (mem_range.1 hc) (mem_range.1 hi)]
theorem number_block (m : t ∈ L.tables) (j1 j2 b a) : 512 * t.blockAt j1 j2 b + a = t.number j1 j2 (512 * b + a) := by
  unfold Slab.blockAt Slab.number; rw [mul_add, Nat.mul_div_cancel' (ok.each t m).1]; ring
/-- The words of a chunk. -/
theorem sum_chunk (m : t ∈ L.tables) (side j1 j2) (g : ℕ → F → F) : ∑ b ∈ range t.blocks, ∑ card ∈ range L.cards,
    ∑ i ∈ range (512 / L.cards), g (512 * b + 512 / L.cards * card + i) (u [card, side, t.blockAt j1 j2 b, i]) =
      ∑ a ∈ range (t.blocks * 512), g a (L.row u side (t.number j1 j2 a)) := by
  rw [sum_pieces]
  refine sum_congr rfl fun b _ => ?_
  simp only [add_assoc, ← number_block ok m]
  exact sum_block ok side _ fun a => g (512 * b + a)
theorem Ok.disjoint {s} (m : s ∈ L.tables) (m' : t ∈ L.tables) (ne : s ≠ t) : s.first + s.span ≤ t.first ∨ t.first + t.span ≤ s.first :=
  have : Std.Symm fun s t : Slab => s.id ≠ t.id ∧ (s.first + s.span ≤ t.first ∨ t.first + t.span ≤ s.first) := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  (ok.apart.forall m m' ne).2
theorem number_same {s} (m : t ∈ L.tables) (m' : s ∈ L.tables) {j1 j2 a i1 i2 b} (h1 : j1 < t.J1) (h2 : j2 < t.J2) (ha : a < t.blocks * 512)
    (g1 : i1 < s.J1) (g2 : i2 < s.J2) (hb : b < s.blocks * 512) (e : t.number j1 j2 a = s.number i1 i2 b) : t = s ∧ a = b := by
  have x := t.number_under h1 h2 ha; have y := s.number_under g1 g2 hb
  obtain rfl : t = s := by
    by_contra ne
    have := ok.disjoint m m' ne
    unfold Slab.number at *; omega
  refine ⟨rfl, ?_⟩
  have := congrArg (· % (t.blocks * 512)) (show (j1 * t.J2 + j2) * (t.blocks * 512) + a = (i1 * t.J2 + i2) * (t.blocks * 512) + b by
    unfold Slab.number at e; simp only [← mul_assoc]; omega)
  simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
theorem Absent.behind {r : Row F} (h : L.Absent r) (m : t ∈ L.tables) {side j1 j2 a} (hs : side < L.sides) (h1 : j1 < t.J1) (h2 : j2 < t.J2)
    (low : t.A ≤ a) (ha : a < t.blocks * 512) : r side (t.number j1 j2 a) = 0 :=
  h _ hs _ ((t.number_under h1 h2 ha).trans_le ((ok.each t m).2.1.trans ok.room)) fun ⟨s, _, _, b, ⟨m', g1, g2, hb⟩, e⟩ => by
    obtain ⟨rfl, rfl⟩ := number_same ok m m' h1 h2 ha g1 g2 (hb.trans_le s.blocks_near.1) e; omega
theorem Absent.spare {r : Row F} (h : L.Absent r) {side x} (hs : side < L.sides) (low : (L.tables.map (·.span)).sum ≤ x)
    (hx : x < L.numbers) : r side x = 0 := h _ hs _ hx fun ⟨s, _, _, b, ⟨m, g1, g2, hb⟩, e⟩ => by
  have := (s.number_under g1 g2 (hb.trans_le s.blocks_near.1)).trans_le (ok.each s m).2.1; omega
theorem Absent.chunk {r : Row F} (h : L.Absent r) (m : t ∈ L.tables) {side j1 j2} (hs : side < L.sides) (h1 : j1 < t.J1) (h2 : j2 < t.J2)
    (g : ℕ → F → F) (zero : ∀ a, g a 0 = 0) : ∑ a ∈ range (t.blocks * 512), g a (r side (t.number j1 j2 a)) =
      ∑ a ∈ range t.A, g a (r side (t.number j1 j2 a)) :=
  (sum_subset (range_mono t.blocks_near.1) fun a ha no => by
    rw [h.behind ok m hs h1 h2 (by simpa using no) (mem_range.1 ha), zero]).symm
/-- The tables' runs of numbers leave no gap. -/
theorem covered {x} (hx : x < (L.tables.map (·.span)).sum) : ∃ t ∈ L.tables, t.first ≤ x ∧ x < t.first + t.span := by
  have nodup : L.tables.Nodup := ok.apart.imp (S := (· ≠ ·)) fun h e => h.1 (congrArg _ e)
  have : L.tables.toFinset.biUnion (fun t => Ico t.first (t.first + t.span)) = range (L.tables.map (·.span)).sum := by
    refine eq_of_subset_of_card_le (biUnion_subset.2 fun t m y hy => mem_range.2 ((mem_Ico.1 hy).2.trans_le
      (ok.each t (List.mem_toFinset.1 m)).2.1)) (le_of_eq ?_)
    rw [card_biUnion, card_range, ← List.sum_toFinset _ nodup]; · simp
    intro s m t m' ne
    have := ok.disjoint (by simpa using m) (by simpa using m') ne
    exact disjoint_left.2 fun y a b => by rw [mem_Ico] at a b; omega
  obtain ⟨t, m, h⟩ := mem_biUnion.1 (this.ge (mem_range.2 hx))
  exact ⟨t, List.mem_toFinset.1 m, mem_Ico.1 h⟩
/-- It suffices to look at the spare blocks, and at the last block of each chunk. -/
theorem absent_of {r : Row F} (spare : ∀ side < L.sides, ∀ x < L.numbers, (L.tables.map (·.span)).sum ≤ x → r side x = 0)
    (behind : ∀ side < L.sides, ∀ t ∈ L.tables, t.A % 512 ≠ 0 → ∀ j1 < t.J1, ∀ j2 < t.J2, ∀ a < 512, t.A % 512 ≤ a →
      r side (512 * t.blockAt j1 j2 (t.blocks - 1) + a) = 0) : L.Absent r := fun side hs x hx no => by
  by_cases h : (L.tables.map (·.span)).sum ≤ x; · exact spare _ hs _ hx h
  obtain ⟨t, m, a, b⟩ := covered ok (not_le.1 h)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨-, -, -, -, pA, pJ, -⟩ := ok.each t m
  have le := t.blocks_near
  have h2 : y / (t.blocks * 512) % t.J2 < t.J2 := Nat.mod_lt _ pJ
  have h1 : y / (t.blocks * 512) / t.J2 < t.J1 := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by unfold Slab.span at b; nlinarith))
  have ha : y % (t.blocks * 512) < t.blocks * 512 := Nat.mod_lt _ (by omega)
  have e : t.first + y = t.number (y / (t.blocks * 512) / t.J2) (y / (t.blocks * 512) % t.J2) (y % (t.blocks * 512)) := by
    rw [Slab.number, Nat.div_add_mod', mul_assoc, add_assoc, Nat.div_add_mod']
  have low : t.A ≤ y % (t.blocks * 512) := not_lt.1 fun h => no ⟨t, _, _, _, ⟨m, h1, h2, h⟩, e⟩
  generalize y % (t.blocks * 512) = a at *
  have := behind _ hs t m (by omega) _ h1 _ h2 (a - 512 * (t.blocks - 1)) (by omega) (by omega)
  rwa [number_block ok m, Nat.add_sub_cancel' (by omega), ← e] at this

/-! ## Weights by number -/
omit ok
variable (L) in
def dot (h g : Row F) : F := ∑ side ∈ range L.sides, ∑ x ∈ range L.numbers, h side x * g side x
/-- Weights on a table's whole blocks. -/
def _root_.Readable.Direct.Slab.spread (t : Slab) (k : (side j1 j2 a : ℕ) → F) : Row F := fun side x =>
  ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2, ∑ a ∈ range (t.blocks * 512), if x = t.number j1 j2 a then k side j1 j2 a else 0
theorem dot_add (h h' g : Row F) : L.dot (h + h') g = L.dot h g + L.dot h' g := by simp [dot, add_mul, sum_add_distrib]
theorem dot_sum {α} (l : List α) (h : α → Row F) (g) : L.dot (l.map h).sum g = (l.map fun y => L.dot (h y) g).sum := by
  induction l with
  | nil => simp [dot]
  | cons a l ih => simp [dot_add, ih]
variable (L) in
/-- The same weights on the sheet that begins with u, on (card, i). -/
def onSheet (h : Row F) (l : List ℕ) : F := let run := 512 / L.cards; let blocks := L.numbers / 512; let i := l.getD 1 0
  if i < L.sides * blocks * run then h (i / run / blocks) (512 * (i / run % blocks) + (run * l.getD 0 0 + i % run)) else 0
variable (L) in
def start (y : List ℕ → F) (l : List ℕ) : F :=
  y [l.getD 0 0, 512 / L.cards * (L.numbers / 512 * l.getD 1 0 + l.getD 2 0) + l.getD 3 0]
include ok
theorem dot_spread (m : t ∈ L.tables) (k) (g : Row F) : L.dot (t.spread k) g = ∑ side ∈ range L.sides, ∑ j1 ∈ range t.J1,
    ∑ j2 ∈ range t.J2, ∑ a ∈ range (t.blocks * 512), k side j1 j2 a * g side (t.number j1 j2 a) := by
  refine sum_congr rfl fun side _ => ?_
  simp only [Slab.spread, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun j1 h1 => ?_
  rw [sum_comm]; refine sum_congr rfl fun j2 h2 => ?_
  rw [sum_comm]; refine sum_congr rfl fun a ha => ?_
  simp [(t.number_under (mem_range.1 h1) (mem_range.1 h2) (mem_range.1 ha)).trans_le ((ok.each t m).2.1.trans ok.room)]
theorem blocks_eq : L.numbers / 512 * 512 = L.numbers :=
  Nat.div_mul_cancel ((Dvd.dvd.mul_left (by decide) _).trans ok.numbers)
theorem dot_words (h : Row F) : L.dot h (L.row u) = ∑ side ∈ range L.sides, ∑ b ∈ range (L.numbers / 512), ∑ card ∈ range L.cards,
    ∑ i ∈ range (512 / L.cards), h side (512 * b + (512 / L.cards * card + i)) * u [card, side, b, i] := by
  refine sum_congr rfl fun side _ => ?_
  conv_lhs => rw [← blocks_eq ok, sum_pieces]
  exact sum_congr rfl fun b _ => (sum_block ok side b fun a y => h side (512 * b + a) * y).symm
theorem dot_sheet (h : Row F) (y : List ℕ → F) {size} (room : L.sides * (L.numbers / 512) * (512 / L.cards) ≤ size) :
    ∑ card ∈ range L.cards, ∑ i ∈ range size, L.onSheet h [card, i] * y [card, i] = L.dot h (L.row (L.start y)) := by
  rw [dot_words ok]
  simp only [sum_comm (t := range L.cards)]
  refine sum_congr rfl fun card _ => ?_
  rw [← sum_subset (range_mono room) fun i _ no => by simp [onSheet, show ¬i < _ by simpa using no], sum_pieces, sum_pieces]
  refine sum_congr rfl fun s hs => sum_congr rfl fun b hb => sum_congr rfl fun i hi => ?_
  rw [mem_range] at hs hb hi
  unfold onSheet start
  generalize 512 / L.cards = n at *; generalize L.numbers / 512 = B at *
  have : B * s + b + 1 ≤ L.sides * B := by nlinarith
  have : n * (B * s + b) + i < L.sides * B * n := by nlinarith
  simp [this, Nat.mul_add_div (show n > 0 by omega), Nat.mul_add_div (show B > 0 by omega), Nat.div_eq_of_lt, Nat.mod_eq_of_lt, hi, hb]

/-- A table's weights after step 5, with those on (a, lane) parted into the chain's and the others. -/
structure Parted (F : Type) extends Left F where
  (onChain : F) (rest : (a lane : ℕ) → F)
variable (L) (coef ofQ ofL : F) (onCard onLane : ℕ → F) (v : (a lane : ℕ) → F) (all : List (Parted F))
omit ok
def chunk (y : Parted F) (side j1 j2 : ℕ) : F := ∑ card ∈ range L.half, coef * onCard card * ofL * y.onChunk (L.half * side + card) j1 j2
def lanes (a : ℕ) : F := ∑ lane ∈ range 32, onLane lane * v a lane
/-- The chain's masked weights on u. -/
def chainWeights : Row F :=
  (all.map fun y => y.t.spread fun side j1 j2 a => L.chunk coef ofL onCard y side j1 j2 * y.onChain * lanes onLane v a).sum
def wide (t : Slab) (g : Row F) : F :=
  ∑ side ∈ range L.sides, ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2, ∑ a ∈ range (t.blocks * 512), g side (t.number j1 j2 a)
/-- What weighValues and weighGram claim of a table. -/
def claimed (r : Row F) (y : Parted F) : F :=
  (L.places y.t fun side j1 j2 a => L.chunk coef ofL onCard y side j1 j2 * lanes onLane y.rest a * r side (y.t.number j1 j2 a)) +
  (coef * (ofQ * y.onSquares) * L.wide y.t (r * r) + coef * (ofL * y.onTotals) * L.wide y.t r)
variable {L all onCard onLane v}
include ok in
/-- **The terms on the fold move to u.** -/
theorem weighed {r : Row F} (absent : L.Absent r) (cards : ∑ i ∈ range L.half, onCard i = 1) (lane : ∑ i ∈ range 32, onLane i = 1)
    (each : ∀ y ∈ all, y.t ∈ L.tables ∧ ∀ a < y.t.A, ∀ l < 32, y.w a l = y.onChain * v a l + y.rest a l) :
    (all.map (L.claimed coef ofQ ofL onCard onLane r)).sum + L.dot (L.chainWeights coef ofL onCard onLane v all) r =
      coef * (ofQ * L.squares (all.map (·.toLeft)) (r * r) + ofL * ∑ card ∈ range L.half, ∑ lane ∈ range 32,
        onCard card * onLane lane * L.linear (all.map (·.toLeft)) card lane r) := by
  rw [chainWeights, dot_sum]
  induction all with
  | nil => simp [squares, linear]
  | cons y all ih =>
    obtain ⟨⟨m, w⟩, each⟩ := List.forall_mem_cons.1 each
    have cut (g : ℕ → ℕ → ℕ → ℕ → F → F) (zero : ∀ s j1 j2 a, g s j1 j2 a 0 = 0) : ∑ side ∈ range L.sides, ∑ j1 ∈ range y.t.J1,
        ∑ j2 ∈ range y.t.J2, ∑ a ∈ range (y.t.blocks * 512), g side j1 j2 a (r side (y.t.number j1 j2 a)) =
        L.places y.t fun side j1 j2 a => g side j1 j2 a (r side (y.t.number j1 j2 a)) :=
      sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ c =>
        absent.chunk ok m (mem_range.1 a) (mem_range.1 b) (mem_range.1 c) _ (zero _ _ _)
    have a : L.wide y.t (r * r) = L.adds y.t (r * r) := cut (fun _ _ _ _ x => x * x) (by simp)
    have b : L.wide y.t r = L.adds y.t r := cut (fun _ _ _ _ x => x) (by simp)
    have one : ∑ card ∈ range L.half, ∑ lane ∈ range 32, onCard card * onLane lane * (y.onTotals * L.adds y.t r) =
        y.onTotals * L.adds y.t r := by simp only [← sum_mul, ← mul_sum, cards, lane, one_mul]
    have c : (L.places y.t fun side j1 j2 a => L.chunk coef ofL onCard y side j1 j2 * lanes onLane y.rest a * r side (y.t.number j1 j2 a)) +
        (L.places y.t fun side j1 j2 a => L.chunk coef ofL onCard y side j1 j2 * y.onChain * lanes onLane v a * r side (y.t.number j1 j2 a)) =
        coef * ofL * ∑ card ∈ range L.half, ∑ lane ∈ range 32, onCard card * onLane lane * L.places y.t fun side j1 j2 a =>
          y.onChunk (L.half * side + card) j1 j2 * y.w a lane * r side (y.t.number j1 j2 a) := by
      simp only [places, mul_sum, ← sum_add_distrib]
      simp only [sum_comm (s := range 32) (t := range L.sides), sum_comm (s := range L.half) (t := range L.sides)]
      refine sum_congr rfl fun s _ => ?_
      simp only [sum_comm (s := range 32) (t := range y.t.J1), sum_comm (s := range L.half) (t := range y.t.J1)]
      refine sum_congr rfl fun j1 _ => ?_
      simp only [sum_comm (s := range 32) (t := range y.t.J2), sum_comm (s := range L.half) (t := range y.t.J2)]
      refine sum_congr rfl fun j2 _ => ?_
      simp only [sum_comm (s := range 32) (t := range y.t.A), sum_comm (s := range L.half) (t := range y.t.A)]
      refine sum_congr rfl fun a ha => ?_
      simp only [chunk, lanes, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun card _ => ?_
      simp only [mul_sum, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun l hl => by rw [w a (mem_range.1 ha) l (mem_range.1 hl)]; ring
    have ih := ih each
    simp only [squares, linear, List.map_cons, List.sum_cons, mul_add, sum_add_distrib] at ih ⊢
    rw [dot_spread ok m, cut (fun s j1 j2 a x => _ * x) (by simp), claimed, a, b, one]
    linear_combination ih + c
include ok in
/-- The chain's weights at a point, from the sums V of v over each block. -/
theorem chain_at (each : ∀ y ∈ all, y.t ∈ L.tables) (high : ℕ → ℕ → F) (low : ℕ → F) :
    L.dot (L.chainWeights coef ofL onCard onLane v all) (fun side x => high side (x / 512) * low (x % 512)) =
      (all.map fun y => ∑ side ∈ range L.sides, ∑ j1 ∈ range y.t.J1, ∑ j2 ∈ range y.t.J2, ∑ b ∈ range y.t.blocks,
        L.chunk coef ofL onCard y side j1 j2 * y.onChain * high side (y.t.blockAt j1 j2 b) *
          ∑ a ∈ range 512, low a * lanes onLane v (512 * b + a)).sum := by
  rw [chainWeights, dot_sum]
  refine congrArg _ (List.map_congr_left fun y m => ?_)
  rw [dot_spread ok (each y m)]
  simp only [sum_pieces, ← number_block ok (each y m), mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [Nat.mul_add_div (by decide), Nat.mul_add_mod, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha, add_zero]; ring

/-! ## The numbers without a place -/
variable (L) in
def used : ℕ := (L.tables.map fun t => t.J1 * t.J2 * t.blocks).sum
def _root_.Readable.Direct.Slab.gaps (t : Slab) : List (ℕ × ℕ) :=
  (List.range (t.J1 * t.J2)).map fun c => (t.A % 512, t.blockAt (c / t.J2) (c % t.J2) (t.blocks - 1))
variable (L) in
/-- Blocks, each with its first number that has no place. -/
def gaps : List (ℕ × ℕ) :=
  (List.range (L.numbers / 512 - L.used)).map (fun b => (0, L.used + b)) ++ (L.tables.filter (·.A % 512 ≠ 0)).flatMap (·.gaps)
def gap (r : Row F) (side : ℕ) (g : ℕ × ℕ) (a : ℕ) : F := if g.1 ≤ a then r side (512 * g.2 + a) else 0
theorem span_sum : (L.tables.map (·.span)).sum = L.used * 512 := by rw [used, ← List.sum_map_mul_right]; rfl
include ok in
theorem absent_iff {r : Row F} : L.Absent r ↔ ∀ side < L.sides, ∀ g ∈ L.gaps, ∀ a < 512, gap r side g a = 0 := by
  have e := blocks_eq ok
  simp only [gaps, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, Slab.gaps, List.mem_range, List.mem_filter,
    gap, ite_eq_right_iff, decide_eq_true_eq]
  refine ⟨fun h s hs => ⟨fun b hb a ha _ => h.spare ok hs (by rw [span_sum]; omega) (by omega), fun t m c hc a ha low => ?_⟩,
    fun h => absent_of ok (fun s hs x hx low => ?_) fun s hs t m ne j1 h1 j2 h2 a ha low => ?_⟩
  · have := t.blocks_near; have := m.2
    rw [number_block ok m.1]
    exact h.behind ok m.1 hs (Nat.div_lt_of_lt_mul (mul_comm t.J1 _ ▸ hc)) (Nat.mod_lt _ (ok.each t m.1).2.2.2.2.2.1) (by omega) (by omega)
  · rw [span_sum] at low
    have := (h s hs).1 (x / 512 - L.used) (by omega) (x % 512) (by omega) (by omega)
    rwa [show 512 * (L.used + (x / 512 - L.used)) + x % 512 = x by omega] at this
  · have := (h s hs).2 t ⟨m, ne⟩ (t.J2 * j1 + j2) (by nlinarith) a ha low
    rwa [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2] at this
theorem sum_getD {α} (d : α) (l l' : List α) (f : ℕ → α → F) : ∑ k ∈ range (l ++ l').length, f k ((l ++ l').getD k d) =
    ∑ k ∈ range l.length, f k (l.getD k d) + ∑ k ∈ range l'.length, f (l.length + k) (l'.getD k d) := by
  rw [List.length_append, sum_range_add]
  congr 1 <;> refine sum_congr rfl fun k hk => ?_
  · rw [List.getD_append _ _ _ _ (mem_range.1 hk)]
  · rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
theorem sum_ragged (f : ℕ → ℕ × ℕ → F) : ∀ (ts : List Slab) (first), ∑ k ∈ range (ts.flatMap (·.gaps)).length,
    f (first + k) ((ts.flatMap (·.gaps)).getD k (512, 0)) = ((ts.zip (starts (ts.map fun t => t.J1 * t.J2) first)).map fun q =>
      ∑ j1 ∈ range q.1.J1, ∑ j2 ∈ range q.1.J2, f (q.2 + q.1.J2 * j1 + j2) (q.1.A % 512, q.1.blockAt j1 j2 (q.1.blocks - 1))).sum
  | [], _ => by simp
  | t :: ts, first => by
    have n : t.gaps.length = t.J1 * t.J2 := by simp [Slab.gaps]
    rw [List.flatMap_cons, sum_getD _ _ _ fun k => f (first + k), n, List.map_cons, starts_cons, List.zip_cons_cons, List.map_cons,
      List.sum_cons, ← sum_ragged f ts, sum_pieces]
    simp only [add_assoc]
    congr 1
    refine sum_congr rfl fun j1 h1 => sum_congr rfl fun j2 h2 => ?_
    rw [mem_range] at h1 h2
    have : t.J2 * j1 + j2 < t.J1 * t.J2 := by nlinarith
    simp [Slab.gaps, this, Nat.mul_add_div (show t.J2 > 0 by omega), Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2]
theorem sum_gaps (f : ℕ → ℕ × ℕ → F) : let spare := L.numbers / 512 - L.used; let ts := L.tables.filter (·.A % 512 ≠ 0)
    ∑ k ∈ range L.gaps.length, f k (L.gaps.getD k (512, 0)) = ∑ b ∈ range spare, f b (0, L.used + b) +
      ((ts.zip (starts (ts.map fun t => t.J1 * t.J2) spare)).map fun q => ∑ j1 ∈ range q.1.J1, ∑ j2 ∈ range q.1.J2,
        f (q.2 + q.1.J2 * j1 + j2) (q.1.A % 512, q.1.blockAt j1 j2 (q.1.blocks - 1))).sum := by
  intro spare ts
  rw [gaps, sum_getD, ← sum_ragged, List.length_map, List.length_range]
  congr 1
  exact sum_congr rfl fun b hb => by simp [show b < L.numbers / 512 - L.used from mem_range.1 hb]
theorem gaps_length : L.gaps.length = L.numbers / 512 - L.used + ((L.tables.filter (·.A % 512 ≠ 0)).map fun t => t.J1 * t.J2).sum := by
  simp [gaps, Slab.gaps, List.length_flatMap]
include ok in
/-- The words of block b from its place a on. -/
theorem sum_from {a} (ha : a < 512) (side b) (w : ℕ → F) : let run := 512 / L.cards
    ∑ h ∈ range (512 - a), ∑ card ∈ range (L.cards - a / run), ∑ i ∈ range run,
      (if a % run + h = run * card + i then 1 else 0) * w (a + h) * u [a / run + card, side, b, i] =
    ∑ x ∈ range 512, w x * gap (L.row u) side (a, b) x := by
  intro run
  have e : L.cards * run = 512 := run_eq ok
  have pos : 0 < run := Nat.pos_of_ne_zero fun h => by simp [h] at e
  rw [show range 512 = range (a + (512 - a)) by congr 1; omega, sum_range_add, sum_eq_zero (s := range a) fun x hx => by simp [gap, (mem_range.1 hx).not_ge],
    zero_add]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  have d := Nat.div_add_mod a run; have d' := Nat.div_add_mod (a % run + h) run
  have lt : a / run + (a % run + h) / run < L.cards := Nat.lt_of_mul_lt_mul_left (a := run) (by rw [mul_add, mul_comm run L.cards]; omega)
  rw [sum_eq_single_of_mem ((a % run + h) / run) (mem_range.2 (by omega)), sum_eq_single_of_mem ((a % run + h) % run) (mem_range.2 (Nat.mod_lt _ pos)),
    if_pos d'.symm, one_mul, gap, if_pos (by omega), ← row_at (u := u) (i := (a % run + h) % run) ok side b lt (Nat.mod_lt _ pos)]
  · congr 3; change run * _ + _ = _; rw [mul_add]; omega
  · intro i _ ne; rw [if_neg (by omega)]; simp
  · refine fun c _ ne => sum_eq_zero fun i hi => ?_
    rw [if_neg fun q => ne (by rw [q, Nat.mul_add_div pos, Nat.div_eq_of_lt (mem_range.1 hi), add_zero])]; simp
end Layout
end Readable.Direct
