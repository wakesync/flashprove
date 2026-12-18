-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperWalk.lean: the walk on integers: the state's words are the walk's, and its ages mark the buckets. -/
import KL.SuperPower
namespace KL.Super
open Finset Spec
abbrev Words.first : Words := ⟨-2 ^ 29, 0, 0, 0, 0⟩
theorem Words.next_is (s : Words) (f : ℤ) (k : Token) (p : 0 ≤ s.total ∧ s.total ≤ 14 * 2 ^ 34) : let n := s.next f k; let J := s.jump f k; let C := if J = 0 then s.total else s.total / 256
    0 ≤ J ∧ n.bucket = s.bucket + J ∧ (C ≤ n.total ∧ n.total ≤ 14 * 2 ^ 34 ∧ f ≤ (n.depth / 16 + k.lift) / 2 ^ 22) ∧ n.near = n.total / 2 ^ 17 - C / 2 ^ 17 ∧ n.far = n.total / 2 ^ 25 - C / 2 ^ 25 := by
  have := weighing_le (k.height - (s.depth - k.decay + 2 ^ 29 * s.jump f k) / 16); have j : s.jump f k = max _ (max _ _) := rfl
  exact ⟨by omega, rfl, by simp only [Words.next]; omega, rfl, rfl⟩
variable (f : ℤ) (k : ℕ → Token)
theorem walk_total (t) : let s := walk f k t; (0 ≤ s.total ∧ s.total ≤ 14 * 2 ^ 34) ∧ (0 ≤ s.near ∧ s.near ≤ 2 ^ 21 ∧ 0 ≤ s.far ∧ s.far ≤ 2 ^ 21) ∧ f ≤ (s.depth / 16 + (k t).lift) / 2 ^ 22 := by
  induction t with
  | zero => have := Words.first.next_is f (k 0) (by decide); simp only [walk, Words.first] at *; omega
  | succ t ih => have := (walk f k t).next_is f (k (t + 1)) ih.1; simp only [walk] at *; omega
theorem walk_step (t) : let s := walk f k; let J := (s t).jump f (k (t + 1)); let C := if J = 0 then (s t).total else (s t).total / 256
    0 ≤ J ∧ (s (t + 1)).bucket = (s t).bucket + J ∧ C ≤ (s (t + 1)).total ∧ (s (t + 1)).near = (s (t + 1)).total / 2 ^ 17 - C / 2 ^ 17 ∧ (s (t + 1)).far = (s (t + 1)).total / 2 ^ 25 - C / 2 ^ 25 :=
  have := (walk f k t).next_is f (k (t + 1)) (walk_total f k t).1; ⟨this.1, this.2.1, this.2.2.1.1, this.2.2.2⟩
theorem walk_mono {j t} (h : j ≤ t) : (walk f k j).bucket ≤ (walk f k t).bucket := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t _ ih => have := walk_step f k t; simp only at this; omega
/-- The weights that a token reads are steps of its total. -/
theorem walk_reads (t) : let s := walk f k
    ∑ j ∈ range (t + 1), (s t).reads (s j) ≤ (s t).total / 2 ^ 17 ∧ ∑ j ∈ range (t + 1), (if (s j).bucket = (s t).bucket then (s j).far else 0) ≤ (s t).total / 2 ^ 25 := by
  induction t with
  | zero => have := (Words.first.next_is f (k 0) (by decide)).2.2.2; simp only [walk, Words.first, Words.reads, sum_range_one, zero_add, if_true] at *; omega
  | succ t ih =>
    have p := (walk_total f k t).1
    have q := walk_step f k t
    have m (j) (hj : j ∈ range (t + 1)) := walk_mono f k (Nat.le_of_lt_succ (mem_range.1 hj))
    simp only [sum_range_succ _ (t + 1), Words.reads, if_true] at *
    generalize Words.jump .. = J at q
    rcases (by omega : J = 0 ∨ J = 1 ∨ 2 ≤ J) with c | c | c
    · rw [q.2.1, c, add_zero]; omega
    · rw [sum_congr rfl fun j hj => show _ = if (walk f k j).bucket = (walk f k t).bucket then (walk f k j).far else 0 by have := m j hj; omega,
        sum_eq_zero (s := range (t + 1)) (f := fun j => if _ = (walk f k (t + 1)).bucket then _ else 0) fun j hj => by have := m j hj; omega]; omega
    · rw [sum_eq_zero fun j hj => by have := m j hj; omega, sum_eq_zero fun j hj => by have := m j hj; omega]; omega
theorem reads_nonneg (t j) : 0 ≤ (walk f k t).reads (walk f k j) := by have := (walk_total f k j).2.1; unfold Words.reads; omega

/-- The numbers of a token's state. -/
structure St where
  (depth offset one two forced some both comingOne comingTwo keptTotal lostTotal keptAge movedAge lostAge keptLength lostLength : ℤ)
namespace St
variable (s : St) (m : ℕ)
def jump : ℤ := s.one + 2 * s.two + s.offset
def same : ℤ := 1 - s.comingOne - s.comingTwo
def total : ℤ := s.keptTotal + s.lostTotal - 2 ^ 36
def age : ℤ := s.keptAge + s.movedAge + s.lostAge
def length : ℤ := s.keptLength + s.lostLength
def Holds : Prop := (0 ≤ s.depth ∧ s.depth < 2 ^ 32 ∧ 0 ≤ s.offset ∧ s.offset < 16 ∧ 0 ≤ s.one ∧ 0 ≤ s.two ∧ s.one + s.two ≤ 1 ∧ (s.two = 1 ∨ s.offset = 0)) ∧
  ((0 ≤ s.forced ∧ s.forced ≤ 1 ∧ 0 ≤ s.some ∧ s.some ≤ 1 ∧ 0 ≤ s.both ∧ s.both ≤ 1) ∧ 0 ≤ s.comingOne ∧ 0 ≤ s.comingTwo ∧ s.comingOne + s.comingTwo ≤ 1) ∧
  (0 ≤ s.keptTotal ∧ s.keptTotal < 2 ^ 39 ∧ 0 ≤ s.lostTotal ∧ s.lostTotal < 2 ^ 39 ∧ 0 ≤ s.keptAge ∧ s.keptAge < 2 ^ (10 + m) ∧ 0 ≤ s.movedAge ∧ s.movedAge < 2 ^ (10 + m) ∧ 0 ≤ s.lostAge ∧ s.lostAge < 2 ^ (10 + m) ∧
    0 ≤ s.keptLength ∧ s.keptLength < 2 ^ (10 + m) ∧ 0 ≤ s.lostLength ∧ s.lostLength < 2 ^ (10 + m)) ∧
  (s.forced = 0 ∨ s.one + s.two = 1) ∧ (s.jump = s.forced ∨ s.both = 0) ∧ (s.same = 1 ∨ s.keptTotal + s.keptAge + s.keptLength = 0) ∧ (s.same = 0 ∨ s.lostTotal + s.lostLength = 0) ∧
    (s.comingOne = 1 ∨ s.movedAge = 0) ∧ (s.comingTwo = 1 ∨ s.lostAge = 0)
/-- Seven numbers side by side. -/
def beside (x0 x1 x2 x3 x4 x5 x6 : ℤ) : ℤ := x0 + 2 ^ 41 * x1 + 2 ^ (53 + m) * x2 + 2 ^ (65 + 2 * m) * x3 + 2 ^ (68 + 2 * m) * x4 + 2 ^ (70 + 2 * m) * x5 + 2 ^ (73 + 2 * m) * x6
def carry (cut : ℕ) : ℤ := s.keptTotal / 2 ^ cut - 2 ^ (36 - cut) * s.same + s.lostTotal / 2 ^ (cut + 8) - 2 ^ (28 - cut) * (1 - s.same)
/-- How many of the two ranges would bear a smaller jump. -/
def slack (depth f : ℤ) (k : Token) : ℤ := (if (k.height - depth / 16) / 2 ^ 22 < 10 then 1 else 0) + if f + 8 ≤ (depth / 16 + k.lift) / 2 ^ 22 then 1 else 0
def now (f : ℤ) (k : Token) : ℤ := beside m (s.total - weighing.value (k.height - s.depth / 16)) s.age s.length (s.one + 2 * s.two) s.forced (s.some + 2 * s.both - slack s.depth f k) (s.depth - 2 ^ 29 * s.jump + k.decay)
def before : ℤ := beside m (s.carry 0) (s.keptAge + s.same) (s.keptLength + s.movedAge + s.comingOne) (s.comingOne + 2 * s.comingTwo) (s.keptTotal / 2 ^ 38 + s.lostTotal / 2 ^ 38) 0 s.depth
/-- The weight's argument and the level are in range. -/
def Ranged (f : ℤ) (k : Token) : Prop := (k.height - s.depth / 16) / 2 ^ 22 < 18 ∧ f ≤ (s.depth / 16 + k.lift) / 2 ^ 22 ∧ 0 ≤ k.decay ∧ k.decay ≤ 2 ^ 32
def Is (w : Words) : Prop := s.depth = w.depth ∧ s.total = w.total
variable {s f m} {k : Token}
theorem room_le (hm : m ≤ 3) : (2 : ℤ) ^ (10 + m) ≤ 8192 := by interval_cases m <;> decide
theorem apart {x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 : ℤ} (hm : m ≤ 3) (z : prime ∣ beside m x0 x1 x2 x3 x4 x5 x6 - beside m y0 y1 y2 y3 y4 y5 y6) (h0 : |x0 - y0| < 2 ^ 41) (h1 : |x1 - y1| < 4 * 2 ^ (10 + m)) (h2 : |x2 - y2| < 4 * 2 ^ (10 + m))
    (h3 : |x3 - y3| < 8) (h4 : |x4 - y4| < 4) (h5 : |x5 - y5| < 8) (h6 : |x6 - y6| < 2 ^ 46) : x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 := by
  interval_cases m <;> simp only [beside, abs_lt, Nat.reduceMul, Nat.reduceAdd] at * <;> have := zero_of_le z (by omega) (by omega) <;> omega
theorem next {w : Words} (h : s.Holds m) (r : s.Ranged f k) (c1 : s.total = weighing.value (k.height - s.depth / 16) + if s.jump = 0 then w.total else w.total / 256) (c2 : s.forced = (w.total + 2 ^ 36) / 2 ^ 38)
    (c3 : s.some + 2 * s.both = slack s.depth f k) (c4 : s.depth = w.depth - k.decay + 2 ^ 29 * s.jump) : s.Is (w.next f k) ∧ s.jump = w.jump f k := by
  have j : s.jump = w.jump f k := by
    have p : s.forced ≤ s.jump ∧ (s.jump = s.forced ∨ slack s.depth f k < 2) := by unfold Holds jump at *; omega
    clear h c1 c3; simp only [Words.jump, Ranged, slack] at *; omega
  exact ⟨by simp only [Is, Words.next, ← j, ← c4, c1, add_comm, and_self], j⟩
theorem opens (hm : m ≤ 3) (h : s.Holds m) (r : s.Ranged f k) (z : prime ∣ s.now m f k - beside m 0 0 0 2 0 0 (-2 ^ 29)) : s.Is (Words.first.next f k) ∧ s.age = 0 ∧ s.length = 0 := by
  have g := h; have d := r.2.2; have v := weighing_le (k.height - s.depth / 16); unfold Holds at g
  obtain ⟨u0, u1, u2, u3, u4, u5, u6⟩ := apart hm z (by rw [abs_lt]; unfold total; omega) (by rw [abs_lt]; unfold age; omega) (by rw [abs_lt]; unfold length; omega) (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    (by rw [abs_lt]; unfold slack; omega) (by rw [abs_lt]; unfold jump; omega)
  exact ⟨(next h r (by simp only [ite_self, Int.zero_ediv]; omega) (by simp only; omega) (by omega) (by simp only; omega)).1, u1, u2⟩
theorem carries {q : St} {T j : ℤ} (g : q.Holds m) (i : q.total = T) (h : j = 0 ↔ q.same = 1) : let C := if j = 0 then T else T / 256
    q.carry 0 = C ∧ q.carry 17 = C / 2 ^ 17 ∧ q.carry 25 = C / 2 ^ 25 ∧ q.keptTotal / 2 ^ 38 + q.lostTotal / 2 ^ 38 = (T + 2 ^ 36) / 2 ^ 38 := by
  obtain ⟨-, ⟨-, g3, g4, g5⟩, ⟨a, -, b, -, c, -, -, -, -, -, d, -, e, -⟩, -, -, g7, g8, -⟩ := g
  subst i
  rcases (show q.same = 0 ∨ q.same = 1 by unfold same; omega) with z | z
  · simp only [carry, total, z, if_neg (show ¬ j = 0 by omega), show q.keptTotal = 0 by omega]; omega
  · simp only [carry, total, z, if_pos (h.2 z), show q.lostTotal = 0 by omega]; omega
theorem follows (hm : m ≤ 3) {q : St} {w : Words} (h : s.Holds m) (g : q.Holds m) (r : s.Ranged f k) (i : q.Is w) (z : prime ∣ s.now m f k - q.before m) :
    let C := if w.jump f k = 0 then w.total else w.total / 256
    s.Is (w.next f k) ∧ (q.carry 17 = C / 2 ^ 17 ∧ q.carry 25 = C / 2 ^ 25) ∧
      (s.age = if w.jump f k = 0 then q.age + 1 else 0) ∧ s.length = if w.jump f k = 0 then q.length else if w.jump f k = 1 then q.age + 1 else 0 := by
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8⟩, ⟨f9, -⟩, ⟨a1, a2, a3, a4, f10⟩, -⟩ := id h
  obtain ⟨⟨g1, g2, -⟩, ⟨-, g3, g4, g5⟩, ⟨b1, b2, b3, b4, g6⟩, -, -, g7, g8, g9, g10⟩ := id g
  have hd := r.2.2; obtain ⟨v, v', -⟩ := weighing_le (k.height - s.depth / 16)
  obtain ⟨u0, u1, u2, u3, u4, u5, u6⟩ := apart hm z (by clear * - a1 a2 a3 a4 b1 b2 b3 b4 v v' g3 g4 g5; rw [abs_lt]; simp only [total, carry, same]; omega) (by clear * - f10 g6 g3 g4 g5; rw [abs_lt]; unfold age same; omega)
    (by clear * - f10 g6 g3 g4 g5; rw [abs_lt]; unfold length; omega) (by clear * - f5 f6 f7 g3 g4 g5; rw [abs_lt]; omega) (by clear * - f9 b1 b2 b3 b4; rw [abs_lt]; omega) (by clear * - f9; rw [abs_lt]; unfold slack; omega)
    (by clear * - f1 f2 f3 f4 f5 f6 f7 g1 g2 hd; rw [abs_lt]; unfold jump; omega)
  have j : (s.jump = 0 ↔ q.same = 1) ∧ (s.jump = 1 ↔ q.comingOne = 1) ∧ (q.same = 0 ∨ q.same = 1) ∧ (q.same = 1 → q.comingOne = 0 ∧ q.comingTwo = 0) := by clear * - f3 f5 f6 f7 f8 g3 g4 g5 u3; unfold jump same; omega
  have c := carries g i.2 j.1
  have := next (w := w) h r (by rw [← c.1, ← u0]; ring) (u4.trans c.2.2.2) (sub_eq_zero.1 u5) (by rw [← i.1, ← u6]; ring)
  rw [← this.2]
  refine ⟨this.1, ⟨c.2.1, c.2.2.1⟩, ?_⟩
  clear * - u1 u2 j g3 g4 g5 g6 g7 g8 g9 g10 b1 b3
  rw [u1, u2, show q.age = q.keptAge + q.movedAge + q.lostAge from rfl, show q.length = q.keptLength + q.lostLength from rfl]; unfold same at *; omega
end St
/-- **The recurrence is forced**, and the ages say which keys lie in a token's bucket and in the one before. Nothing is asked of the jump that the last state expects. -/
theorem recurrence {m} (hm : m ≤ 3) {S : ℕ → St} {n} (h : ∀ t < n, (S t).Holds m ∧ (S t).Ranged f (k t) ∧ prime ∣ (S t).now m f (k t) - if t = 0 then St.beside m 0 0 0 2 0 0 (-2 ^ 29) else (S (t - 1)).before m) : ∀ t < n, let s := walk f k
    ((S t).Is (s t) ∧ (s t).near = (s t).total / 2 ^ 17 - (if t = 0 then 0 else (S (t - 1)).carry 17) ∧ (s t).far = (s t).total / 2 ^ 25 - if t = 0 then 0 else (S (t - 1)).carry 25) ∧
    (S t).age + (S t).length ≤ t ∧ ∀ j ≤ t, ((s j).bucket = (s t).bucket ↔ t - (S t).age ≤ j) ∧ ((s j).bucket + 1 = (s t).bucket ↔ t - (S t).age - (S t).length ≤ j ∧ j < t - (S t).age) := by
  intro t ht
  induction t with
  | zero =>
    obtain ⟨a, b, d⟩ := h 0 ht
    rw [if_pos rfl] at d
    have := St.opens hm a b d
    have q := Words.first.next_is f (k 0) (by decide)
    simp only [Int.zero_ediv, ite_self] at q
    simp only [walk, if_true]
    exact ⟨⟨this.1, q.2.2.2⟩, by omega, fun j hj => by obtain rfl := Nat.le_zero.1 hj; simp [walk, this.2.1, this.2.2]⟩
  | succ t ih =>
    obtain ⟨a, b, d⟩ := h _ ht
    obtain ⟨i1, i3, i4⟩ := ih (by omega)
    have g := (h t (by omega)).1
    rw [if_neg t.succ_ne_zero, Nat.add_sub_cancel] at d
    have := St.follows hm a g b i1.1 d
    have q := walk_step f k t
    have l : 0 ≤ (S t).age ∧ 0 ≤ (S t).length := by unfold St.Holds St.age St.length at *; omega
    simp only [← walk.eq_2] at q i4 this
    refine ⟨⟨this.1, by rw [if_neg t.succ_ne_zero, if_neg t.succ_ne_zero, Nat.add_sub_cancel, this.2.1.1, this.2.1.2]; exact q.2.2.2⟩, by omega, fun j hj => ?_⟩
    obtain ⟨-, -, u, v⟩ := this; obtain ⟨q1, q2, -⟩ := q
    clear * - u v q1 q2 i3 i4 l hj
    rcases hj.lt_or_eq with hj | rfl; swap; · omega
    have := i4 j (by omega); have := walk_mono f k (show j ≤ t by omega); rw [q2]; omega
end KL.Super
