-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaWalk.lean: the walk up to 2^17 rows, with a depth of 33 bits and smaller weights. After SuperWalk and SuperFillWalk. -/
import KL.SuperFillWalk
import KL.ReachMambaF
namespace KL.Super
open Finset Spec
theorem Lower.more_le (L : Lower) {S M : ℤ} (a : ℤ) (h : L.means.length = 4 ∧ 0 ≤ M ∧ (∀ j < 2 ^ L.plain.coarse, 0 ≤ L.short j ∧ L.short j ≤ S) ∧ ∀ j < 4, 0 ≤ L.means.getD j 0 ∧ L.means.getD j 0 ≤ M := by decide +kernel) :
    0 ≤ L.more a ∧ L.more a ≤ 8 * S + M ∧ (L.low ≤ a / 2 ^ 22 ∨ a / 2 ^ 22 < L.low - 8 → L.more a = 0) := by
  have c := two_pow_pos L.plain.coarse
  have s := h.2.2.1 (a / 2 ^ (22 - L.plain.coarse) % 2 ^ L.plain.coarse).toNat (by have := Int.emod_lt_of_pos (a / 2 ^ (22 - L.plain.coarse)) c; have := Int.emod_nonneg (a / 2 ^ (22 - L.plain.coarse)) c.ne'; zify; omega)
  simp only [more]; generalize L.short _ = x at *; generalize ho : a / 2 ^ 22 - (L.low - 8) = o
  have m : 0 ≤ L.mean o ∧ L.mean o ≤ M ∧ (o < 0 ∨ 4 ≤ o → L.mean o = 0) := by
    unfold mean; split_ifs; swap; · omega
    by_cases q : o.toNat < 4; exacts [by have := h.2.2.2 _ q; omega, by rw [List.getD_eq_default _ _ (by omega)]; omega]
  unfold factor; split_ifs with q; swap; · omega
  obtain ⟨q, q'⟩ := q; clear h; interval_cases o <;> simp <;> omega
theorem fading_le (a) : 0 ≤ fading.value a ∧ fading.value a ≤ 2 ^ 32 := by
  have := decaying_le a; have := fading.more_le (S := 64) (M := 23) a; unfold Lower.value; rw [show fading.plain = decaying from rfl]; omega
theorem weighing_least (a : ℤ) (l : a / 2 ^ 22 < 0) : weighing.value a ≤ 2 ^ 5 * 4089 :=
  (weighing.value_le a _ 6 (weighing.within_le a 0 4089) fun j h c => l.trans_le ((show ∀ j ≤ 24, 6 < j → 0 ≤ weighing.octaves.start j by decide +kernel) j h c)).2
theorem weighing_none (a : ℤ) (l : a / 2 ^ 22 < -6) : weighing.value a = 0 := by
  have := weighing.value_le a _ 0 (weighing.within_le a 0 4089) fun j h c => l.trans_le ((show ∀ j ≤ 24, 0 < j → -6 ≤ weighing.octaves.start j by decide +kernel) j h c); omega
namespace Low
theorem weight_le (a) : 0 ≤ lighter.value a ∧ lighter.value a ≤ 2 ^ 23 * 4089 ∧ (a / 2 ^ 22 < 10 → lighter.value a ≤ 2 ^ 15 * 4089) ∧ (a / 2 ^ 22 < 0 → lighter.value a ≤ 2 ^ 5 * 4089) := by
  have := weighing_le a; have := weighing_least a; have := weighing_none a; have := lighter.more_le (S := 256) (M := 92) a
  unfold Lower.value; rw [show lighter.plain = weighing from rfl]; rw [show lighter.low = -6 from rfl] at this; omega
theorem next_is (s : Words) (f : ℤ) (k : Token) (p : 0 ≤ s.total ∧ s.total ≤ 14 * 2 ^ 34) : let n := next s f k; let J := s.jump f k; let C := if J = 0 then s.total else s.total / 256
    0 ≤ J ∧ n.bucket = s.bucket + J ∧ (C ≤ n.total ∧ n.total ≤ 14 * 2 ^ 34 ∧ f ≤ (n.depth / 16 + k.lift) / 2 ^ 22) ∧ n.near = n.total / 2 ^ 13 - C / 2 ^ 13 ∧ n.far = n.total / 2 ^ 21 - C / 2 ^ 21 := by
  have := weight_le (k.height - (s.depth - k.decay + 2 ^ 29 * s.jump f k) / 16); have j : s.jump f k = max _ (max _ _) := rfl
  exact ⟨by omega, rfl, by simp only [next]; omega, rfl, rfl⟩
variable (f : ℤ) (k : ℕ → Token)
theorem walk_total (t) : let s := walk f k t; (0 ≤ s.total ∧ s.total ≤ 14 * 2 ^ 34) ∧ (0 ≤ s.near ∧ s.near ≤ 2 ^ 25 ∧ 0 ≤ s.far ∧ s.far ≤ 2 ^ 25) ∧ f ≤ (s.depth / 16 + (k t).lift) / 2 ^ 22 := by
  induction t with
  | zero => have := next_is .first f (k 0) (by decide); simp only [walk, Words.first] at *; omega
  | succ t ih => have := next_is (walk f k t) f (k (t + 1)) ih.1; simp only [walk] at *; omega
theorem walk_step (t) : let s := walk f k; let J := (s t).jump f (k (t + 1)); let C := if J = 0 then (s t).total else (s t).total / 256
    0 ≤ J ∧ (s (t + 1)).bucket = (s t).bucket + J ∧ C ≤ (s (t + 1)).total ∧ (s (t + 1)).near = (s (t + 1)).total / 2 ^ 13 - C / 2 ^ 13 ∧ (s (t + 1)).far = (s (t + 1)).total / 2 ^ 21 - C / 2 ^ 21 :=
  have := next_is (walk f k t) f (k (t + 1)) (walk_total f k t).1; ⟨this.1, this.2.1, this.2.2.1.1, this.2.2.2⟩
theorem walk_mono {j t} (h : j ≤ t) : (walk f k j).bucket ≤ (walk f k t).bucket := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t _ ih => have := walk_step f k t; simp only at this; omega
theorem carried_is (t) : let s := walk f k; (0 ≤ carried s t ∧ carried s t ≤ (s t).total) ∧ step s 13 t = (s t).near ∧ step s 21 t = (s t).far := by
  cases t with
  | zero => have := next_is .first f (k 0) (by decide); simp only [walk, Words.first, step, carried] at *; omega
  | succ t => have := walk_step f k t; have := (walk_total f k t).1; simp only [step, carried] at *; omega
theorem step_le (t) : let s := step (walk f k); (0 ≤ s 13 t ∧ s 13 t ≤ 2 ^ 25) ∧ 0 ≤ s 21 t ∧ s 21 t ≤ 2 ^ 25 := by
  have := (carried_is f k t).1; have := (walk_total f k t).1; simp only [step]; omega
theorem reads_nonneg (t j) : 0 ≤ reads (walk f k) t j := by have := step_le f k j; unfold reads; omega
/-- The weights that a token reads are steps of its total. -/
theorem walk_reads (t) : let s := walk f k
    ∑ j ∈ range (t + 1), reads s t j ≤ (s t).total / 2 ^ 13 ∧ ∑ j ∈ range (t + 1), (if (s j).bucket = (s t).bucket then step s 21 j else 0) ≤ (s t).total / 2 ^ 21 := by
  induction t with
  | zero => simp [reads, step, carried]
  | succ t ih =>
    have p := (walk_total f k t).1
    have m (j) (hj : j ∈ range (t + 1)) := walk_mono f k (Nat.le_of_lt_succ (mem_range.1 hj))
    have q := walk_mono f k (Nat.le_add_right t 1)
    have own : reads (walk f k) (t + 1) (t + 1) = _ := if_pos rfl
    simp only [sum_range_succ _ (t + 1), own, if_true, step.eq_1 _ _ (t + 1), carried] at ih q ⊢
    clear own; generalize walk f k = s at *
    rcases q.eq_or_lt with c | c
    · rw [show ∑ j ∈ range (t + 1), reads s (t + 1) j = ∑ j ∈ range (t + 1), reads s t j from sum_congr rfl fun j _ => by unfold reads; omega, ← c, if_pos rfl]; omega
    rw [show ∑ j ∈ range (t + 1), (if (s j).bucket = (s (t + 1)).bucket then step s 21 j else 0) = 0 from sum_eq_zero fun j hj => if_neg (by have := m j hj; omega), if_neg c.ne']
    by_cases c' : (s t).bucket + 1 = (s (t + 1)).bucket; swap
    · rw [sum_eq_zero fun j hj => by have := m j hj; unfold reads; omega]; omega
    · rw [sum_congr rfl fun j hj => show reads s (t + 1) j = if (s j).bucket = (s t).bucket then step s 21 j else 0 by have := m j hj; unfold reads; omega]; omega

def prior : ℕ → Words | 0 => .first | t + 1 => walk f k t
def jumpAt (t : ℕ) : ℤ := (prior f k t).jump f (k t)
theorem walk_eq (t) : walk f k t = next (prior f k t) f (k t) := by cases t <;> rfl
/-- The age in the bucket, and the length of the bucket before. -/
def ages : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | t + 1 => let J := jumpAt f k (t + 1); if J = 0 then ((ages t).1 + 1, (ages t).2) else (0, if J = 1 then (ages t).1 + 1 else 0)
theorem ages_le (t) : 0 ≤ (ages f k t).1 ∧ 0 ≤ (ages f k t).2 ∧ (ages f k t).1 + (ages f k t).2 ≤ t := by
  induction t with
  | zero => simp [ages]
  | succ t ih => simp only [ages]; split_ifs <;> dsimp only <;> omega
def honestWords (t : ℕ) : St := let w := walk f k t; let J := jumpAt f k t; let c := jumpAt f k (t + 1); let a := ages f k t; let slack := St.slack w.depth f (k t)
  ⟨w.depth, if 2 ≤ J then J - 2 else 0, if J = 1 then 1 else 0, if 2 ≤ J then 1 else 0, ((prior f k t).total + 2 ^ 36) / 2 ^ 38, slack % 2, slack / 2, if c = 1 then 1 else 0, if 2 ≤ c then 1 else 0,
    if c = 0 then w.total + 2 ^ 36 else 0, if c = 0 then 0 else w.total + 2 ^ 36, if c = 0 then a.1 else 0, if c = 1 then a.1 else 0, if 2 ≤ c then a.1 else 0, if c = 0 then a.2 else 0, if c = 0 then 0 else a.2⟩
end Low
open Low (weight_le)
namespace St
variable {s q : St} {m : ℕ} {f : ℤ} {k : Token} {w : Words}
def low (s : St) (m : ℕ) (f : ℤ) (k : Token) : ℤ := beside m (s.total - lighter.value (k.height - s.depth / 16)) s.age s.length (s.one + 2 * s.two) s.forced (s.some + 2 * s.both - slack s.depth f k) (s.depth - 2 ^ 29 * s.jump + k.decay)
def Keeps (s : St) (m : ℕ) : Prop := (0 ≤ s.depth ∧ s.depth < 2 ^ 33) ∧ Holds { s with depth := 0 } m
theorem far_le (hm : m ≤ 7) : (2 : ℤ) ^ (10 + m) ≤ 2 ^ 17 := by interval_cases m <;> decide
theorem far_apart {x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 : ℤ} (hm : m ≤ 7) (z : prime ∣ beside m x0 x1 x2 x3 x4 x5 x6 - beside m y0 y1 y2 y3 y4 y5 y6) (h0 : |x0 - y0| < 2 ^ 41) (h1 : |x1 - y1| < 4 * 2 ^ (10 + m)) (h2 : |x2 - y2| < 4 * 2 ^ (10 + m))
    (h3 : |x3 - y3| < 8) (h4 : |x4 - y4| < 4) (h5 : |x5 - y5| < 8) (h6 : |x6 - y6| < 2 ^ 36) : x0 = y0 ∧ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 ∧ x4 = y4 ∧ x5 = y5 ∧ x6 = y6 := by
  interval_cases m <;> simp only [beside, abs_lt, Nat.reduceMul, Nat.reduceAdd] at * <;> have := zero_of_le z (by omega) (by omega) <;> omega
theorem far_next (h : s.Keeps m) (r : s.Ranged f k) (c1 : s.total = lighter.value (k.height - s.depth / 16) + if s.jump = 0 then w.total else w.total / 256) (c2 : s.forced = (w.total + 2 ^ 36) / 2 ^ 38)
    (c3 : s.some + 2 * s.both = slack s.depth f k) (c4 : s.depth = w.depth - k.decay + 2 ^ 29 * s.jump) : s.Is (Low.next w f k) ∧ s.jump = w.jump f k := by
  have j : s.jump = w.jump f k := by
    have p : s.forced ≤ s.jump ∧ (s.jump = s.forced ∨ slack s.depth f k < 2) := by simp only [Keeps, Holds, jump] at *; omega
    clear h c1 c3; simp only [Words.jump, Ranged, slack] at *; omega
  exact ⟨by simp only [Is, Low.next, ← j, ← c4, c1, add_comm, and_self], j⟩
theorem far_opens (hm : m ≤ 7) (h : s.Keeps m) (r : s.Ranged f k) (z : prime ∣ s.low m f k - beside m 0 0 0 2 0 0 (-2 ^ 29)) : s.Is (Low.next .first f k) ∧ s.age = 0 ∧ s.length = 0 := by
  have g := h; have d := r.2.2; have v := weight_le (k.height - s.depth / 16); simp only [Keeps, Holds] at g
  obtain ⟨u0, u1, u2, u3, u4, u5, u6⟩ := far_apart hm z (by rw [abs_lt]; unfold total; omega) (by rw [abs_lt]; unfold age; omega) (by rw [abs_lt]; unfold length; omega) (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    (by rw [abs_lt]; unfold slack; omega) (by rw [abs_lt]; unfold jump; omega)
  exact ⟨(far_next h r (by simp only [ite_self, Int.zero_ediv]; omega) (by simp only; omega) (by omega) (by simp only; omega)).1, u1, u2⟩
theorem far_follows (hm : m ≤ 7) (h : s.Keeps m) (g : q.Keeps m) (r : s.Ranged f k) (i : q.Is w) (z : prime ∣ s.low m f k - q.before m) :
    let C := if w.jump f k = 0 then w.total else w.total / 256
    s.Is (Low.next w f k) ∧ (q.carry 0 = C ∧ s.jump = w.jump f k) ∧
      (s.age = if w.jump f k = 0 then q.age + 1 else 0) ∧ s.length = if w.jump f k = 0 then q.length else if w.jump f k = 1 then q.age + 1 else 0 := by
  obtain ⟨⟨f1, f2⟩, ⟨-, -, f3, f4, f5, f6, f7, f8⟩, ⟨f9, -⟩, ⟨a1, a2, a3, a4, f10⟩, -⟩ := id h
  obtain ⟨⟨g1, g2⟩, -, ⟨-, g3, g4, g5⟩, ⟨b1, b2, b3, b4, g6⟩, -, -, g7, g8, g9, g10⟩ := id g
  simp only [same] at f3 f4 f5 f6 f7 f8 f9 a1 a2 a3 a4 f10 g3 g4 g5 b1 b2 b3 b4 g6 g7 g8 g9 g10
  have hd := r.2.2; obtain ⟨v, v', -⟩ := weight_le (k.height - s.depth / 16)
  obtain ⟨u0, u1, u2, u3, u4, u5, u6⟩ := far_apart hm z (by clear * - a1 a2 a3 a4 b1 b2 b3 b4 v v' g3 g4 g5; rw [abs_lt]; simp only [total, carry, same]; omega) (by clear * - f10 g6 g3 g4 g5; rw [abs_lt]; unfold age same; omega)
    (by clear * - f10 g6 g3 g4 g5; rw [abs_lt]; unfold length; omega) (by clear * - f5 f6 f7 g3 g4 g5; rw [abs_lt]; omega) (by clear * - f9 b1 b2 b3 b4; rw [abs_lt]; omega) (by clear * - f9; rw [abs_lt]; unfold slack; omega)
    (by clear * - f1 f2 f3 f4 f5 f6 f7 g1 g2 hd; rw [abs_lt]; unfold jump; omega)
  have j : (s.jump = 0 ↔ q.same = 1) ∧ (s.jump = 1 ↔ q.comingOne = 1) ∧ (q.same = 0 ∨ q.same = 1) ∧ (q.same = 1 → q.comingOne = 0 ∧ q.comingTwo = 0) := by clear * - f3 f5 f6 f7 f8 g3 g4 g5 u3; unfold jump same; omega
  have c : q.carry 0 = _ ∧ q.carry 17 = _ ∧ q.carry 25 = _ ∧ q.keptTotal / 2 ^ 38 + q.lostTotal / 2 ^ 38 = _ := carries (q := { q with depth := 0 }) g.2 i.2 j.1
  have := far_next (w := w) h r (by rw [← c.1, ← u0]; ring) (u4.trans c.2.2.2) (sub_eq_zero.1 u5) (by rw [← i.1, ← u6]; ring)
  rw [← this.2]
  refine ⟨this.1, ⟨c.1, rfl⟩, ?_⟩
  clear * - u1 u2 j g3 g4 g5 g6 g7 g8 g9 g10 b1 b3
  rw [u1, u2, show q.age = q.keptAge + q.movedAge + q.lostAge from rfl, show q.length = q.keptLength + q.lostLength from rfl]; unfold same at *; omega
theorem cuts (g : q.Keeps m) {c} (hc : c ∈ [13, 21]) : q.carry c = q.carry 0 / 2 ^ c ∧ q.keptTotal / 2 ^ c + q.lostTotal / 2 ^ c - 2 ^ (36 - c) = q.total / 2 ^ c := by
  have : q.same = 0 ∧ q.keptTotal = 0 ∨ q.same = 1 ∧ q.lostTotal = 0 := by simp only [Keeps, Holds, same] at g ⊢; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rcases this with z | z <;> simp only [carry, total, z.1, z.2] <;> omega
end St
namespace Low
variable {f : ℤ} {k : ℕ → Token}
/-- **The recurrence is forced.** -/
theorem far_recurrence {m} (hm : m ≤ 7) {S : ℕ → St} {n} (h : ∀ t < n, (S t).Keeps m ∧ (S t).Ranged f (k t) ∧ prime ∣ (S t).low m f (k t) - if t = 0 then St.beside m 0 0 0 2 0 0 (-2 ^ 29) else (S (t - 1)).before m) : ∀ t < n, let s := walk f k
    ((S t).Is (s t) ∧ carried s t = (if t = 0 then 0 else (S (t - 1)).carry 0) ∧ (t ≠ 0 → (s t).bucket = (s (t - 1)).bucket + (S t).jump)) ∧
    (S t).age + (S t).length ≤ t ∧ ∀ j ≤ t, ((s j).bucket = (s t).bucket ↔ t - (S t).age ≤ j) ∧ ((s j).bucket + 1 = (s t).bucket ↔ t - (S t).age - (S t).length ≤ j ∧ j < t - (S t).age) := by
  intro t ht
  induction t with
  | zero =>
    obtain ⟨a, b, d⟩ := h 0 ht
    rw [if_pos rfl] at d
    have := St.far_opens hm a b d
    exact ⟨⟨this.1, rfl, (absurd rfl ·)⟩, by omega, fun j hj => by obtain rfl := Nat.le_zero.1 hj; simp [walk, this.2.1, this.2.2]⟩
  | succ t ih =>
    obtain ⟨a, b, d⟩ := h _ ht
    obtain ⟨i1, i3, i4⟩ := ih (by omega)
    have g := (h t (by omega)).1
    rw [if_neg t.succ_ne_zero, Nat.add_sub_cancel] at d
    have := St.far_follows hm a g b i1.1 d
    have q := walk_step f k t
    have l : 0 ≤ (S t).age ∧ 0 ≤ (S t).length := by simp only [St.Keeps, St.Holds, St.age, St.length] at g ⊢; omega
    simp only [← walk.eq_2] at q i4 this
    refine ⟨⟨this.1, by rw [if_neg t.succ_ne_zero, Nat.add_sub_cancel, this.2.1.1, carried, q.2.1]; simp only [add_eq_left], fun _ => this.2.1.2 ▸ q.2.1⟩, by omega, fun j hj => ?_⟩
    obtain ⟨-, -, u, v⟩ := this; obtain ⟨q1, q2, -⟩ := q
    clear * - u v q1 q2 i3 i4 l hj
    rcases hj.lt_or_eq with hj | rfl; swap; · omega
    have := i4 j (by omega); have := walk_mono f k (show j ≤ t by omega); rw [q2]; omega
variable (hf : 0 ≤ f ∧ f ≤ 9) (hk : ∀ t, (k t).Fits)
include hf hk
theorem far_within {t} (ht : t < 2 ^ 17) : let w := walk f k t; let J := jumpAt f k t
    (0 ≤ w.depth ∧ w.depth < 72 * 2 ^ 26 ∧ (64 * 2 ^ 26 ≤ w.depth → w.total ≤ 2 ^ 17 * (t + 1) + 2 ^ 30)) ∧ (0 ≤ J ∧ J < 18 ∧ ((prior f k t).depth < 0 → 2 ≤ J)) ∧ ((k t).height - w.depth / 16) / 2 ^ 22 < 18 ∧
      ((prior f k t).total + 2 ^ 36) / 2 ^ 38 ≤ J ∧ (J = ((prior f k t).total + 2 ^ 36) / 2 ^ 38 ∨ St.slack w.depth f (k t) < 2) := by
  have step (t : ℕ) (p : Words) (h : p = .first ∨ (0 ≤ p.total ∧ p.total ≤ 14 * 2 ^ 34) ∧ 0 ≤ p.depth ∧ p.depth < 72 * 2 ^ 26 ∧ (64 * 2 ^ 26 ≤ p.depth → p.total ≤ 2 ^ 17 * t + 2 ^ 30)) (ht : t < 2 ^ 17) :
      let w := next p f (k t); let J := p.jump f (k t)
      (0 ≤ w.depth ∧ w.depth < 72 * 2 ^ 26 ∧ (64 * 2 ^ 26 ≤ w.depth → w.total ≤ 2 ^ 17 * (t + 1) + 2 ^ 30)) ∧ (0 ≤ J ∧ J < 18 ∧ (p.depth < 0 → 2 ≤ J)) ∧ ((k t).height - w.depth / 16) / 2 ^ 22 < 18 ∧
        (p.total + 2 ^ 36) / 2 ^ 38 ≤ J ∧ (J = (p.total + 2 ^ 36) / 2 ^ 38 ∨ St.slack w.depth f (k t) < 2) := by
    have a := hk t; have c := (weight_le ((k t).height - (p.depth - (k t).decay + 2 ^ 29 * p.jump f (k t)) / 16)).2.2.2
    have j : p.jump f (k t) = max _ (max _ _) := rfl
    simp only [next, Token.Fits] at a ⊢
    generalize p.jump f (k t) = J at *; generalize lighter.value _ = v at *
    rcases h with rfl | h <;> simp only [St.slack] at * <;> exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
  induction t with
  | zero => exact step 0 _ (.inl rfl) ht
  | succ t ih => exact step (t + 1) (walk f k t) (.inr ⟨(walk_total f k t).1, (ih (by omega)).1⟩) ht
theorem far_words {t m : ℕ} (ht : t < 2 ^ 17) (hm : (t : ℤ) < 2 ^ (10 + m)) : let x := honestWords f k t
    x.Keeps m ∧ x.low m f (k t) = (if t = 0 then St.beside m 0 0 0 2 0 0 (-2 ^ 29) else (honestWords f k (t - 1)).before m) ∧
      x.depth - 2 ^ 29 * x.jump + (k t).decay = if t = 0 then -2 ^ 29 else (honestWords f k (t - 1)).depth := by
  have q := far_within hf hk ht; have a := ages_le f k t; have b := (walk_total f k t).1
  have c : 0 ≤ jumpAt f k (t + 1) := (walk_step f k t).1
  have p : 0 ≤ (prior f k t).total ∧ (prior f k t).total ≤ 14 * 2 ^ 34 := by cases t; exacts [by simp [prior], (walk_total ..).1]
  have n : (walk f k t).depth = (prior f k t).depth - (k t).decay + 2 ^ 29 * jumpAt f k t ∧ (walk f k t).total =
      (if jumpAt f k t = 0 then (prior f k t).total else (prior f k t).total / 256) + lighter.value ((k t).height - (walk f k t).depth / 16) := by
    rw [walk_eq]; exact ⟨rfl, rfl⟩
  have s : 0 ≤ St.slack (walk f k t).depth f (k t) ∧ St.slack (walk f k t).depth f (k t) ≤ 2 := by unfold St.slack; omega
  refine ⟨?_, ?_⟩
  · simp only [St.Keeps, St.Holds, St.jump, St.same, honestWords] at q ⊢
    clear n; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  cases t with
  | zero =>
    have j := q.2.1.2.2 (by simp [prior]); clear q a b
    simp only [St.low, if_true]; refine ⟨?_, ?_⟩ <;> [congr 1; skip] <;> simp only [St.total, St.age, St.length, St.jump, honestWords, ages, prior] at * <;> omega
  | succ t =>
    have u : (ages f k (t + 1)).1 = (if jumpAt f k (t + 1) = 0 then (ages f k t).1 + 1 else 0) ∧ (ages f k (t + 1)).2 =
        if jumpAt f k (t + 1) = 0 then (ages f k t).2 else if jumpAt f k (t + 1) = 1 then (ages f k t).1 + 1 else 0 := by simp only [ages]; split_ifs <;> exact ⟨rfl, rfl⟩
    have q' := q.2.1.1; clear q a b
    simp only [St.low, St.before, Nat.add_sub_cancel, if_neg t.succ_ne_zero]
    refine ⟨?_, ?_⟩ <;> [congr 1; skip] <;> simp only [St.carry, St.total, St.age, St.length, St.jump, St.same, honestWords, prior] at * <;> omega
end Low
end KL.Super
