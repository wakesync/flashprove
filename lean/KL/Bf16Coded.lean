-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Coded.lean: the bits that are hashed of an entry fix all its planes. -/
import KL.Bf16Store
import KL.Bf16Gate
import KL.MixFacts
namespace KL.Bf16
open Spec Lin Finset
variable {b b' : ℕ → ℤ} {E : Entry} {first n j j' i w : ℕ}

/-- Two settings agree on n planes. -/
def Alike (b b' : ℕ → ℤ) (first n : ℕ) : Prop := ∀ k, first ≤ k → k < first + n → b' k = b k
theorem Alike.val (h : Alike b b' 0 w) (f : Lin) (hf : ∀ q ∈ f.ks, q.1 < w := by decide +kernel) : f.val b' = f.val b :=
  congrArg (f.c + List.sum ·) (List.map_congr_left fun q m => by rw [h _ (Nat.zero_le _) (by simpa using hf q m)])
theorem Alike.trans {m g} (p : Alike b b' first n) (q : Alike b b' g m) (e : g = first + n := by rfl) : Alike b b' first (n + m) := fun k h h' => if c : k < g then p k h (by omega) else q k (by omega) (by omega)
theorem State.alike (h : State b first n j) (h' : State b' first n j) : Alike b b' first n := fun k a c => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le a; rw [h.2 k (by omega), h'.2 k (by omega)]
theorem alike_of (h : Bits b w) (h' : Bits b' w) (first n) (e : spell b' first n = spell b first n) (hw : first + n ≤ w := by omega) : Alike b b' first n := fun _ a c => h.inj h' e a c hw
theorem planes_alike (h : ∀ f ∈ planes first n, f.val b' = f.val b) : Alike b b' first n := fun k a c => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le a; simpa using h _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))
theorem spelled_same (h : State b first n j) (h' : State b' first n j') (e : ∀ f ∈ spelled first n, f.val b' = f.val b) : j' = j := Nat.eq_of_testBit_eq fun k => by
  by_cases c : k < n.size
  · have := e _ (List.mem_map_of_mem (List.mem_range.2 c)); rw [State.among h, State.among h'] at this
    revert this; cases j.testBit k <;> cases j'.testBit k <;> simp
  · have := Nat.size_le.1 (not_lt.1 c); rw [Nat.testBit_lt_two_pow (h.1.trans_lt this), Nat.testBit_lt_two_pow (h'.1.trans_lt this)]
theorem under_same (h : State b first n j) (h' : State b' first n j) {a flag : Lin} {rows bound} (ha : a.val b' = a.val b) (hr : ∀ x ∈ rows, x.val b' = x.val b)
    (z : (under a rows first n bound flag).val b = 0) (z' : (under a rows first n bound flag).val b' = 0) : flag.val b' = flag.val b := by
  simp only [under, Never.val, List.map_cons, List.sum_cons, val_add, val_mul, val_sub, ha, State.state h, State.state h', val_const, Lin.val_one] at z z'
  rw [List.map_congr_left (g := fun q : Lin × Lin => q.1.val b * q.2.val b) fun q m => by
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m; rw [hr _ (List.mem_of_mem_take (List.getElem_mem hk)), h.pick, h'.pick]] at z'
  exact mul_right_cancel₀ (b := 2 * (a.val b + j - bound) + 1) (by omega) (by linarith)
/-- All rules but the one on the distance 0. -/
def Entry.Formed (E : Entry) (b : ℕ → ℤ) : Prop := Bits b E.width ∧ (∀ r ∈ E.cell.rules, r.val b = 0) ∧ (∀ r ∈ E.rooms, r.val b = 0) ∧ (hot E.k1 E.tops).val b = 0 ∧ (hot E.k2 7).val b = 0
theorem Entry.Laid.formed (h : E.Laid b) : E.Formed b := ⟨h.1, h.cell.2, h.rooms, h.2 _ (by simp [rules]), h.2 _ (by simp [rules])⟩
/-- The cell, the distance and its levels fix the rooms. -/
theorem Entry.Formed.same {k1 k2} (h : E.Formed b) (h' : E.Formed b') (c : Alike b b' 0 E.d) (d : Alike b b' E.d 9) (u : State b E.k1 E.tops k1) (u' : State b' E.k1 E.tops k1)
    (v : State b E.k2 7 k2) (v' : State b' E.k2 7 k2) : Alike b b' 0 E.width := by
  have r := h.2.2.1; have r' := h'.2.2.1
  refine (((c.trans d (zero_add _).symm).trans (State.alike v v') (zero_add _).symm).trans (g := E.room) ?_ (zero_add _).symm).trans (State.alike u u') (zero_add _).symm
  obtain ⟨s, _, _, _, _⟩ := E
  cases s <;> simp only [Entry.rooms, List.forall_mem_cons, Entry.cell] at r r' <;> try exact fun k a c => absurd a c.not_ge
  · have o := c.val (w := 44) Store.reading.outer
    have p := under_same u u' (by rw [val_add, val_add, val_mul, val_mul, c.val (w := 44) (state 30 7)]; exact congrArg (_ + _ * ·) o) (fun x m => c.val (w := 44) x (by clear * - m; revert x; decide +kernel)) r.2.1 r'.2.1
    have q := under_same v v' (c.val (w := 44) _) (fun x m => c.val (w := 44) x (by clear * - m; revert x; decide +kernel)) r.2.2.1 r'.2.2.1
    intro k a (c : k < 62); change 60 ≤ k at a; interval_cases k; all_goals simp only [val_plane] at p q; assumption
  · simp only [Shape.reading, val_bitRule, val_add, val_sub, val_mul, val_number, u.pick, u'.pick, State.state v, State.state v', c.val (w := 98) Gate.reading.level, c.val (w := 98) Gate.reading.outer, mul_eq_zero] at r r'
    exact alike_of h.1 h'.1 _ 6 (by omega) (Nat.le_add_right ..)
  · have q := under_same v v' (c.val (w := 22) _) (fun x m => c.val (w := 22) x (by clear * - m; revert x; decide +kernel)) r.2.1 r'.2.1
    intro k a (c : k < 39); change 38 ≤ k at a; interval_cases k; simp only [val_plane] at q; assumption
  · have o := c.val (w := 44) Store.reading.outer
    have p := under_same u u' (by rw [val_add, val_add, val_mul, val_mul, c.val (w := 44) (state 30 7)]; exact congrArg (_ + _ * ·) o) (fun x m => c.val (w := 44) x (by clear * - m; revert x; decide +kernel)) r.2.1 r'.2.1
    have q := under_same v v' (c.val (w := 44) _) (fun x m => c.val (w := 44) x (by clear * - m; revert x; decide +kernel)) r.2.2.1 r'.2.2.1
    intro k a (c : k < 62); change 60 ≤ k at a; interval_cases k; all_goals simp only [val_plane] at p q; assumption
theorem Square.Facts.same (p : Facts b i) (p' : Facts b' i) (l : Alike b b' 1 11) (d : b' 14 = b 14) : Alike b b' 1 21 := by
  have k := p.kind; have k' := p'.kind; have m := p.many; have m' := p'.many
  rw [spell_congr fun k (m : k < 11) => l (1 + k) (by omega) (by omega)] at k'
  rw [l 8 (by omega) (by omega), l 9 (by omega) (by omega), l 10 (by omega) (by omega), l 11 (by omega) (by omega), ← m] at m'
  refine (l.trans (m := 4) fun k _ _ => ?_).trans (State.alike p.lower p'.lower)
  clear m; interval_cases k <;> dsimp only at * <;> omega

namespace Store
/-- The bits of a cell's size. -/
def digit (x : ℕ → ℤ) (k : ℕ) : ℤ := (if k = 0 then 0 else x (1 + k)) + (if k < 4 then x (13 + k) else 0) + if k < 3 then x (17 + k) else 0
variable (h : Bits b 44) (r : ∀ r ∈ reading.rules, r.val b = 0)
include h
theorem ends (e : b 24 + b 26 + b 28 + b 0 ≤ 1 ∧ b 25 + b 27 + b 29 ≤ b 0) : 0 ≤ b 24 + b 25 ∧ 0 ≤ b 26 + b 27 ∧ 0 ≤ b 28 + b 29 ∧ b 24 + b 25 + (b 26 + b 27) + (b 28 + b 29) ≤ 1 := by
  have := h.le (k := 24); have := h.le (k := 25); have := h.le (k := 26); have := h.le (k := 27); have := h.le (k := 28); have := h.le (k := 29); omega
include r
theorem digits : Bits (digit (bare b)) 12 ∧ reading.edge.val b - b 1 = (1 - 2 * b 0) * (Spec.spell (digit (bare b)) 0 12 + 1020 * (b 28 + b 29)) - b 0 := by
  obtain ⟨j, i, -, -, e, -, -, p⟩ := plain h r
  refine ⟨fun k hk => ?_, by rw [(forms h e).1]; simp [Spec.spell, sum_range_succ, digit]; left; ring⟩
  have c := p.cases (bare_bits h) (ends h e); have x := bare_bits h (1 + k) (by omega); have y := bare_bits h (13 + k); have z := bare_bits h (17 + k)
  clear p; interval_cases k <;> simp only [digit, Nat.reduceAdd, if_true] at x y z ⊢ <;> omega
theorem same (h' : Bits b' 44) (r' : ∀ r ∈ reading.rules, r.val b' = 0) (s : b' 0 = b 0) (l : Alike b b' 30 14) (d : ∀ k < 12, digit (bare b') k = digit (bare b) k) : Alike b b' 2 42 := by
  obtain ⟨j, i, hj, hi, e, low, high, p⟩ := plain h r
  obtain ⟨j', i', hj', hi', e', low', high', p'⟩ := plain h' r'
  have k {f j j'} (u : State b f 7 j) (u' : State b' f 7 j') (hf : 30 ≤ f ∧ f ≤ 37) : j' = j := by
    have := u.pick (·); rw [← Int.natCast_inj, ← u'.pick (·), ← this]; simp only [pick, val_add, val_const, val_weighed]
    rw [sum_congr rfl fun x m => by rw [l _ (by omega) (by have := mem_range.1 m; omega)]]
  obtain rfl := k hj hj' (by omega); obtain rfl := k hi hi' (by omega)
  have g := ends h e; have g' := ends h' e'; have c := p.cases (bare_bits h) g; have c' := p'.cases (bare_bits h') g'
  have z := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have z' := p'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  each_bit d
  simp only [digit, Nat.reduceAdd, Nat.reduceLT, if_true, if_false, lt_self_iff_false, zero_add, add_zero, Nat.ofNat_pos, Nat.one_lt_ofNat, one_ne_zero, OfNat.ofNat_ne_zero] at d
  have x : ∀ k < 20, bare b' (2 + k) = bare b (2 + k) := by
    clear * - c c' d
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and, Nat.reduceAdd]
    rcases c with c | ⟨_, _, _, _, _, c | ⟨_, _, _, _, c | c⟩⟩ <;> rcases c' with c' | ⟨_, _, _, _, _, c' | ⟨_, _, _, _, c' | c'⟩⟩ <;> omega
  have y : b' 24 + b' 25 = b 24 + b 25 ∧ b' 26 + b' 27 = b 26 + b 27 ∧ b' 28 + b' 29 = b 28 + b 29 := by
    have := x 7 (by omega); have := x 18 (by omega)
    replace c := c.imp (fun c => And.intro c.1 c.2.2.2.2.2.2.2.2.2.2.2.1) fun c => And.intro c.1 (And.intro c.2.1 c.2.2.1)
    replace c' := c'.imp (fun c => And.intro c.1 c.2.2.2.2.2.2.2.2.2.2.2.1) fun c => And.intro c.1 (And.intro c.2.1 c.2.2.1)
    simp only [Nat.reduceAdd] at *; clear d z z' e e'; omega
  have t : bare b' 22 = bare b 22 ∧ bare b' 23 = bare b 23 := by
    have := bare_bits h 22 (by omega); have := bare_bits h' 22 (by omega)
    rw [y.1, y.2.1, y.2.2, x 1 (by omega), x 2 (by omega), x 3 (by omega), x 4 (by omega), x 5 (by omega), x 6 (by omega), x 7 (by omega), x 18 (by omega)] at z'
    simp only [Nat.reduceAdd] at *; clear d c c' e e' low low' high high' g g'; omega
  have un (k) (q : bare b' k = bare b k) : b' k = b k := by unfold bare at q; clear * - q s; omega
  intro k _ hk
  by_cases a : 30 ≤ k; · exact l k a hk
  by_cases a' : 2 ≤ k ∧ k < 22; · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le a'.1; exact un _ (x k (by omega))
  have := un _ t.1; have := un _ t.2
  have p : ∀ k < 6, 0 ≤ b (24 + k) ∧ 0 ≤ b' (24 + k) := fun k m => ⟨(h.le (by omega)).1, (h'.le (by omega)).1⟩
  have := h 0 (by omega)
  each_bit p
  clear d c c' z z' low low' high high' t; replace a := not_le.1 a; interval_cases k <;> omega
end Store
theorem Floor.digit {k} (h : k < 12) : Store.digit (Store.bare (low b)) k = Store.digit (Store.bare b) k := by simp only [Store.digit, Store.bare, low_at (show 1 + k < 30 by omega), low_at (show 13 + k < 30 by omega), low_at (show 17 + k < 30 by omega), low_at (show 0 < 30 by omega)]
theorem Floor.same (h : Bits b 44) (r : ∀ r ∈ Store.reading.rules, r.val (low b) = 0) (h' : Bits b' 44) (r' : ∀ r ∈ Store.reading.rules, r.val (low b') = 0) (s : b' 0 = b 0) (l : Alike b b' 30 14)
    (d : ∀ k < 12, Store.digit (Store.bare (low b')) k = Store.digit (Store.bare (low b)) k) : Alike b b' 2 42 := Alike.trans (n := 28) (fun k u v => by
  have := Store.same (low_bits h) r (low_bits h') r' s (fun k u v => by simp only [low, l k u v, l 32, l 38, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceLT]) d k u (by omega); rwa [low_at v, low_at v] at this) l

theorem Gate.Facts.sides (p : Facts b j i) (p' : Facts b' j i) (s : b' 0 + b' 1 = b 0 + b 1) : Alike b b' 0 2 := fun k _ _ => by
  have := p.coarse.1; have := p'.coarse.1; have := p.fine; have := p'.fine
  by_cases c : beside (piece j) <;> simp only [c, and_true, Bool.false_eq_true, and_false, or_false, false_or] at * <;> interval_cases k <;> omega
theorem Gate.Facts.same (p : Facts b j i) (p' : Facts b' j i) (h : Bits b 98) (h' : Bits b' 98) (t : b' 14 = b 14) (l : spell b' 2 12 = spell b 2 12) (o : spell b' 18 10 = spell b 18 10) : Alike b b' 2 96 := by
  have c : b' 15 = b 15 := by have := p.low; have := p'.low; have := p.small; have := p'.small; have := h 14 (by omega); have := h 15 (by omega); have := h' 15 (by omega); dsimp only at *; split_ifs at * <;> omega
  have d : b' 16 = b 16 := by rw [p.ones, p'.ones, c, t]
  have low := alike_of h h' 2 12 l
  have e : b' 17 = b 17 := by
    have x := p.tops; have x' := p'.tops
    simp only [unequal, is, val_add, val_sub, val_mul, val_plane, State.among p.upper, State.among p'.upper, val_weighed, t, c, d] at x x'
    rw [sum_congr rfl fun k m => by rw [low _ (by omega) (by have := mem_range.1 m; omega)]] at x'; omega
  refine (((low.trans (g := 14) (m := 4) fun k _ _ => ?_).trans (alike_of h h' 18 10 o)).trans (State.alike p.upper p'.upper)).trans (State.alike p.lower p'.lower)
  interval_cases k <;> simp [*]
/-- Of each sum of two planes, the states say which is 0. -/
theorem Gate.Facts.apart (p : Facts b j i) (h : Bits b 98) : (if j < 8 ∨ 10 ≤ j ∧ beside (piece j) then b 25 = 0 ∧ b 26 = 0 ∧ b 27 = 0 else b 2 = 0 ∧ b 3 = 0 ∧ b 4 = 0) ∧
    if j < 8 then b 18 = 0 ∧ b 19 = 0 ∧ b 20 = 0 ∧ b 21 = 0 ∧ b 22 = 0 else b 10 = 0 ∧ b 11 = 0 ∧ b 12 = 0 ∧ b 13 = 0 ∧ b 14 = 0 := by
  have o := p.offset; have l := p.low; have f := p.fine; have s := p.sign
  have := (show ∀ j ≤ 49, beside (piece j) → (piece j).width = 2 by decide +kernel) j p.upper.1
  have x := spell_add (b := b) (first := 18) 7 3; have := h.spell 18 7; have := h.spell 25 3; have y := spell_add (b := b) (first := 2) 8 4; have := h.spell 2 8; have := h.spell 10 4
  have z (f n) (e : spell b f n = 0) (hw : f + n ≤ 98) (k : Fin n) := h.zero e k.2 hw
  simp only [Nat.reduceAdd] at x y l
  constructor <;> split_ifs with c
  · have := z 25 3 (by rcases c with c | ⟨c, q⟩ <;> split_ifs at o <;> first | omega | (have := ‹_ → _ = 2› q; omega)) (by omega); exact ⟨this 0, this 1, this 2⟩
  · have := z 2 12 (by tauto) (by omega); exact ⟨this 0, this 1, this 2⟩
  · have := z 18 10 (by rw [if_pos (by omega)] at o; omega) (by omega); exact ⟨this 0, this 1, this 2, this 3, this 4⟩
  · have := z 10 4 (by rw [if_neg (by omega)] at l; omega) (by omega); exact ⟨this 0, this 1, this 2, this 3, s (by omega)⟩
/-- **The hashed forms fix the planes.** -/
theorem Entry.Formed.coded (h : E.Formed b) (h' : E.Formed b') (e : ∀ f ∈ E.hashed, f.val b' = f.val b) : Alike b b' 0 E.width := by
  simp only [hashed, List.forall_mem_append] at e
  obtain ⟨⟨⟨⟨e, d⟩, v⟩, u⟩, f⟩ := e
  have st {b} (h : E.Formed b) : (∃ k, State b E.k1 E.tops k) ∧ ∃ k, State b E.k2 7 k := ⟨hot_state h.1 le_rfl h.2.2.2.1, hot_state h.1 (by simp only [width, k1, room, k2]; omega) h.2.2.2.2⟩
  have cl {b} (h : E.Formed b) : Bits b E.cell.width ∧ ∀ r ∈ E.cell.rules, r.val b = 0 := ⟨fun k m => h.1 k (by simp only [width, k1, room, Entry.d]; omega), h.2.1⟩
  obtain ⟨⟨k1, a⟩, k2, c⟩ := st h
  obtain ⟨⟨k1', a'⟩, k2', c'⟩ := st h'
  obtain rfl := spelled_same a a' u; obtain rfl := spelled_same c c' v
  refine h.same h' ?_ (planes_alike d) a a' c c'
  obtain ⟨x, r⟩ := cl h; obtain ⟨x', r'⟩ := cl h'
  obtain ⟨s, _, _, _, _⟩ := E
  clear * - x x' r r' e f
  cases s
  · exact fun k _ c => absurd c k.not_lt_zero
  · exact (planes_alike f).trans (planes_alike (first := 2) (n := 1) e)
  · obtain ⟨j, i, hj, hi, -⟩ := Store.plain x r
    obtain ⟨j', i', hj', hi', -⟩ := Store.plain x' r'
    simp only [Entry.cell, Shape.reading, Store.reading, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, Store.sign, val_plane] at e
    obtain rfl := spelled_same hj hj' e.2; obtain rfl := spelled_same hi hi' e.1.2.2
    refine Alike.trans (n := 2) (fun k _ _ => by interval_cases k; exacts [e.1.2.1, e.1.1.1]) (Store.same x r x' r' e.1.2.1 ((State.alike hj hj').trans (State.alike hi hi')) fun k hk => ?_)
    have := e.1.1.2 k hk; have s := e.1.2.1
    simp only [Store.digit, Store.bare, Store.kept, Store.half, Store.rest, Store.signed, Store.sign, val_add, apply_ite (Lin.val _), val_sub, val_plane, Lin.val_zero, s] at this ⊢
    clear * - this; omega
  · exact planes_alike e
  · obtain ⟨j, i, p⟩ := Gate.facts x r
    obtain ⟨j', i', p'⟩ := Gate.facts x' r'
    simp only [Entry.cell, Shape.reading, Gate.reading, List.forall_mem_append] at e
    obtain rfl := spelled_same p.upper p'.upper e.2; obtain rfl := spelled_same p.lower p'.lower e.1.2
    have a := p.apart x; have a' := p'.apart x'; replace e := e.1.1
    simp [planes, List.range_succ] at e
    refine (p.sides p' e.1).trans (p.same p' x x' ?_ (spell_congr fun k hk => ?_) (spell_congr fun k hk => ?_)) <;> (try interval_cases k) <;> clear * - a a' e <;> (try simp only [Nat.reduceAdd]) <;> split_ifs at a a' <;> omega
  · obtain ⟨i, p⟩ := Square.facts x r
    obtain ⟨i', p'⟩ := Square.facts x' r'
    simp only [Entry.cell, Shape.reading, Square.reading, List.forall_mem_append, List.forall_mem_cons, val_plane] at e
    obtain rfl := spelled_same p.lower p'.lower e.2.2
    have a := planes_alike e.1
    exact Alike.trans (n := 1) (fun k u v => a k u (by omega)) (p.same p' (fun k u v => a k k.zero_le v) e.2.1)
  · obtain ⟨j, p, -⟩ := Logistic.facts x r
    obtain ⟨j', p', -⟩ := Logistic.facts x' r'
    replace e := List.forall_mem_append.1 e
    obtain rfl := spelled_same p p' e.2
    exact (planes_alike e.1).trans (State.alike p p')
  · exact planes_alike (first := 0) (n := 1) e
  · exact planes_alike e
  · obtain ⟨j, i, hj, hi, -, r⟩ := Floor.facts x r
    obtain ⟨j', i', hj', hi', -, r'⟩ := Floor.facts x' r'
    simp only [Entry.cell, Shape.reading, Floor.reading, Store.reading, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, Store.sign, val_plane] at e
    obtain rfl := spelled_same hj hj' e.2; obtain rfl := spelled_same hi hi' e.1.2.2
    refine Alike.trans (n := 2) (fun k _ _ => by interval_cases k; exacts [e.1.2.1, e.1.1.1]) (Floor.same x r x' r' e.1.2.1 ((State.alike hj hj').trans (State.alike hi hi')) fun k hk => ?_)
    have := e.1.1.2 k hk; have s := e.1.2.1; rw [Floor.digit hk, Floor.digit hk]
    simp only [Store.digit, Store.bare, Store.kept, Store.half, Store.rest, Store.signed, Store.sign, val_add, apply_ite (Lin.val _), val_sub, val_plane, Lin.val_zero, s] at this ⊢
    clear * - this; omega
theorem Site.coded_one {s : Site} {D F} (m : s.entry ∈ entries ++ entries.map (·.second)) (w : s.first = 0 ∧ s.width = s.entry.width) : s.coded.One D F := fun W W' e _ _ _ _ o H H' k hk => by
  obtain ⟨ok, small⟩ := (show ∀ E ∈ entries ++ entries.map (·.second), E.ok ∧ ∀ f ∈ E.hashed, (∀ q ∈ f.ks, q.1 < E.width) ∧ f.size ≤ 400 by decide +kernel) _ m
  have l {W} (H : s.coded.own.At W e) := laid_at ok (by omega) (L := W) ⟨fun _ m => H.zero _ (List.mem_append_left _ m), fun _ m => H.bits _ (List.mem_append_left _ m), nofun⟩
  have := (l H).formed.coded (l H').formed (fun f m => ?_) k k.zero_le (by rwa [zero_add, ← w.2])
  · simpa [bits, w.1, coded] using this
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m
  have z {W} (H : s.coded.own.At W e) := H.zero _ (List.mem_append_right _ (List.mem_mapIdx.2 ⟨n, hn, rfl⟩))
  have y := dvd_sub (z H') (z H); have a := abs_le.1 (abs_val _ (l H).1 (small _ m).1); have a' := abs_le.1 (abs_val _ (l H').1 (small _ m).1); have := (small _ m).2
  simp only [Ex.val_sub, val_form, Cell.val_plane, Cell.bits] at y
  rw [o _ fun c => by simpa [coded] using congrArg (·.key.length) (List.mem_singleton.1 c), sub_sub_sub_cancel_right] at y
  have := zero_of_le y (by omega) (by omega); omega
end KL.Bf16
