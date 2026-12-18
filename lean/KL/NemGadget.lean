-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemGadget.lean: what the gadgets' rules force, and that they leave one setting. -/
import KL.NemRules
namespace KL.Nemotron
open Finset Function Spec
variable {W W' : World} {e : Env} {t : Cell} {b b' : ℕ → ℤ} {w f n k : ℕ} {A x y : ℤ} {a : Ex}

@[simp] theorem val_ones : (ones t f n).val W e = ∑ k ∈ range n, t.bits W e (f + k) := by simp [ones, -List.map_const', weigh_range]
theorem laid_at {s z r} (h : (laid t w s z r).At W e) : Bits (t.bits W e) (w + s) ∧ (∀ a ∈ z, prime ∣ a.val W e) :=
  ⟨h.bits (t, w + s) (by simp [laid]), fun a ha => h.zero a (by simp [laid, ha])⟩
theorem shiftBits (h : Bits b w) (hw : f + n ≤ w := by omega) : Bits (fun k => b (f + k)) n := fun k _ => h _ (by omega)
theorem eq_of_near (h : prime ∣ x - y) (hx : |x| ≤ 2 ^ 126) (hy : |y| ≤ 2 ^ 126) : x = y := by
  rw [abs_le] at *; have := zero_of_le h (by omega) (by omega); omega
theorem spell_le (h : Bits b w) (f n m) (hm : n ≤ m := by omega) (hw : f + n ≤ w := by omega) : 0 ≤ spell b f n ∧ spell b f n < 2 ^ m :=
  ⟨(h.spell f n hw).1, (h.spell f n hw).2.trans_le (two_pow_le hm)⟩
theorem spell_of_none (h : Bits b w) (z : ∑ k ∈ range n, b (f + k) = 0) (hw : f + n ≤ w := by omega) : spell b f n = 0 :=
  sum_eq_zero fun k hk => by rw [(sum_eq_zero_iff_of_nonneg fun i hi => (h.le (by have := mem_range.1 hi; omega)).1).1 z k hk, mul_zero]
theorem spell_cut (h : Bits b w) (f n k) (hk : k ≤ n := by omega) (hw : f + n ≤ w := by omega) :
    spell b f n / 2 ^ k = spell b (f + k) (n - k) ∧ spell b f n % 2 ^ k = spell b f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]; exact floor_eq (spell_add ..) (h.spell f k).1 (h.spell f k).2
/-- Two settings agree from one plane up to another. -/
def Same (b b' : ℕ → ℤ) (f g : ℕ) : Prop := ∀ k, f ≤ k → k < g → b' k = b k
theorem Same.trans {f g g' h} (p : Same b b' f g) (q : Same b b' g' h) (e : g' ≤ g := by omega) : Same b b' f h := fun k h1 h2 => if c : k < g then p k h1 c else q k (by omega) h2
theorem same_of (h : Bits b w) (h' : Bits b' w) (f n) (e : spell b' f n = spell b f n) (hw : f + n ≤ w := by omega) : Same b b' f (f + n) := fun _ h1 h2 => h.inj h' e h1 h2 hw
/-- The rules of a prescribed table in two worlds. -/
structure Two (t : Cell) (w : ℕ) (z : List Ex) (inner : List Nm) (r : List (Nm × List Ix × ℤ × ℤ)) (W W' : World) (e : Env) : Prop where
  small : ∀ n l, 2 * |W n l| < prime
  small' : ∀ n l, 2 * |W' n l| < prime
  outer : ∀ a : Ex, (∀ n ∈ a.names, n ∉ t.table :: inner) → a.val W' e = a.val W e
  bits : Bits (t.bits W e) w
  bits' : Bits (t.bits W' e) w
  zero : ∀ a ∈ z, prime ∣ a.val W e
  zero' : ∀ a ∈ z, prime ∣ a.val W' e
  within : ∀ q ∈ r, q.2.2.1 ≤ W q.1 (vals e q.2.1) ∧ W q.1 (vals e q.2.1) ≤ q.2.2.2
  within' : ∀ q ∈ r, q.2.2.1 ≤ W' q.1 (vals e q.2.1) ∧ W' q.1 (vals e q.2.1) ≤ q.2.2.2
theorem one_of {s z inner r D F} (h : ∀ W W' e, Two t w z inner r W W' e → Same (t.bits W e) (t.bits W' e) 0 w) (hs : s ≤ 3 := by omega) : (prescribed t w s z inner r).One D F := by
  intro W W' e _ p p' _ o H H' k hk
  have l := laid_at H; have l' := laid_at H'
  have z {W} (H : (laid t w s z r).At W e) : spell (t.bits W e) w s = 0 := by
    by_cases c : s = 0
    · simp [c]
    · have := spell_le (laid_at H).1 w s 3
      exact zero_of_le (by simpa using H.zero (t.number w s) (by simp [laid, c])) (by omega) (by omega)
  exact (h W W' e ⟨p.small, p'.small, fun a ha => a.val_congr e fun n m => o n (ha n m), fun k hk => l.1 k (by omega), fun k hk => l'.1 k (by omega), l.2, l'.2, H.within, H'.within⟩).trans
    (same_of l.1 l'.1 w s (by rw [z H, z H'])) le_rfl k (by omega) hk

namespace Pieces
variable {P : Pieces}
def ok (P : Pieces) : Prop := (∀ i < P.last, P.start (i + 1) = P.start i + 2 ^ P.width i) ∧ (∀ i ≤ P.last, P.width i ≤ P.widest ∧ P.width i ∈ P.widths) ∧ P.last ≤ 128 ∧ P.widest ≤ 100
instance : Decidable P.ok := by unfold ok; infer_instance
/-- The planes spell A. -/
structure Lay (P : Pieces) (b : ℕ → ℤ) (f : ℕ) (A : ℤ) : Prop where
  le : P.piece A ≤ P.last
  low : P.start (P.piece A) ≤ A
  high : A < P.start (P.piece A) + 2 ^ P.width (P.piece A)
  offset : spell b f P.widest = A - P.start (P.piece A)
  marks : ∀ j < P.last, b (f + P.widest + j) = if j + 1 = P.piece A then 1 else 0
theorem pick_of {E} (hE : E ≤ P.last) (h : ∀ j < P.last, t.bits W e (f + P.widest + j) = if j + 1 = E then 1 else 0) (v) : (P.pick t f v).val W e = v E := by
  simp only [pick, Ex.val_add, Ex.val_num, Cell.val_form, weigh_range]
  rw [sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]]
  cases E with
  | zero => simp
  | succ i => simp [show i < P.last by omega]
theorem Lay.pick (H : P.Lay (t.bits W e) f A) (v) : (P.pick t f v).val W e = v (P.piece A) := pick_of H.le H.marks v
theorem Lay.value (H : P.Lay (t.bits W e) f A) : (P.value t f).val W e = A := by simp [Pieces.value, H.pick, H.offset]
theorem Lay.same (H : P.Lay b f A) (H' : P.Lay b' f A) (h : Bits b w) (h' : Bits b' w) (hw : f + P.widest + P.last ≤ w) : Same b b' f (f + P.widest + P.last) :=
  (same_of h h' f _ (H'.offset.trans H.offset.symm)).trans (g' := f + P.widest) fun k h1 h2 => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [H.marks j (by omega), H'.marks j (by omega)]
theorem mono (ho : P.ok) {i k} (h : i ≤ k) (hk : k ≤ P.last) : P.start i ≤ P.start k := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [ho.1 k hk]; exact (ih (by omega)).trans (le_add_of_nonneg_right (by positivity))
theorem Lay.range (ho : P.ok) (H : P.Lay b f A) : P.start 0 ≤ A ∧ A < P.start P.last + 2 ^ P.widest :=
  ⟨(mono ho (Nat.zero_le _) H.le).trans H.low, H.high.trans_le (add_le_add (mono ho H.le le_rfl) (two_pow_le (ho.2.1 _ H.le).1))⟩
theorem lay (ho : P.ok) (h : Bits (t.bits W e) w) (z : ∀ a ∈ P.entry t f, prime ∣ a.val W e) (hw : f + P.widest + P.last ≤ w) : ∃ A, P.Lay (t.bits W e) f A := by
  have m := shiftBits h hw; have s := m.sum; have := ho.2.2
  obtain ⟨E, hE, H⟩ : ∃ E ≤ P.last, ∀ j < P.last, t.bits W e (f + P.widest + j) = if j + 1 = E then 1 else 0 := by
    by_cases c : P.last = 0
    · exact ⟨0, by omega, by omega⟩
    rcases never (A := 128) (B := 128) (by simpa using z (ones t (f + P.widest) P.last * (ones t (f + P.widest) P.last - 1)) (by simp [entry, c])) (abs_le.2 (by omega)) (abs_le.2 (by omega)) with q | q
    · exact ⟨0, by omega, fun j hj => by simpa using (sum_eq_zero_iff_of_nonneg fun i hi => (m.le (mem_range.1 hi)).1).1 q j (mem_range.2 hj)⟩
    · obtain ⟨j, hj, q⟩ := m.one_hot (by omega)
      exact ⟨j + 1, hj, fun i hi => by simpa using q i hi⟩
  have v := ho.2.1 E hE; have o1 := h.spell f P.widest
  have l : spell (t.bits W e) f P.widest < 2 ^ P.width E := by
    rcases v.1.lt_or_eq with c | c
    · have q := z _ (List.mem_append_right _ (List.mem_map.2 ⟨P.width E, by simp [c, v.2], rfl⟩))
      simp only [Ex.val_mul, pick_of hE H, if_true, one_mul, val_ones] at q
      have r := (shiftBits (f := f + P.width E) (n := P.widest - P.width E) h).sum
      rw [← Nat.add_sub_cancel' v.1, spell_add, spell_of_none h (zero_of_le q (by omega) (by omega))]
      simpa using (h.spell f _).2
    · exact c ▸ o1.2
  generalize ho' : spell (t.bits W e) f P.widest = o at *
  have pc : P.piece (P.start E + o) = E := Nat.findGreatest_eq_iff.2 ⟨hE, fun _ => by omega, fun k hk hk' => not_le.2 (by
    have := mono ho hk hk'; rw [ho.1 E (by omega)] at this; omega)⟩
  exact ⟨P.start E + o, by omega, by rw [pc]; omega, by rw [pc]; omega, by rw [pc]; omega, by rwa [pc]⟩
end Pieces

theorem rounded_le {total cut} (h : Bits (t.bits W e) w) (hc : cut ≤ total := by omega) (hw : f + total + 1 ≤ w := by omega) : |(rounded t f total cut).val W e| ≤ 2 ^ (total - cut) := by
  have := h.spell (f + cut) (total - cut + 1)
  simp only [rounded, Ex.val_sub, Ex.val_num, Cell.val_number, show total + 1 - cut = total - cut + 1 by omega, abs_le, pow_succ] at *; omega
theorem round_forces {total cut} (h : Bits (t.bits W e) w) (z : prime ∣ (roundRule t f total cut a).val W e) (ha : |a.val W e| ≤ 2 ^ 120)
    (hc : cut ≤ total ∧ total ≤ 100 := by omega) (hw : f + total + 1 ≤ w := by omega) : (rounded t f total cut).val W e = near (a.val W e) cut := by
  have := spell_le h f (total + 1) 101; have := two_pow_le (hc.1.trans hc.2); have := two_pow_le hc.2; have := two_pow_pos cut; have := two_pow_pos total
  simp only [roundRule, rounded, Ex.val_sub, Ex.val_add, Ex.val_num, Cell.val_number, abs_le] at *
  have q := zero_of_le z (by omega) (by omega)
  rw [← (spell_cut h f (total + 1) cut).1, near, show spell _ f _ = a.val W e + 2 ^ cut / 2 + 2 ^ cut * 2 ^ (total - cut) by rw [← pow_add, Nat.add_sub_cancel' hc.1]; omega,
    Int.add_mul_ediv_left _ _ (by omega)]; ring
theorem round_one {total cut s D F} (ha : ∀ n ∈ a.names, n ∉ [t.table]) (hc : total ≤ 100 ∧ s ≤ 3 := by omega) : (prescribed t (total + 1) s [roundRule t 0 total cut a]).One D F :=
  one_of (hs := hc.2) fun W W' e H => by
    have q := dvd_sub (H.zero' _ (List.mem_singleton_self _)) (H.zero _ (List.mem_singleton_self _))
    have := spell_le H.bits 0 (total + 1) 101; have := spell_le H.bits' 0 (total + 1) 101
    simp only [roundRule, Ex.val_sub, Ex.val_add, Ex.val_num, Cell.val_number, H.outer a ha, sub_sub_sub_cancel_right] at q
    simpa using same_of H.bits H.bits' 0 (total + 1) (by have := zero_of_le q (by omega) (by omega); omega)
theorem divide_forces {q r} {n d : Ex} (h : Bits (t.bits W e) w) (z : ∀ a ∈ divide t f q r n d, prime ∣ a.val W e) (hn : |n.val W e| ≤ 2 ^ 120) (hd : |d.val W e| ≤ 2 ^ 120)
    (hc : q + r ≤ 118 := by omega) (hw : f + q + r + r ≤ w := by omega) : spell (t.bits W e) f q = n.val W e / d.val W e := by
  simp only [divide, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_one, Cell.val_number, abs_le] at *
  have a := h.spell f q; have b := h.spell (f + q) r; have c := h.spell (f + q + r) r; have := two_pow_le (show r ≤ 118 by omega)
  have p := zero_of_le z.1 (by omega) (by omega)
  have m := mul_le_mul a.2.le (show d.val W e ≤ 2 * 2 ^ r by omega) (by omega) (by omega)
  have := mul_nonneg a.1 (show 0 ≤ d.val W e by omega); have := two_pow_le hc
  rw [mul_left_comm, ← pow_add] at m; rw [sub_eq_zero.1 p] at z
  have := zero_of_le z.2.1 (by omega) (by omega)
  exact (floor_eq (by linarith) b.1 (by omega)).1.symm
end KL.Nemotron
