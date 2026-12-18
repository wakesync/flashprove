-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sections in their table, digits from bits, and the true table's two forms. -/
import Floats.Runs
import Direct.FingerprintDraw
import Direct.Match
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
section
variable {R : Type} [CommRing R]
theorem sum_bits (n w : ℕ) : ∑ b ∈ range w, (2 : R) ^ b * (if n.testBit b then 1 else 0) = (n % 2 ^ w : ℕ) := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [Nat.mod_pow_succ, sum_range_succ, ih, ← Nat.toNat_testBit]; cases n.testBit w <;> simp
theorem sum_bits_digits {D W n : ℕ} (e : D * W = 128) (lt : n < 2 ^ 126) (w : ℕ → R) :
    ∑ k ∈ range 126, w (k / W) * 2 ^ (k % W) * (if n.testBit k then 1 else 0) = ∑ d ∈ range D, w d * (n / 2 ^ (W * d) % 2 ^ W : ℕ) := by
  rw [sum_subset (range_mono (by omega : 126 ≤ D * W)) fun k _ m => by
    rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (by simpa using m)))]; simp, sum_digits]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_bits, mul_sum]
  refine sum_congr rfl fun i m => ?_
  have m := mem_range.1 m
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt m, Nat.mod_eq_of_lt m, Nat.testBit_div_two_pow, add_comm i, mul_assoc, add_zero]
end
theorem firsts_cover {α : Type} (g : α → ℕ) : ∀ (l : List α) n j, n ≤ j → j < n + (l.map g).sum →
    ∃ q ∈ l.zip ((l.map g).scanl (· + ·) n), q.2 ≤ j ∧ j < q.2 + g q.1
  | [], _, _, _, _ => by simp at *; omega
  | a :: l, n, j, u, v => by
    rw [List.map_cons, List.scanl_cons, List.zip_cons_cons]
    by_cases h : j < n + g a; · exact ⟨_, .head _, u, h⟩
    obtain ⟨q, m, k⟩ := firsts_cover g l (n + g a) j (by omega) (by simp at v; omega); exact ⟨q, .tail _ m, k⟩
theorem firsts_le {α : Type} (g : α → ℕ) : ∀ (l : List α) n, ∀ q ∈ l.zip ((l.map g).scanl (· + ·) n), q.2 + g q.1 ≤ n + (l.map g).sum
  | [], _ => by simp
  | a :: l, n => by
    rw [List.map_cons, List.scanl_cons, List.zip_cons_cons, List.sum_cons, ← add_assoc]
    exact List.forall_mem_cons.2 ⟨Nat.le_add_right .., firsts_le g l _⟩
theorem sum_only {α M : Type} [AddCommMonoid M] {p : α → Prop} [DecidablePred p] {f : α → M} {l : List α} {q} (apart : l.Pairwise fun a b => ¬(p a ∧ p b))
    (m : q ∈ l) (h : p q) : (l.map fun a => if p a then f a else 0).sum = f q := by
  induction apart with
  | nil => cases m
  | @cons a l u _ ih =>
    rw [List.map_cons, List.sum_cons]
    obtain rfl | m := List.mem_cons.1 m
    · rw [if_pos h, List.sum_eq_zero (List.forall_mem_map.2 fun b v => if_neg fun k => u b v ⟨h, k⟩), add_zero]
    · rw [if_neg fun k => u q m ⟨k, h⟩, ih m, zero_add]
theorem byteOffset_eq : byteOffset = 667220327295957771496812955748565120 := by decide
/-- eq at the parts of a point is eq at the whole. -/
theorem point_sum {r : List CoinV} {a card p lane : ℕ} (len : a + 15 ≤ r.length) (hc : card < 2 ^ a) (hp : p < 1024) (hl : lane < 32) (j) :
    eqAtV r (2 ^ a * (32 * (1024 * j + p) + lane) + card) = eqAtV (r.take a) card * eqAtV ((r.drop a).drop 15) j *
      eqAtV ((r.drop a).extract 5 15) p * eqAtV ((r.drop a).take 5) lane := by
  have cut {r : List CoinV} {a low} (len : a ≤ r.length) (h : low < 2 ^ a) (high) :
      eqAtV r (2 ^ a * high + low) = eqAtV (r.take a) low * eqAtV (r.drop a) high := by
    have := eqAtV_append (r := r.take a) (r' := r.drop a) high (low := low); rw [List.length_take_of_le len, List.take_append_drop] at this
    exact this h
  rw [cut (by omega) hc, show 32 = 2 ^ 5 from rfl, show 1024 = 2 ^ 10 from rfl, cut (a := 5) (by simp; omega) hl, cut (a := 10) (by simp; omega) hp, List.drop_drop (i := 10)]; ring
end Direct
open Direct Finset KL
variable [Setting]
local notation "c" => cardCount
theorem Section.V.offset_le (s : Section.V) : s.offset < 2 ^ 120 := by unfold offset; rw [byteOffset_eq]; split <;> decide
namespace Page.V
variable {x : Page.V} {q : Section.V × ℕ} {card j p lane : ℕ}
theorem mem_sections (m : q ∈ Page.firsts.V x) : q.1 ∈ x.sections := (List.of_mem_zip m).1
theorem firsts_map : (Page.firsts.V x).map (·.1) = x.sections := (firsts_apart Section.chunks.V x.sections 0).1
theorem res_at (m : q ∈ Page.firsts.V x) (h : j < Section.chunks.V q.1) :
    x.res card (q.2 + j) p lane = (q.1.res card (chunk * j + 32 * p + lane), q.1.offset) :=
  (sum_only (p := fun u : Section.V × ℕ => u.2 ≤ q.2 + j ∧ q.2 + j < u.2 + Section.chunks.V u.1)
    ((firsts_apart Section.chunks.V x.sections 0).2.1.imp (by omega)) m (by omega)).trans (by rw [Nat.add_sub_cancel_left])
theorem offset_eq : Page.offset.V x j = (x.res card j p lane).2 := by
  unfold Page.offset.V res; induction Page.firsts.V x with
  | nil => simp
  | cons q l ih =>
    have := sum_shift (n := Section.chunks.V q.1) q.2 j fun _ => (byteOffset : Direct.F)
    rw [List.filter_cons, List.map_cons, List.sum_cons, Prod.snd_add, Nat.cast_add, ← ih]; unfold Section.V.offset
    simp only [mul_comm _ (byteOffset : Direct.F)] at this
    cases e : q.1.signed <;> simp only [List.map_cons, List.sum_cons, this, if_true, Bool.false_eq_true, if_false] <;> split <;> simp [byteOffset_eq, e]
namespace Made
variable (made : x.Made)
include made
theorem J1 : x.table.J1 = (x.sections.map Section.chunks.V).sum := by obtain ⟨_, e⟩ := made.table; rw [e]
theorem slab : x.table.slab = ⟨x.table.id, x.table.J1, 1024, 2, 128, 0⟩ := by obtain ⟨_, e⟩ := made.table; rw [e]; simp [Table.V.slab, Table.rows.V, roundUp, ceilDiv]
theorem cover (h : j < x.table.J1) : ∃ q ∈ Page.firsts.V x, ∃ i < Section.chunks.V q.1, j = q.2 + i :=
  let ⟨q, m, a, b⟩ := firsts_cover Section.chunks.V x.sections 0 j (Nat.zero_le _) (by rwa [zero_add, ← made.J1]); ⟨q, m, j - q.2, by omega, by omega⟩
theorem room (m : q ∈ Page.firsts.V x) : q.2 + Section.chunks.V q.1 ≤ x.table.J1 := by
  simpa [made.J1] using firsts_le Section.chunks.V x.sections 0 q m
theorem res_lt (h : j < x.table.J1) : (x.res card j p lane).1 < x.modulus ∧ (x.res card j p lane).2 < 2 ^ 120 := by
  obtain ⟨q, m, i, lt, rfl⟩ := made.cover h; rw [res_at m lt]
  exact ⟨(made.sections _ (mem_sections m)).1.res_lt (lt_of_lt_of_le (by positivity) made.q.2.1) .., q.1.offset_le⟩
theorem bits_at : x.Entries fun card j p lane => ∀ k < 256, let y := x.res card j p lane
    x.bits [card, j, p, k, lane] = if (if k < 128 then (y.1 + y.2).testBit k else
      (if y.1 < 2 ^ 125 then y.1 else y.1 + 2 ^ 126 - x.modulus).testBit (k - 128)) then 1 else 0 := fun _ a _ b _ d _ e _ f => by
  rw [bits, made.slab, Slab.shape, clip, if_pos (.cons (by omega) (.cons (by dsimp only; omega) (.cons (by dsimp only; omega)
    (.cons (by dsimp only; omega) (.cons (by omega) .nil)))))]
  rfl
theorem both_bits : x.Entries (x.both x.bits · · · · = 0) := fun card a j b p d lane e => by
  have at' := made.bits_at card a j b p d lane e; obtain ⟨u, v⟩ := made.res_lt (card := card) (p := p) (lane := lane) b
  obtain ⟨q₀, q₁, q₂⟩ := made.q
  beta_reduce; rw [both, offset_eq (card := card) (p := p) (lane := lane), at' 253 (by omega), q₀,
    sum_congr rfl fun k m => by rw [at' k (by simp at m; omega), if_pos (show k < 128 by simp at m; omega)],
    sum_congr (s₁ := range 125) rfl fun k m => by rw [at' _ (by simp at m; omega), if_neg (show ¬128 + k < 128 by omega), Nat.add_sub_cancel_left],
    sum_bits, sum_bits, if_neg (show ¬253 < 128 by omega)]
  unfold modulus at *; generalize oddPart _ = n, x.res card j p lane = y at *
  rw [Nat.mod_eq_of_lt (by omega)]
  split_ifs with k m m
  · rw [Nat.testBit_lt_two_pow k] at m; cases m
  · rw [Nat.mod_eq_of_lt k]; push_cast; ring
  · rw [show (y.1 + 2 ^ 126 - n) % 2 ^ 125 = y.1 + 2 ^ 125 - n by omega, Nat.cast_sub (by omega)]; push_cast; ring
  · exact absurd (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)) m
end Made
end Page.V
end Readable
