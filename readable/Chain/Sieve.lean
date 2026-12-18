-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a net and the sums under it mean (spec/LONG.md, section 4). -/
import Chain.Pairs
import Protocol.Chain.Net
import Direct.Slab
import KL.ThirdWatch
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset KL Direct
local notation "𝔽" => Direct.F
/-- The net's arrays and the table's sizes. -/
structure Sieve where (wires picks : Values) (id J1 A ks bits : ℕ)
/-- (card, unit, page, place) -/
abbrev Spot := ℕ × ℕ × ℕ × ℕ
def Lot.of (x : Lot) (W : Spot → Gf) (card unit page place : ℕ) : Gf := W (card, unit, x.first + page, place)
variable [M : Far] {R : Type}
/-- The lots lie end to end. -/
def EndToEnd : ℕ → List Lot → Prop | _, [] => True | n, x :: l => x.first = n ∧ EndToEnd (n + x.pages) l
def Tiling.Ok (T : Tiling) : Prop := EndToEnd 0 T.lots
omit M in
theorem endToEnd : ∀ (l : List ℕ) n, EndToEnd n ((l.scanl (· + ·) n).zipWith .mk l)
  | [], _ => by simp [EndToEnd] | _ :: l, _ => by simp [EndToEnd, endToEnd l]
omit M in
theorem EndToEnd.apart : ∀ {l n}, EndToEnd n l → (∀ x ∈ l, n ≤ x.first ∧ x.first + x.pages ≤ n + (l.map (·.pages)).sum) ∧
    ∀ x ∈ l, ∀ y ∈ l, x = y ∨ x.first + x.pages ≤ y.first ∨ y.first + y.pages ≤ x.first
  | [], _, _ => ⟨nofun, nofun⟩
  | x :: l, n, ⟨e, h⟩ => by
    obtain ⟨a, b⟩ := h.apart
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, true_or, true_and]
    exact ⟨⟨by omega, fun y m => by have := a y m; omega⟩, fun y m => .inr (.inl (e ▸ (a y m).1)),
      fun y m => ⟨.inr (.inr (e ▸ (a y m).1)), b y m⟩⟩
omit M in
theorem EndToEnd.sum [AddCommMonoid R] (f : ℕ → R) : ∀ {l n}, EndToEnd n l →
    ∑ i ∈ range (l.map (·.pages)).sum, f (n + i) = (l.map fun x => ∑ i ∈ range x.pages, f (x.first + i)).sum
  | [], _, _ => rfl
  | x :: l, n, ⟨e, h⟩ => by simp only [List.map_cons, List.sum_cons, sum_range_add, ← h.sum f, e, add_assoc]
/-- The sum over a lot's (card, unit, k < ks, page). -/
def Lot.rows [AddCommMonoid R] (x : Lot) (ks : ℕ) (f : (card unit k page : ℕ) → R) : R :=
  ∑ card ∈ range M.cards, ∑ unit ∈ range units, ∑ k ∈ range ks, ∑ page ∈ range x.pages, f card unit k page
def Lot.All (x : Lot) (P : (card unit page item : ℕ) → Prop) : Prop :=
  ∀ card < M.cards, ∀ unit < units, ∀ page < x.pages, ∀ item < 160, P card unit page item
namespace Sieve
variable (S : Sieve) (T : Tiling) (θ : Tabs 𝔽) (lot : Lot) (card unit k page item : ℕ)
structure Fine : Prop where
  wires : ∃ x, ∀ s < trials * lines, ∀ b, S.wires [s, b] = if b = wireOf buckets x s then 1 else 0
  picks : ∀ l, Bit (S.picks l)
  (room : units * S.ks * T.pages ≤ S.J1 * S.A) (bits : S.bits ≤ 128)
/-- The places that an item takes. -/
def takes : Finset ℕ :=
  {p ∈ range Chain.page | ∃ b < buckets, S.wires [lines * (item / 16) + p, b] = 1 ∧ S.picks [b, item / 16, item % 16] = 1}
/-- **The net's luck.** -/
def Catches [AddCommMonoid R] (v : ℕ → R) : Prop := (∀ item < 160, ∑ p ∈ S.takes item, v p = 0) → ∀ p < Chain.page, v p = 0
def row : ℕ := units * S.ks * lot.first + (lot.pages * (S.ks * unit + k) + page)
def bitAt (card row item b : ℕ) : 𝔽 := θ S.id [card, row / S.A, row % S.A, 128 * (item / 32) + 4 * (item % 32) + b / 32, b % 32]
abbrev bit := S.bitAt θ card (S.row lot unit k page) item
/-- A sum as the claim over p reads it, and as a number. -/
def value : 𝔽 := ∑ b ∈ range S.bits, 2 ^ b * S.bit θ lot card unit k page item b
def number : ℕ := ∑ b ∈ range S.bits, if S.bit θ lot card unit k page item b = 1 then 2 ^ b else 0
/-- What join shows of the vector v. -/
def Sums (onRows : (card unit k page : ℕ) → 𝔽) (v : ℕ → 𝔽) : Prop := ∀ item < 160, ∑ p ∈ S.takes item, v p =
  (T.lots.map fun x => x.rows S.ks fun card unit k page => onRows card unit k (x.first + page) * S.value θ x card unit k page item).sum
/-- **The power constraint.** -/
def Powers (log : ℕ → ZMod ell) (W : (card unit page place : ℕ) → Gf) : Prop := lot.All fun card unit page item =>
  ∏ p ∈ S.takes item, W card unit page p = .exp (∑ k ∈ range S.ks, S.number θ lot card unit k page item * log k)
/-- The table of the numbers n(card, unit, k, page of all, item). -/
def fill (n : (card unit k page item : ℕ) → ℕ) : Values := clip [M.cards - 1, S.J1 - 1, S.A - 1, 639, 31] fun l =>
  if ∃ x ∈ T.lots, ∃ unit < units, ∃ k < S.ks, ∃ page < x.pages, S.row x unit k page = S.A * l[1]! + l[2]! ∧
    (n l[0]! unit k (x.first + page) (l[3]! / 4)).testBit (32 * (l[3]! % 4) + l[4]!) then 1 else 0
variable {S T θ lot card unit k page item}
theorem value_eq (h : ∀ l, Bit (θ S.id l)) : S.value θ lot card unit k page item = S.number θ lot card unit k page item := by
  rw [number, Nat.cast_sum]; exact sum_congr rfl fun b _ => by unfold bit bitAt; rcases h _ with e | e <;> rw [e] <;> simp
theorem number_lt : S.number θ lot card unit k page item < 2 ^ S.bits :=
  (sum_le_sum fun _ _ => by split <;> simp).trans_lt (Nat.geomSum_lt le_rfl fun _ => mem_range.1)
theorem fill_bit (n l) : Bit (S.fill T n l) := by simp only [fill, clip]; split_ifs; exacts [.inr rfl, .inl rfl, .inl rfl]
theorem row_in (a : unit < units) (b : k < S.ks) (c : page < lot.pages) : S.row lot unit k page < units * S.ks * (lot.first + lot.pages) := by
  have : S.ks * unit + k + 1 ≤ units * S.ks := by nlinarith
  unfold row; nlinarith
theorem row_lt (ok : T.Ok) (fine : S.Fine T) (m : lot ∈ T.lots) (a : unit < units) (b : k < S.ks) (c : page < lot.pages) :
    S.row lot unit k page < S.J1 * S.A :=
  (row_in a b c).trans_le ((Nat.mul_le_mul_left _ (by simpa [Tiling.pages] using (ok.apart.1 _ m).2)).trans fine.room)
theorem number_fill (ok : T.Ok) (fine : S.Fine T) (m : lot ∈ T.lots) {n} (e : θ S.id = S.fill T n) (hk : k < S.ks) : lot.All
    fun card unit page item => S.number θ lot card unit k page item = n card unit k (lot.first + page) item % 2 ^ S.bits := by
  intro card a unit b page c item d
  have lt := row_lt ok fine m b hk c; have pos := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
  have two x : ∀ w, ∑ b ∈ range w, (if Nat.testBit x b then 2 ^ b else 0) = x % 2 ^ w := Nat.rec (by simp [Nat.mod_one]) fun w ih => by
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]; rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with e | e <;> simp [e]
  rw [← two]; refine sum_congr rfl fun j u => if_congr ?_ rfl rfl
  have := (mem_range.1 u).trans_le fine.bits
  rw [bit, bitAt, e, fill, clip_in _ (.cons (by omega) (.cons (Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul pos).2 lt))
    (.cons (Nat.le_sub_one_of_lt (Nat.mod_lt _ pos)) (.cons (by omega) (.cons (by omega) .nil)))))]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.div_add_mod, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  rw [show (128 * (item / 32) + 4 * (item % 32) + j / 32) / 4 = item by omega, show 32 * (_ % 4) + j % 32 = j by omega]
  refine ⟨fun ⟨y, m', unit', b', k', hk', page', c', r, z⟩ => ?_, fun z => ⟨_, m, _, b, _, hk, _, c, rfl, z⟩⟩
  have u := row_in b hk c; have u' := row_in b' hk' c'
  obtain rfl | o | o := ok.apart.2 _ m _ m'
  iterate 2 swap; · have := Nat.mul_le_mul_left (units * S.ks) o; unfold row at *; omega
  have split {n a b a' b' : ℕ} (x : b < n) (y : b' < n) (e : n * a + b = n * a' + b') : a = a' ∧ b = b' := by
    simpa [Nat.mul_add_div (Nat.zero_lt_of_lt x), Nat.div_eq_of_lt, Nat.mod_eq_of_lt, x, y] using
      And.intro (congrArg (· / n) e) (congrArg (· % n) e)
  obtain ⟨r', rfl⟩ := split c' c (Nat.add_left_cancel r); obtain ⟨rfl, rfl⟩ := split hk' hk r'; exact z
end Sieve
omit M in
theorem sum_lists [AddCommMonoid R] {α} (l : List α) (s : Finset ℕ) (f : α → ℕ → R) :
    (l.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (l.map (f · i)).sum := by induction l <;> simp [sum_add_distrib, *]
theorem Tiling.Ok.rows [AddCommMonoid R] {T : Tiling} (ok : T.Ok) (ks) (f : ℕ → ℕ → ℕ → ℕ → R) :
    T.rows ks f = (T.lots.map fun x => x.rows ks fun card unit k page => f card unit k (x.first + page)).sum := by
  simp only [Tiling.rows, Lot.rows, sum_lists _ (range M.cards), sum_lists _ (range units), sum_lists _ (range ks)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simpa [Tiling.pages] using ok.sum (f _ _ _)
end Readable.Chain
