-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From bands to tiles and cells. -/
import Chain.Lows
import Chain.Tiling
import Chain.Nets
noncomputable section
open scoped Classical
namespace Readable.Chain
open Direct Finset Model
variable [M : Far] {R : Type} [CommRing R] (T : Tiling) (low : Pair → ℕ → ℕ) (limbs : Values) (card unit k : ℕ)
def uOfCell (page place : ℕ) : ℕ :=
  (T.tiles[perPage * page + place / g]?.join).elim 0 fun q => byRows low limbs card unit k q.1 (g * q.2 + place % g)
/-- Row i of a lot counts (card, unit, k, page). -/
def uOfRow (lot i : ℕ) : ℕ → ℕ := let x := T.lots[lot]!; let n := i / x.pages
  uOfCell T low limbs (n / 3 / units) (n / 3 % units) (n % 3) (x.first + i % x.pages)
def uOfLots (lows : Tabs Direct.F → Values) (θ : Tabs Direct.F) : Values := fun l =>
  if l.length = 4 then uOfRow T (lowOf (lows (onlyBits θ))) limbs l[0]! l[1]! l[2]! else 0
variable {T low limbs card unit k} {P : Pairs}
theorem cell_eq {page place} : uOfCell T P.low limbs card unit k page place = P.u T card unit k page place limbs := by
  unfold uOfCell Pairs.u Tiling.pair; cases (T.tiles[perPage * page + place / g]?.join) <;> simp [byRows]
theorem sum_low (x) : ∑ j ∈ range curves.flatten.length, P.low x j ≤ largest KL.Far.curve := by
  by_cases h : ∃ j, P.low x j ≠ 0; swap; · simp_all
  obtain ⟨j, h⟩ := h
  refine (sum_le_sum fun i _ => (?_ : _ ≤ if i = j then P.low x j else 0)).trans ((sum_ite_eq' ..).trans_le (by split; exacts [P.low_le .., zero_le]))
  split; · simp [*]
  revert h; unfold Pairs.low; split; swap; · simp
  cases P.label x 0 <;> simp only [Option.elim] <;> (try split_ifs) <;> first | omega | simp
theorem cell_le (small : ∀ l, (limbs l).val < 2 ^ 42) {page place} : uOfCell T P.low limbs card unit k page place ≤ g * largest KL.Far.curve * 2 ^ 42 := by
  unfold uOfCell; cases (T.tiles[perPage * page + place / g]?.join); · simp
  refine (sum_le_card_nsmul (range g) _ (2 ^ 42 * largest KL.Far.curve) fun m _ => ?_).trans_eq (by rw [card_range, mul_comm (2 ^ 42), mul_assoc]; rfl)
  exact (sum_le_sum fun j _ => Nat.mul_le_mul_right _ (small _).le).trans ((mul_sum ..).symm.trans_le (Nat.mul_le_mul_left _ (sum_low _)))
omit M in
theorem onlyBits_congr {R} [One R] {θ θ' : Tabs R} {i} (e : θ i = θ' i) : onlyBits θ i = onlyBits θ' i := by unfold onlyBits; rw [e]
omit M in
theorem onlyBits_iff {R S} [One R] [One S] {θ : Tabs R} {θ' : Tabs S} {i} (e : ∀ l, l.length = 5 → (θ i l = 1 ↔ θ' i l = 1)) :
    onlyBits θ i = onlyBits θ' i := funext fun l => if_congr (and_congr_right (e l)) rfl rfl
omit M in
theorem split {n a b : ℕ} (x : b < n) : (n * a + b) / n = a ∧ (n * a + b) % n = b := by
  simp [Nat.mul_add_div (Nat.zero_lt_of_lt x), Nat.div_eq_of_lt, Nat.mod_eq_of_lt, x]
theorem cell_at {page t j} (lt : j < g) : uOfCell T low limbs card unit k page (g * t + j) =
    (T.tiles[perPage * page + t]?.join).elim 0 fun q => byRows low limbs card unit k q.1 (g * q.2 + j) := by simp only [uOfCell, split lt]
theorem byRows_off {a b j} (lt : j < g) (off : (a, b) ∉ tileGroups.flatten) : byRows P.low limbs card unit k a (g * b + j) = 0 :=
  sum_eq_zero fun m u => sum_eq_zero fun _ _ => by
    rw [Pairs.low, if_neg fun h => off (by simpa only [Pair.Tiled, split lt, split (mem_range.1 u)] using h.1.1), mul_zero]
theorem tiles_nodup : (tileGroups.flatten).Nodup := by
  have := List.Nodup.product (List.nodup_range (n := bands)) (List.nodup_range (n := bands))
  simp only [tileGroups, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact (this.filter _).append (this.filter _) fun (a, b) u v => by simp at u v; omega
omit M in
theorem sum_somes {α} (f : α → R) : ∀ l : List (Option α), ∑ t ∈ range l.length, (l[t]?.join).elim 0 f = (l.reduceOption.map f).sum
  | [] => rfl
  | x :: l => by rw [List.length_cons, sum_range_succ']; cases x <;> simp [sum_somes f l, add_comm]
/-- Every tile lies once. -/
theorem Tiling.Tiles.sum (h : T.Tiles) (f : ℕ × ℕ → R) (off : ∀ q ∉ tileGroups.flatten, f q = 0) :
    ∑ a ∈ range bands, ∑ b ∈ range bands, f (a, b) = (T.lots.map fun x => ∑ page ∈ range x.pages, ∑ tile ∈ range perPage,
      (T.tiles[perPage * (x.first + page) + tile]?.join).elim 0 f).sum := by
  rw [← h.ok.sum fun page => ∑ tile ∈ range perPage, (T.tiles[perPage * page + tile]?.join).elim 0 f, ← sum_product',
    ← sum_subset (s₁ := tileGroups.flatten.toFinset) (fun q m => by simpa using tiled_lt (List.mem_toFinset.1 m)) fun q _ m => off q (by simpa using m),
    List.sum_toFinset _ tiles_nodup, ← h.all, ← sum_somes, h.length, mul_comm, KL.sum_range_mul]
  simp [Tiling.pages]
theorem Tiling.Tiles.lt (h : T.Tiles) {x} (m : x ∈ T.lots) {page tile} (a : page < x.pages) (b : tile < perPage) :
    perPage * (x.first + page) + tile < T.tiles.length := by
  have := (h.ok.apart.1 x m).2; rw [h.length, Tiling.pages]; nlinarith
/-- The rows of a lot. -/
theorem sum_rows {lot} (f : ℕ → R) (z : (ℕ → ℕ) → R) : let x := T.lots[lot]!
    ∑ i ∈ range [M.cards, units, 3, x.pages].prod, f i * z (uOfRow T low limbs lot i) = x.rows 3 fun card unit k page =>
      f (x.pages * (3 * (units * card + unit) + k) + page) * z (uOfCell T low limbs card unit k (x.first + page)) := by
  intro x
  rw [show [M.cards, units, 3, x.pages].prod = M.cards * units * 3 * x.pages by simp [mul_assoc], KL.sum_range_mul, KL.sum_range_mul, KL.sum_range_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ c => ?_
  rw [mem_range] at a b c; simp only [uOfRow, x, split a, split b, split c]
end Readable.Chain
