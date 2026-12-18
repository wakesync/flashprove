-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From dyadic numbers and integers to residues modulo q. -/
import Prover.FloatsNumbers
import Modular.Late
import Dyadic.Size
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Finset
section
variable [Setting] {R S : Type} [CommRing R] [Halved R] [CommRing S] [Halved S] (φ : R →+* S)
theorem map_numberOf (w : List ℕ → R) (card) : φ (numberOf w card) = numberOf (φ <| w ·) card := by simp [numberOf, map_ofNat]
theorem map_cardSum (A) (x : List ℕ → R) (a b card) : φ (cardSum A x a b card) = cardSum A (φ <| x ·) a b card := by
  simp [cardSum, Dy.map_sumOn]
omit [Halved S] in
theorem cast_cells (x : LateSum.V) (z : Tabs ℤ) : (x.onCells (↑) z : ℤ) = x.onCells (R := S) (↑) (z · ·) := by simp [LateSum.V.onCells, Function.comp_def]
omit [Halved S] in
theorem cast_total (x : LateSum.V) (z words) : (x.total z words : S) = x.terms (R := S) (↑) (↑) (fun l => 2 ^ (64 * l)) (z · ·) (words · ·) +
    x.onCells (R := S) (↑) (z · ·) := by
  refine (Int.cast_add ..).trans (congrArg₂ _ ?_ (cast_cells ..))
  simp [LateSum.V.terms, Function.comp_def, Slab.entry, apply_ite (Int.cast (R := S))]
variable {y : Carried.V} {Θ : Tabs Dya} {card : ℕ}
theorem inRange_card (h : y.Fine) (lt : card < cardCount) : InRange (Function.update 0 y.x.axes.head! card) :=
  InRange.zero.update (h.card.2 ▸ lt)
theorem under_least {a : LeafV} (h : a.Under (2 ^ 126)) (l) : |(a l).valMinAbs| ≤ 2 ^ 126 := by
  have := h l
  rw [Int.abs_eq_natAbs, ZMod.valMinAbs_natAbs_eq_min]; exact_mod_cast (min_le_left ..).trans this.le
theorem tail_le (h : y.Fine) : volume y.x.axes.tail ≤ 2 ^ 60 - 1 := by
  have := h.size; have pos := (Dy.Atom.V.good_iff.1 h.good).1.axes
  cases e : y.x.axes with | nil => exact (h.card.1 e).elim | cons v l => ?_
  have := Nat.le_mul_of_pos_left (volume l) (pos v (by simp [e])).1
  simp only [e, volume, List.map_cons, List.prod_cons, List.tail_cons] at *; omega
open Dy in
theorem modest_gap (h : y.Fine) (small : ∀ i l, Modest 190 (Θ i l)) {w : List ℕ → ℤ} (short : ∀ l, |w l| < 2 ^ 127) (lt :
      card < cardCount)
    (size : Atom.size.V 32 y.x < 2 ^ 16) : Modest (Atom.size.V 32 y.x + 512) (y.sum Θ card - numberOf (R := Dya) (w ·) card) := by
  have a : Modest _ (y.sum Θ card) := Modest.sumOn (inRange_card h lt) (fun ξ r =>
        ((Modest.int (under_least h.a.2 _)).mul (.int (under_least h.b.2 _))).mul
    (modest_atom small _ h.good size _ (by
      simpa [sizes] using fun v m => r v ((Dy.Atom.V.good_iff.1 h.good).1.axes v m).1))) (tail_le h)
  have b : Modest _ (numberOf (fun l => (w l : Dya)) card) := Modest.range (s := 498) fun k lt => by
    have := Modest.scaled (s := 498) (k := 133) (m := w [card, k] * 2 ^ (72 * k)) (by
      rw [abs_mul, abs_pow, abs_two, show 498 + 133 = 127 + 72 * 7 from rfl, pow_add]; gcongr
      exacts [(short _).le, one_le_two, by omega]) (by omega)
    simpa using this
  have : (2 ^ 60 - 1).size = 60 ∧ (8).size = 4 := by decide
  exact ((a.mono (t := Atom.size.V 32 y.x + 511) (by omega)).sub (b.mono (by omega))).mono (by omega)
theorem wordAt_range (n k) : -2 ^ 72 ≤ wordAt n k ∧ wordAt n k < 2 ^ 72 := by
  unfold wordAt; generalize n / _ = m; split; · omega
  have := Int.le_bmod (x := m) (m := 2 ^ 73) (by simp); have := Int.bmod_lt (x := m) (m := 2 ^ 73) (by simp); omega
theorem wordAt_sum {n : ℤ} (h : |n| ≤ 2 ^ 575) : ∑ k ∈ range 8, wordAt n k * 2 ^ (72 * k) = n := by
  have low k : ∑ j ∈ range k, n / 2 ^ (72 * j) % 2 ^ 72 * 2 ^ (72 * j) + n / 2 ^ (72 * k) * 2 ^ (72 * k) = n := by
    induction k with | zero => simp | succ k ih => ?_
    rw [sum_range_succ, Nat.mul_succ, pow_add, ← Int.ediv_ediv_of_nonneg (by positivity)]
    linear_combination ih + 2 ^ (72 * k) * Int.emod_add_mul_ediv (n / 2 ^ (72 * k)) (2 ^ 72)
  have e : (2 : ℤ) ^ 575 = 2 ^ 71 * 2 ^ (72 * 7) := by rw [← pow_add]
  have a := Int.ediv_le_of_le_mul (by positivity) (e ▸ (abs_le.1 h).2)
  have b := Int.le_ediv_of_mul_le (a := -2 ^ 71) (b := n) (c := 2 ^ (72 * 7))
        (by positivity) (by rw [neg_mul, ← e]; exact (abs_le.1 h).1)
  rw [sum_range_succ, sum_congr rfl fun k m =>
        by rw [wordAt, if_pos (mem_range.1 m)], wordAt, if_neg (by omega), Int.bmod_eq_of_le, low] <;>
    generalize n / _ = m at * <;> omega
end
namespace Mod
variable [Setting] {θ θ' : Tabs F}
section
variable (h : ∀ i l, l.length ≠ 3 → θ i l = θ' i l)
include h
mutual
/-- Numbers beside the tables aren't read. -/
theorem val_beside : ∀ (a : Atom.V) is, a.val θ is = a.val θ' is
  | { axes, kind, parts, .. }, is => by
    rw [Atom.V.val, Atom.V.val, sumVal_beside axes parts]
    cases kind <;> simp [Kind.V.val, Grid.V.bit, h]
theorem sumVal_beside (free) : ∀ l η, sumVal θ free l η = sumVal θ' free l η
  | [], _ => by simp [sumVal]
  | t :: l, η => by rw [sumVal, sumVal, termVal_beside free t, sumVal_beside free l]
theorem termVal_beside (free) : ∀ (t : TermV) η, t.val θ free η = t.val θ' free η
  | ⟨c, fs⟩, η => by rw [TermOf.val, TermOf.val]; simp only [prodVal_beside fs]
theorem prodVal_beside : ∀ l η, prodVal θ l η = prodVal θ' l η
  | [], _ => by simp [prodVal]
  | f :: l, η => by rw [prodVal, prodVal, factorVal_beside f, prodVal_beside l]
theorem factorVal_beside : ∀ f η, factorVal θ f η = factorVal θ' f η
  | (a, vs), η => by rw [factorVal, factorVal, val_beside a]
end
end
local notation "φ" => Dya.into F
variable {Θ : Tabs Dya} {old words : Integers} {y : Readable.Carried.V} {card : ℕ} {z : Tabs ℤ}
theorem beside_off (i l) (h : l.length ≠ 3) : beside Θ old i l = Dy.tabsM Θ i l := if_neg h
theorem rule_beside (a : Dy.Tensor.V) (η) : a.toM.val (beside Θ old) η = φ (a.val Θ η) :=
  (sumVal_beside beside_off ..).trans (Dy.tensorVal_toM ..)
theorem sumOf_beside : sumOf y (beside Θ old) card = φ (y.sum Θ card) := by
  rw [Readable.Carried.V.sum, map_cardSum, sumOf]; congr 1; funext l; rw [val_beside beside_off, Dy.val_toM]
theorem kept_beside (n : Number) (i j) : kept (beside Θ old) n [i, j] = old n [i, j] := by simp [kept, beside]
theorem gap_beside : gap y card (beside Θ old) = φ (y.sum Θ card - numberOf (R := Dya) (old y.number ·) card) := by
  rw [gap, sumOf_beside, map_sub, map_numberOf]; simp only [numberOf, kept_beside, map_intCast]
theorem limbs_beside {W} (h : Limbs W Θ (z · ·)) : Limbs W (beside Θ old) (z · ·) :=
  ⟨fun i l e => by rw [beside_off _ _ (by omega), Dy.tabsM, h.1 i l e, map_intCast],
    fun w m n => by rw [beside_off _ _ (by simp), Dy.tabsM, h.2 w m]; split <;> simp [map_ofNat]⟩
open Classical in
/-- **The sum in the integers and modulo q.** -/
theorem congruent_iff {x : LateClaim.V} {returned : List Number} (q : x.q.raw = Setting.modulus)
    (back : ∀ y ∈ returned, ∀ i < cardCount, ∀ j < 8, words y [i, j] = old y [i, j]) (right : ∀ y ∈ x.out.carried, y.Right Θ words) :
    ∃ w : Number → Values, (∀ y, ∀ i < cardCount, ∀ j < 8, w y [i, j] = words y [i, j]) ∧ (∀ y ∈ returned, w y = kept (beside Θ old) y) ∧
      x.Carries (beside Θ old) w ∧
      (x.out.Congruent z words ↔ x.worth (z · ·) w = x.out.phi.res 0) := by
  let w (n : Number) (l) : F := if InBox l [cardCount, 8] then words n l else kept (beside Θ old) n l
  have at' n {i j} (a : i < cardCount) (b : j ∈ range 8) : w n [i, j] = words n [i, j] := if_pos (.cons a (.cons (mem_range.1 b) .nil))
  refine ⟨w, fun _ _ a _ b => at' _ a (mem_range.2 b), fun y m => funext fun l => ite_eq_right_iff.2 ?_, fun y m i lt => ?_, ?_⟩
  · rintro (_ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩); rw [kept_beside, back y m _ a _ b]
  · rw [sumOf_beside, ← right y m i lt, map_numberOf]; exact sum_congr rfl fun j b => by simp only [at' _ lt b, map_intCast]
  have : x.out.modulus = Setting.q := congrArg (KL.oddPart <| · [0]) q
  rw [LateSum.V.Congruent, this, ← ZMod.intCast_eq_intCast_iff, cast_total, Int.cast_natCast, LateClaim.V.worth]
  unfold LateSum.V.terms
  refine Eq.congr_left (congrArg₂ _ (congrArg (HAdd.hAdd _) (congrArg List.sum (List.map_congr_left fun _ _ => sum_congr rfl fun i a =>
    sum_congr rfl fun j b => ?_))) rfl)
  rw [at' _ (mem_range.1 a) b]
end Readable.Direct.Mod
