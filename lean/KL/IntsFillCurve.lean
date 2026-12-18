-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsFillCurve.lean: every argument of a curve has a setting, and the ranges of the curves' values. -/
import KL.IntsAttend
import KL.IntsRun
import KL.NemFillKit
namespace KL.Ints
open Finset Function Spec Nemotron
variable {c : Curve} {x : ℤ}

def Plane.from (free : ℕ) : Plane → Bool | .low i => free ≤ i | _ => true
def Form.within (f : Form) (free low n : ℕ) : Bool := f.2.all fun q => q.1.under low n ∧ q.1.from free
abbrev Curve.at (c : Curve) (x : ℤ) : Plane → ℤ := c.plane x (c.gate x c.gates.length)
/-- Every gate's form lies in 0..3. -/
def Curve.Gated (c : Curve) (x : ℤ) : Prop := ∀ k < c.gates.length, 0 ≤ (c.gates.getD k default).val (c.at x) ∧ (c.gates.getD k default).val (c.at x) ≤ 3
theorem Curve.of_run (ok : c.ok) {free last} (hl : c.low = free + 10) (r : ∀ k < c.gates.length, (c.gates.getD k default).within free c.low k)
    (h : run (look ((x / 2 ^ free % 1024).toNat * 2 ^ free) (c.at x .above) (c.at x .below)) last c.gates 0 0) :
    c.Gated x ∧ ∃ p, last p ∧ ∀ f : Form, f.within free c.low c.gates.length → f.val (c.at x) = f.val p := by
  generalize hy : (x / 2 ^ free % 1024).toNat = y at h
  have same {g n} (hg : ∀ k < n, c.at x (.gate k) = if g.testBit k then 1 else 0) (f : Form) (hf : f.within free c.low n) : f.val (c.at x) = f.val (look (y * 2 ^ free) (c.at x .above) (c.at x .below) g) := by
    refine congrArg (f.1 + List.sum ·) (List.map_congr_left fun q m => congrArg _ ?_)
    have := List.all_eq_true.1 hf q m
    rcases q with ⟨k | _ | _ | k, _⟩ <;> simp only [Plane.under, Plane.from, decide_eq_true_eq, and_true] at this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le this.2
      have : j < 10 := by omega
      simp only [Curve.at, Curve.plane, look, ← bit_div, Nat.testBit_mul_two_pow, Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
      simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, bit]; interval_cases j <;> omega
    exacts [rfl, rfl, hg k this]
  suffices H : ∀ fs n g, c.gates.drop n = fs → n ≤ c.gates.length → (∀ k < n, c.at x (.gate k) = if g.testBit k then 1 else 0) → (∀ k, n ≤ k → g.testBit k = false) →
      run (look (y * 2 ^ free) (c.at x .above) (c.at x .below)) last fs n g → (∀ k < c.gates.length, n ≤ k → 0 ≤ (c.gates.getD k default).val (c.at x) ∧ (c.gates.getD k default).val (c.at x) ≤ 3) ∧
      ∃ p, last p ∧ ∀ f : Form, f.within free c.low c.gates.length → f.val (c.at x) = f.val p from (H _ 0 0 rfl (by omega) (by simp) (by simp) h).imp_left fun a k m => a k m (by omega)
  intro fs; induction fs with
  | nil => intro n g d le hg _ h; obtain rfl := le.antisymm (List.drop_eq_nil_iff.1 d); exact ⟨by omega, _, h, same hg⟩
  | cons f fs ih =>
    intro n g d _ hg z h
    have lt : n < c.gates.length := by by_contra q; rw [List.drop_eq_nil_iff.2 (by omega)] at d; cases d
    rw [List.drop_eq_getElem_cons lt, List.cons.injEq, ← List.getD_eq_getElem _ default] at d
    have e : c.at x (.gate n) = (c.gates.getD n default).val (c.at x) / 2 := Curve.gate_eq ok x lt
    rw [run, ← d.1, ← same hg _ (r n lt)] at h
    have step (g') (h1 : ∀ k ≠ n, g'.testBit k = g.testBit k) (h2 : c.at x (.gate n) = if g'.testBit n then 1 else 0) (h3) (h) :=
      (ih (n + 1) g' d.2 lt (fun k m => if q : k = n then q ▸ h2 else by rw [h1 k q, hg k (by omega)]) (fun k m => by rw [h1 k (by omega), z k (by omega)]) h).imp_left
        fun a k (m : k < c.gates.length) (m' : n ≤ k) => if q : n = k then q ▸ h3 else a k m (by omega)
    split at h
    iterate 2 exact step g (fun _ _ => rfl) (by rw [z n le_rfl, if_neg nofun]; omega) (by omega) h
    iterate 2 exact step _ (fun k q => by simp [Nat.testBit_two_pow_of_ne q.symm]) (by rw [if_pos (by simp)]; omega) (by omega) h
    cases h
theorem exp_range (h : 0 ≤ x) : exp.Gated (x + -1) ∧ (0 ≤ exp.value coarse x ∧ exp.value coarse x ≤ 16384) ∧ (0 ≤ exp.value fine x ∧ exp.value fine x ≤ 505) ∧ (x = 0 → power x = 16384 * 504) := by
  have b := bit_bits (x + -1) 12 11 (by omega)
  have f : exp.value fine x = -1 * bit (x + -1) 11 + (tail fine 1).val (exp.at (x + -1)) := add_left_comm ..
  have y := exp_runs ((x + -1) / 2 ^ 12 % 1024).toNat (by omega)
  have c : exp.value coarse x = coarse.val (exp.at (x + -1)) := rfl
  have R {last} := Curve.of_run (x := x + -1) (free := 12) (last := last) exp_ok rfl (by decide +kernel)
  rw [power, f, c]
  rcases h.eq_or_lt with rfl | h
  · obtain ⟨g, p, l, v⟩ := R exp_top
    rw [v _ (by decide), v _ (by decide), (of_decide_eq_true l).1, (of_decide_eq_true l).2]; exact ⟨g, by decide⟩
  · obtain ⟨g, p, l, v⟩ := R (last := expLast) (by simp only [Curve.at, Curve.plane, show exp.low = 22 from rfl]; split_ifs; exacts [by omega, y.2, by omega, y.1])
    have := of_decide_eq_true l
    rw [v _ (by decide), v _ (by decide)]; exact ⟨g, by omega⟩
theorem power_range (h : 0 ≤ x) : 0 ≤ power x ∧ power x ≤ 16384 * 505 := have ⟨_, a, b, _⟩ := exp_range h; ⟨mul_nonneg a.1 b.1, mul_le_mul a.2 b.2 b.1 (by omega)⟩
theorem sigmoid_range (x : ℤ) : sigmoid.Gated (x + 2147483648) ∧ 0 ≤ sigmoid.value share x ∧ sigmoid.value share x ≤ 2048 := by
  have := bit_bits (x + 2147483648) 22 20 (by omega); have := bit_bits (x + 2147483648) 22 21 (by omega)
  have f : sigmoid.value share x = 1 * bit (x + 2147483648) 20 + (2 * bit (x + 2147483648) 21 + (tail share 2).val (sigmoid.at (x + 2147483648))) := (add_left_comm ..).trans (congrArg _ (add_left_comm ..))
  obtain ⟨g, p, l, v⟩ := Curve.of_run (x := x + 2147483648) (free := 22) (last := shareLast) sigmoid_ok rfl (by decide +kernel) (by
    simp only [Curve.at, Curve.plane]; split_ifs; exacts [by omega, sigmoid_above _ (by omega), sigmoid_below _ (by omega), sigmoid_within _ (by omega)])
  have := of_decide_eq_true l
  rw [f, v _ (by decide)]; exact ⟨g, by omega⟩

variable {W : World} {e : Env} {t : Cell} {b : ℕ → ℤ}
def singles (n : ℕ) (g : ℕ → ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := (List.range n).map (fun k => (1, g k)) ++ l
theorem spells_singles {n g l f} (h : Spells b f (singles n g l)) (hg : Bits g n) : (∀ k < n, b (f + k) = g k) ∧ Spells b (f + n) l := by
  induction n generalizing l with
  | zero => exact ⟨by omega, h⟩
  | succ n ih =>
    have := ih (l := (1, g n) :: l) (by simpa [singles, List.range_succ] using h) fun k _ => hg k (by omega)
    have q := hg n (by omega)
    exact ⟨Nat.forall_lt_succ_right.2 ⟨this.1, spell_one.symm.trans (this.2.1 (by omega) (by dsimp only; omega))⟩, this.2.2⟩
/-- The fields that lay x, which has the offset. -/
def Placed.fields (c : Placed) (x : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := (c.low, x % 2 ^ c.low) :: (1, c.at x .above) :: (1, c.at x .below) ::
  (c.far, max (x / 2 ^ c.low - 1) 0) :: (c.under, max (-(x / 2 ^ c.low) - 1) 0) :: singles c.gates.length (c.gate x c.gates.length) l
theorem Placed.fill {c : Placed} {l} (ok : c.ok) (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) c.first (c.fields (x + c.offset) l)) (g : c.Gated (x + c.offset))
    (h1 : (x + c.offset) / 2 ^ c.low ≤ 2 ^ c.far) (h2 : -2 ^ c.under ≤ (x + c.offset) / 2 ^ c.low) : Zero (c.rules t) W e ∧ (c.argument t).val W e = x ∧ Spells (t.bits W e) c.last l := by
  generalize hy : x + c.offset = y at *
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := s
  have p := two_pow_pos c.low; have := two_pow_pos c.far; have := two_pow_pos c.under
  have q := Int.mul_ediv_add_emod y (2 ^ c.low)
  simp only [Curve.at, Curve.plane, spell_one, show c.first + c.low + 1 + 1 = c.first + c.low + 2 from rfl] at s1 s2 s3 s4 s5 s6
  replace s1 := s1 (Int.emod_nonneg _ p.ne') (Int.emod_lt_of_pos _ p); replace s2 := s2 (by omega) (by omega); replace s3 := s3 (by omega) (by omega)
  replace s4 := s4 (by omega) (by omega); replace s5 := s5 (by omega) (by omega)
  have ge (k) (m : k < c.gates.length) : c.gate y c.gates.length k = (c.gates.getD k default).val (c.at y) / 2 := Curve.gate_eq ok y m
  obtain ⟨s6, s7⟩ := spells_singles s6 fun k m => by have := g k m; rw [ge k m]; omega
  refine ⟨?_, ?_, s7⟩
  · simp only [Placed.rules, zero_append]
    refine ⟨⟨dvd_of ?_, dvd_of ?_⟩, dvd_of (List.forall_mem_map.2 fun k m => ?_)⟩
    · simp [Placed.place, Placed.overOf, s2, s3, s4]; omega
    · split_ifs <;> simp [Placed.place, Placed.underOf, s3, s5]; omega
    have m := List.mem_range.1 m; have := g k m
    have v : (c.form t (c.gates.getD k default)).val W e = (c.gates.getD k default).val (c.at y) := (Placed.val_form _).trans (Form.congr (of_decide_eq_true ok k m).1 fun q u => by
      cases q <;> simp only [Plane.under, decide_eq_true_eq] at u
      exacts [(h _).bit (y := y / 2 ^ c.low) (by rw [s1]; linarith) u le_rfl, s2, s3, s6 _ (by omega)])
    simp only [Ex.val_mul, Ex.val_sub, v, Ex.val_ofNat, Ex.val_one, Cell.val_plane, Placed.place, s6 k m, ge k m, mul_eq_zero]; omega
  · values [Placed.argument, Placed.place, Placed.overOf, Placed.underOf, s1, s2, s3, s4, s5]
    rw [show (_ : ℤ) + max _ _ - _ - _ = y / 2 ^ c.low by omega]; omega
end KL.Ints
