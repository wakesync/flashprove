-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysCurveSoft.lean: checks that curves follow exp and the sigmoid. -/
import KL.CurveFall
import KL.IntsScan
import KL.Soft
set_option compiler.extract_closed false
namespace KL.Says
open Ints Spec

export KL.Fall (fall falls fall_is falls_at under above under_le le_above ratio sigmoidLow sigmoidHigh turned low_le le_high)

/-! ## Hints -/
def least (holds : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k + 1, a, b => if a < b then let m := (a + b) / 2; if holds m then least holds k a m else least holds k (m + 1) b else b
/-- The middle of the units that serve values on runs of arguments. The curve grows with n at positive arguments if it falls. -/
def middle (most : ℕ) (runs : Array (Float × Float × Float)) (curve : Float → Float) (share bar : Float) (falling : Bool) : ℕ :=
  let fine (large : Bool) (n : ℕ) := let n := n.toFloat; runs.all fun (a, b, v) => let x := curve (a / n); let y := curve (b / n)
    if ((-a < b) == falling) == large then v - bar ≤ min x y + share * min x y else v + bar ≥ max x y - share * max x y
  (least (fine true) 64 64 most + least (!fine false ·) 64 64 most) / 2
def planes (c : Curve) (y : ℕ) (a b : ℤ) : Plane → ℤ := look y a b (c.gates.foldl (fun (n, g) f => (n + 1, if 2 ≤ f.val (look y a b g) then g ||| 2 ^ n else g)) (0, 0)).2
def lowest (c : Curve) (l : List Form) : ℕ := Curve.lowest { c with gates := l ++ c.gates }

/-! ## exp -/
/-- As IsExp, and small weights too are near exp, at the same unit. -/
def IsExpToTheTail (P : ℤ → ℤ) : Prop := ∃ n : ℝ, 64 ≤ n ∧ IsExpAt n P ∧ ∀ x : ℤ, 0 ≤ x → |P x / P 0 - Real.exp (-x / n)| ≤ Real.exp (-x / n) / 3 + 1 / 2 ^ 16
/-- The bar is in units of 2^-42. -/
def expSpan (top v : ℤ) (l h : ℕ) (bar : ℕ := 2 ^ 30) : Bool := 2 ^ 42 * v ≤ top * (4352 * l + bar) ∧ top * (3840 * h - bar) ≤ 2 ^ 42 * v
theorem exp_span {top v : ℤ} {l h bar : ℕ} {e : ℝ} (p : 0 < top) (s : expSpan top v l h bar) (a : l ≤ 2 ^ 30 * e) (b : 2 ^ 30 * e ≤ h) : |v / top - e| ≤ e / 16 + bar / 2 ^ 42 := by
  have p : (0 : ℝ) < top := by exact_mod_cast p
  have s : (2 : ℝ) ^ 42 * v ≤ top * (4352 * l + bar) ∧ (top : ℝ) * (3840 * h - bar) ≤ 2 ^ 42 * v := by exact_mod_cast of_decide_eq_true s
  have a := mul_le_mul_of_nonneg_left a p.le; have b := mul_le_mul_of_nonneg_left b p.le
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ p, div_le_iff₀ p]; constructor <;> linarith [s.1, s.2]
/-- Run y has the arguments from y g + 1 to (y + 1) g. From run N on the upper bound is that at infinity. -/
def expRun (n g N : ℕ) (top v : ℤ) (y : ℕ) (bar : ℕ := 2 ^ 30) : Bool := expSpan top v (if y < N then under n ((y + 1) * g) else 0) (above n (min y N * g)) bar
def expUnit (g : ℕ) (top : ℤ) (v : Array ℤ) : ℕ := max 64 <| middle (g * v.size) (v.mapIdx fun y v => ((y * g).toFloat, ((y + 1) * g).toFloat, Float.ofInt v / Float.ofInt top))
  (fun t => (-t).exp) (1 / 16) (1 / 4096) true
theorem run_ends {n g N : ℕ} (hg : 0 < g) (z : ℕ) : let y := min (z / g) N; let e := Real.exp (-((z + 1 : ℤ) : ℝ) / n)
    ((if y < N then under n ((y + 1) * g) else 0 : ℕ) : ℝ) ≤ 2 ^ 30 * e ∧ 2 ^ 30 * e ≤ above n (min y N * g) := by
  have a := Nat.div_mul_le_self z g; have b := Nat.lt_div_mul_add (a := z) hg
  dsimp only; rw [neg_div]; refine ⟨?_, le_above ?_⟩
  · split_ifs with l
    · rw [min_eq_left (by omega)]; refine under_le ?_; gcongr; rw [← Int.cast_natCast (R := ℝ) (_ * g)]; exact_mod_cast (by rw [add_mul]; omega : z + 1 ≤ (z / g + 1) * g)
    · simp only [Nat.cast_zero]; positivity
  · gcongr; have : min (min (z / g) N) N * g ≤ z / g * g := Nat.mul_le_mul_right _ (by omega)
    rw [← Int.cast_natCast (R := ℝ) (_ * g)]; exact_mod_cast (by omega : min (min (z / g) N) N * g ≤ z + 1)
theorem exp_at {P : ℤ → ℤ} {n g N bar : ℕ} (hg : 0 < g) (p : 0 < P 0) (h : ∀ x : ℕ, expRun n g N (P 0) (P (x + 1)) (min (x / g) N) bar) : IsExpAt n P (bar / 2 ^ 42) := by
  refine ⟨p, fun x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · rw [div_self (by exact_mod_cast p.ne')]; norm_num; positivity
  obtain ⟨z, rfl⟩ : ∃ z : ℕ, x = z + 1 := ⟨(x - 1).toNat, by omega⟩
  exact exp_span p (h z) (run_ends hg z).1 (run_ends hg z).2
theorem IsExpAt.exp {P} {n : ℕ} (h : IsExpAt n P ((2 ^ 30 : ℕ) / 2 ^ 42)) (hn : 64 ≤ n) : IsExp P := ⟨h.1, n, by exact_mod_cast hn, fun x m => (h.2 x m).trans_eq (by norm_num)⟩
theorem exp_runs {P : ℤ → ℤ} {n g N : ℕ} (hn : 64 ≤ n) (hg : 0 < g) (p : 0 < P 0) (h : ∀ x : ℕ, expRun n g N (P 0) (P (x + 1)) (min (x / g) N)) : IsExp P := (exp_at hg p h).exp hn
/-- With a choice of the unit, and a last step on the product. -/
def curveWith (test : ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → Bool) (unit : ℕ → ℤ → Array ℤ → ℕ) (last : ℤ → ℤ) (c : Curve) (a b : Form) : Bool := let free := lowest c [a, b]; let g := 2 ^ free; let N := 2 ^ (c.low - free)
  let both (p : Plane → ℤ) := last (a.val p * b.val p); let top := both (planes c ((N - 1) * g) 0 1)
  decide (c.ok ∧ c.skips free ∧ a.within free c.low c.gates.length ∧ b.within free c.low c.gates.length ∧ c.offset = -1 ∧ 0 < top ∧ N ≤ 2 ^ 18) &&
  run (look ((-1 / 2 ^ free % 2 ^ (c.low - free) : ℤ).toNat * g) 0 1) (both · == top) c.gates 0 0 &&
  let n := unit g top (((Array.range N).map fun y => both (planes c (y * g) 0 0)).push 0)
  (List.range N).all fun y => run (look (y * g) 0 0) (fun p => test n g N top (both p) y) c.gates 0 0 && run (look (y * g) 1 0) (fun p => test n g N top (both p) N) c.gates 0 0
def curveBy (unit : ℕ → ℤ → Array ℤ → ℕ) (last : ℤ → ℤ) (c : Curve) (a b : Form) (bar : ℕ := 2 ^ 30) : Bool := curveWith (expRun · · · · · · bar) unit last c a b
/-- All runs pass the test, at a unit that the hint gives. -/
def Runs (test : ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → Bool) (unit : ℕ → ℤ → Array ℤ → ℕ) (P : ℤ → ℤ) : Prop := ∃ g top v N, 0 < g ∧ 0 < P 0 ∧ ∀ x : ℕ, test (unit g top v) g N (P 0) (P (x + 1)) (min (x / g) N)
def curveOk (c : Curve) (a b : Form) : Bool := curveBy expUnit id c a b
theorem window {c : Curve} {free : ℕ} (h : c.skips free) (x : ℤ) : x / 2 ^ c.low = x / 2 ^ free / 2 ^ (c.low - free) ∧ (x / 2 ^ free % 2 ^ (c.low - free)).toNat < 2 ^ (c.low - free) :=
  ⟨by rw [Int.ediv_ediv_of_nonneg (two_pow_pos _).le, ← pow_add, Nat.add_sub_cancel' (of_decide_eq_true h).1],
    (Int.toNat_lt (Int.emod_nonneg _ (two_pow_pos _).ne')).2 (by exact_mod_cast Int.emod_lt_of_pos _ (two_pow_pos _))⟩
theorem curve_with {test unit last} {c : Curve} {a b : Form} (h : curveWith test unit last c a b) : Runs test unit fun x => last (c.value a x * c.value b x) := by
  simp only [curveWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨ok, s, wa, wb, o, p, -⟩, t⟩, r⟩ := h
  generalize lowest c [a, b] = free at *
  generalize last _ = top at p t r
  generalize hn : unit _ _ _ = n at r
  have neg : (-1 : ℤ) / 2 ^ c.low < 0 := Int.ediv_neg_of_neg_of_pos (by norm_num) (two_pow_pos _)
  obtain ⟨-, q, e, v⟩ := Curve.of_look (x := -1) ok s (by simpa only [Curve.at, Curve.plane, neg, neg.not_gt, if_true, if_false] using t)
  have e : last (c.value a 0 * c.value b 0) = top := by rw [Curve.value_eq, Curve.value_eq, o, zero_add, v a wa, v b wb]; exact eq_of_beq e
  refine ⟨_, _, _, 2 ^ (c.low - free), Nat.two_pow_pos free, p.trans_eq e.symm, fun x => hn ▸ (?_ : test n _ _ _ _ _ = true)⟩
  simp only [e]; simp only [Curve.value_eq, o, add_neg_cancel_right]
  obtain ⟨w, l⟩ := window s x
  by_cases i : x / 2 ^ free < 2 ^ (c.low - free)
  · have y : ((x : ℤ) / 2 ^ free % 2 ^ (c.low - free)).toNat = x / 2 ^ free := by norm_cast; exact Nat.mod_eq_of_lt i
    have z : (x : ℤ) / 2 ^ c.low = 0 := by rw [w]; norm_cast; exact Nat.div_eq_of_lt i
    obtain ⟨-, q, e, v⟩ := Curve.of_look (x := x) ok s (by simpa only [Curve.at, Curve.plane, z, lt_irrefl, if_false] using (r _ l).1)
    rwa [v a wa, v b wb, min_eq_left i.le, ← y]
  · have z : 0 < (x : ℤ) / 2 ^ c.low := by rw [w]; norm_cast; exact Nat.div_pos (not_lt.1 i) (Nat.two_pow_pos _)
    obtain ⟨-, q, e, v⟩ := Curve.of_look (x := x) ok s (by simpa only [Curve.at, Curve.plane, z, z.not_gt, if_true, if_false] using (r _ l).2)
    rwa [v a wa, v b wb, min_eq_right (not_lt.1 i)]
theorem curve_by {unit last bar} {c : Curve} {a b : Form} (h : curveBy unit last c a b bar) : ∃ g top v, IsExpAt (unit g top v) (fun x => last (c.value a x * c.value b x)) (bar / 2 ^ 42) :=
  let ⟨_, _, _, _, g, p, k⟩ := curve_with h; ⟨_, _, _, exp_at g p k⟩
theorem curve_of {c : Curve} {a b : Form} (h : curveOk c a b) : IsExp fun x => c.value a x * c.value b x := let ⟨_, _, _, h⟩ := curve_by h; h.exp (le_max_left _ _)
def cellAt (c : Cells) (y : ℕ) : ℤ := c.units[y / 64]?.elim 0 fun u => c.stepAt u.1 * c.factorAt u.1 (y % 64 + 64 * u.2) 0
def cellsWith (test : ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → Bool) (c : Cells) : Bool := let g := 2 ^ (c.cell - 6); let N := 64 * c.units.length; let top := c.step 0 * c.factor 0
  let n := expUnit g top ((Array.range (N + 1)).map (cellAt c))
  decide (6 ≤ c.cell ∧ 0 < top ∧ c.stepAt 0 = 0) && (List.range (N + 1)).all fun y => test n g N top (cellAt c y) y
theorem cells_with {test} {c : Cells} (h : cellsWith test c) : Runs test expUnit fun x => c.step x * c.factor x := by
  simp only [cellsWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨l, p, z⟩, r⟩ := h
  generalize hn : expUnit _ _ _ = n at r
  refine ⟨_, _, _, 64 * c.units.length, Nat.two_pow_pos (c.cell - 6), p, fun x => hn ▸ (?_ : test n _ _ _ _ _ = true)⟩
  convert r _ (Nat.lt_succ_of_le (min_le_right _ _)) using 2
  have e : 2 ^ c.cell = 2 ^ (c.cell - 6) * 64 := by rw [show 64 = 2 ^ 6 from rfl, ← pow_add, Nat.sub_add_cancel l]
  have u : c.unit (x + 1) = c.units[x / 2 ^ (c.cell - 6) / 64]? := by rw [Cells.unit, add_sub_cancel_right, Nat.div_div_eq_div_mul, ← e]; norm_cast
  simp only [Cells.step, Cells.factor, Cells.code, Cells.gap, u, cellAt, add_sub_cancel_right, show (x : ℤ) + 1 ≠ 0 by omega, if_false]
  rcases lt_or_ge (x / 2 ^ (c.cell - 6)) (64 * c.units.length) with i | i
  · rw [min_eq_left i.le, List.getElem?_eq_getElem (by omega)]; simp only [Option.elim]; congr 2; norm_cast
    rw [e, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.mod_mul_right_div_self]
  · rw [min_eq_right i, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; simp [z]
def cellsOk : Cells → Bool := cellsWith (expRun · · · · · ·)
def softWith (test : ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → Bool) (A : Ten.Soft) : Bool := A.cells.elim (curveWith test expUnit id A.exp A.coarse A.fine) (cellsWith test)
theorem soft_with {test} {A : Ten.Soft} (h : softWith test A) : Runs test expUnit A.weight := by
  unfold softWith Ten.Soft.weight Ten.Soft.step Ten.Soft.factor at *
  cases e : A.cells <;> rw [e] at h
  exacts [curve_with h, cells_with h]
def expOk : Ten.Soft → Bool := softWith (expRun · · · · · ·)
theorem exp_of {A : Ten.Soft} (h : expOk A) : IsExp A.weight := let ⟨_, _, _, _, g, p, k⟩ := soft_with h; exp_runs (le_max_left _ _) g p k
def tailSpan (top v : ℤ) (l h : ℕ) : Bool := 3 * 2 ^ 30 * v ≤ top * (4 * l + 3 * 2 ^ 14) ∧ top * (2 * h - 3 * 2 ^ 14) ≤ 3 * 2 ^ 30 * v
def tailOk : Ten.Soft → Bool := softWith fun n g N top v y => expRun n g N top v y && tailSpan top v (if y < N then under n ((y + 1) * g) else 0) (above n (min y N * g))
theorem tail_span {top v : ℤ} {l h : ℕ} {e : ℝ} (p : 0 < top) (s : tailSpan top v l h) (a : l ≤ 2 ^ 30 * e) (b : 2 ^ 30 * e ≤ h) : |v / top - e| ≤ e / 3 + 1 / 2 ^ 16 := by
  have p : (0 : ℝ) < top := by exact_mod_cast p
  have s : (3 : ℝ) * 2 ^ 30 * v ≤ top * (4 * l + 3 * 2 ^ 14) ∧ (top : ℝ) * (2 * h - 3 * 2 ^ 14) ≤ 3 * 2 ^ 30 * v := by exact_mod_cast of_decide_eq_true s
  have a := mul_le_mul_of_nonneg_left a p.le; have b := mul_le_mul_of_nonneg_left b p.le
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ p, div_le_iff₀ p]; constructor <;> linarith [s.1, s.2]
theorem tail_of {A : Ten.Soft} (h : tailOk A) : IsExpToTheTail A.weight := by
  obtain ⟨_, _, _, _, g, p, k⟩ := soft_with h; simp only [Bool.and_eq_true, forall_and] at k
  refine ⟨_, by exact_mod_cast le_max_left 64 _, (exp_at g p k.1).imp_right fun u x m => (u x m).trans_eq (by norm_num), fun x hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · rw [div_self (by exact_mod_cast p.ne')]; norm_num
  obtain ⟨z, rfl⟩ : ∃ z : ℕ, x = z + 1 := ⟨(x - 1).toNat, by omega⟩
  exact tail_span p (k.2 z) (run_ends g z).1 (run_ends g z).2
def powerOk (_ : Unit) : Bool := curveOk Ints.exp coarse fine
theorem power_of (h : powerOk ()) : IsExp power := curve_of h

/-! ## The sigmoid, in units of 2^-30 -/
def shareSpan (bits : ℕ) (v l h : ℤ) : Bool := 2 ^ 30 * v ≤ 2 ^ bits * (l + 2 ^ 23) ∧ 2 ^ bits * (h - 2 ^ 23) ≤ 2 ^ 30 * v
theorem share_span {bits v l h} {e : ℝ} (s : shareSpan bits v l h) (a : l ≤ 2 ^ 30 * e) (b : 2 ^ 30 * e ≤ h) : |v / 2 ^ bits - e| ≤ 1 / 128 := by
  have p : (0 : ℝ) < 2 ^ bits := by positivity
  have s : (2 : ℝ) ^ 30 * v ≤ 2 ^ bits * (l + 2 ^ 23) ∧ (2 : ℝ) ^ bits * (h - 2 ^ 23) ≤ 2 ^ 30 * v := by exact_mod_cast of_decide_eq_true s
  have a := mul_le_mul_of_nonneg_left a p.le; have b := mul_le_mul_of_nonneg_left b p.le
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ p, div_le_iff₀ p]; constructor <;> linarith [s.1, s.2]
theorem sigmoid_range (t : ℝ) : ((0 : ℤ) : ℝ) ≤ 2 ^ 30 * (1 / (1 + Real.exp t)) ∧ 2 ^ 30 * (1 / (1 + Real.exp t)) ≤ ((2 ^ 30 : ℤ) : ℝ) := by
  have := Real.exp_pos t; have : 1 / (1 + Real.exp t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  exact ⟨by push_cast; positivity, by push_cast; linarith⟩
def shareUnit (most bits : ℕ) (runs : Array (ℤ × ℤ × ℤ)) : ℕ := max 64 <| middle most (runs.map fun (a, b, v) => (Float.ofInt a, Float.ofInt b, (Float.ofInt v).scaleB (-bits)))
  (fun t => let e := t.exp; e / (e + (t - t).exp)) 0 (1 / 128) false
def sigmoidOk (c : Curve) (f : Form) (bits : ℕ) : Bool := let free := lowest c [f]; let g := 2 ^ free; let N := 2 ^ (c.low - free); let x (y : ℕ) : ℤ := y * 2 ^ free - c.offset
  decide (c.ok ∧ c.skips free ∧ f.within free c.low c.gates.length ∧ N ≤ 2 ^ 18) &&
  let n := shareUnit (2 ^ c.low) bits ((Array.range (N / 7)).map fun y => (x (7 * y), x (7 * y + 1), f.val (planes c (7 * y * g) 0 0))); let l := sigmoidLow n (x N); let h := sigmoidHigh n (x 0)
  (List.range N).all fun y => run (look (y * g) 0 0) (fun p => shareSpan bits (f.val p) (sigmoidLow n (x y)) (sigmoidHigh n (x (y + 1)))) c.gates 0 0 &&
    run (look (y * g) 1 0) (fun p => shareSpan bits (f.val p) l (2 ^ 30)) c.gates 0 0 && run (look (y * g) 0 1) (fun p => shareSpan bits (f.val p) 0 h) c.gates 0 0
theorem sigmoid_of {c : Curve} {f : Form} {bits : ℕ} (h : sigmoidOk c f bits) : IsSigmoid bits (c.value f) := by
  simp only [sigmoidOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨ok, s, wf, -⟩, r⟩ := h
  generalize lowest c [f] = free at *
  generalize hn : shareUnit _ _ _ = n at r
  have n64 : (64 : ℝ) ≤ n := by rw [← hn]; exact_mod_cast le_max_left _ _
  refine ⟨n, n64, fun x => ?_⟩
  have m {a b : ℤ} (h : a ≤ b) : (a : ℝ) / n ≤ b / n := by gcongr
  obtain ⟨w, l⟩ := window s (x + c.offset); have r := r _ l
  have p := two_pow_pos c.low; have p' := two_pow_pos free
  rw [Curve.value_eq, neg_div]
  rcases lt_trichotomy ((x + c.offset) / 2 ^ c.low) 0 with z | z | z
  · obtain ⟨-, q, e, v⟩ := Curve.of_look (x := x + c.offset) ok s (by simpa only [Curve.at, Curve.plane, z, z.not_gt, if_true, if_false] using r.2)
    have : x + c.offset < 0 := by by_contra k; exact z.not_ge (Int.ediv_nonneg (not_lt.1 k) p.le)
    rw [v f wf]; exact share_span e (sigmoid_range _).1 (le_high (m (by push_cast; omega)))
  · obtain ⟨-, q, e, v⟩ := Curve.of_look (x := x + c.offset) ok s (by simpa only [Curve.at, Curve.plane, z, lt_irrefl, if_false] using r.1.1)
    have y : (((x + c.offset) / 2 ^ free % 2 ^ (c.low - free)).toNat : ℤ) = (x + c.offset) / 2 ^ free := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (two_pow_pos _).ne'), Int.emod_def, ← w, z]; simp
    have a := Int.ediv_mul_le (x + c.offset) p'.ne'; have b := Int.lt_ediv_add_one_mul_self (x + c.offset) p'
    rw [v f wf]; exact share_span e (low_le (m (by rw [y]; omega))) (le_high (m (by push_cast; rw [y]; omega)))
  · obtain ⟨-, q, e, v⟩ := Curve.of_look (x := x + c.offset) ok s (by simpa only [Curve.at, Curve.plane, z, z.not_gt, if_true, if_false] using r.1.2)
    have := (Int.le_ediv_iff_mul_le p).1 z
    rw [v f wf]; refine share_span e (low_le (m ?_)) (sigmoid_range _).2
    push_cast; rw [← pow_add, Nat.sub_add_cancel (of_decide_eq_true s).1]; omega
end KL.Says
