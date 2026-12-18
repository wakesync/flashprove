-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Tables.lean is sound. -/
import FV.Lower.Tables
import FV.Sound.Sum
import FV.Sound.Solve
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}
namespace Tables
open Op.Table (weight)

noncomputable def Row.val (R : Base) (ν : Values) (y : Row) (i : ℕ) : (R.on ν).K := (ν y.r).tab (R.on ν) (y.place + i)
noncomputable def weighs (R : Base) (ν : Values) (i : ℕ) (set : Bool) : Option Weight → (R.on ν).K
  | none => 1 | some w => weight w.eq (w.val R ν i) set
/-- The product over the bits of x, in row i. -/
noncomputable def overBits (R : Base) (ν : Values) (i : ℕ) : Weights → ℤ → (R.on ν).K
  | [], _ => 1 | w :: ws, x => weighs R ν i (x % 2 = 1) w * overBits R ν i ws (x / 2)

variable {i rows : ℕ} {e : Env}
theorem overBits_nat (ws : Weights) (x : ℕ) : overBits R ν i ws x = weighs R ν i (x % 2 = 1) (ws.headD none) * overBits R ν i ws.tail (x / 2 : ℕ) := by
  have : (x : ℤ) % 2 = 1 ↔ x % 2 = 1 := by omega
  cases ws <;> simp [overBits, weighs, this]
theorem overBits_none : ∀ (ws : Weights) x, ws.all (·.isNone) → overBits R ν i ws x = 1
  | [], _, _ => rfl
  | none :: ws, x, h => by rw [overBits, overBits_none ws _ (by simpa using h), mul_one]; rfl
  | some _ :: _, _, h => by simp at h

theorem map_eq {α β γ : Type} {P : α → β → Prop} {l l'} {f : α → γ} {g : β → γ} (h : List.Forall₂ P l l') (k : ∀ a b, P a b → g b = f a) : l'.map g = l.map f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, k _ _ a, ih]
theorem product_flatten (l : List (List Fac)) : product R ν l.flatten e = (l.map (product R ν · e)).prod := by induction l <;> simp [*]
theorem lt_bitLength {x n : ℕ} (h : x ≤ n) : x < 2 ^ bitLength n := by
  unfold bitLength; split; omega; exact h.trans_lt Nat.lt_log2_self

/-! ## Parts -/

theorem overBits_cut (b : ℤ) : ∀ (j : ℕ) (ws : Weights) (a : ℤ), 0 ≤ a → ws.length ≤ j ∨ a < 2 ^ j →
    overBits R ν i ws (a + 2 ^ j * b) = overBits R ν i (ws.take j) a * overBits R ν i (ws.drop j) b
  | _, [], _, _, _ => by simp [overBits]
  | 0, w :: ws, a, _, h => by
    obtain rfl : a = 0 := by simp at h; omega
    simp [overBits]
  | j + 1, w :: ws, a, _, h => by
    rw [pow_succ', List.length_cons] at h
    rw [pow_succ', mul_assoc, List.take_succ_cons, List.drop_succ_cons, overBits, overBits, Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ two_ne_zero, overBits_cut b j ws _ (by omega) (by omega), mul_assoc]

theorem low_high (x : Lin) (K : ℤ) : x.val e = (low x K).val e + K * (high x K).val e := by
  obtain ⟨c, ms⟩ := x
  induction ms with
  | nil => simp [low, high, Int.emod_add_mul_ediv]
  | cons m ms ih =>
    simp only [Lin.val, low, high] at ih ⊢
    by_cases h : m.1 % K = 0
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h])]
      simp only [List.map_cons, List.sum_cons]
      linear_combination ih - (e m.2 : ℤ) * Int.mul_ediv_cancel_of_emod_eq_zero h
    · rw [List.filter_cons_of_pos (by exact decide_eq_true h), List.filter_cons_of_neg (by simpa using h)]
      simp only [List.map_cons, List.sum_cons]
      linear_combination ih

theorem parts_val (he : Ok e) (eq) : ∀ fuel (ws : Weights) x,
    ((parts eq fuel ws x).map fun q => overBits R ν i q.1 (q.2.val e)).prod = overBits R ν i ws (x.val e)
  | 0, _, _ => by simp [parts]
  | fuel + 1, ws, x => by
    rw [parts]; split
    · exact (overBits_none _ _ ‹_›).symm
    split; swap; simp
    rename_i j found
    replace found := List.find?_some found
    obtain ⟨lo, hi⟩ := of_decide_eq_true found
    rw [List.map_append, List.prod_append, parts_val he eq fuel, parts_val he eq fuel, low_high x (2 ^ j),
      overBits_cut _ _ _ _ (lo.trans (Lin.lo_le he _)) (hi.imp_right (Lin.le_hi he _).trans_lt)]

/-! ## Weights -/

theorem put_val {w : Weight} : ∀ {b ws ws'}, put w b ws = some ws' → ∀ x : ℕ, overBits R ν i ws' x = weighs R ν i (x.testBit b) w * overBits R ν i ws x
  | 0, ws, _, h, x => by
    obtain ⟨free, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    rw [overBits_nat, overBits_nat ws, Option.isNone_iff_eq_none.1 free]; simp [weighs]
  | b + 1, ws, _, h, x => by
    obtain ⟨rest, g, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [overBits_nat, overBits_nat ws, List.tail_cons, List.headD_cons, put_val g, Nat.testBit_succ, mul_left_comm]
theorem put_nil (w : Weight) (b) : put w b [] = some (List.replicate b none ++ [some w]) := by
  induction b <;> simp [put, List.replicate_succ, *]
theorem putIn_val (w b) (x : ℕ) : ∀ all, ((putIn w b all).map (overBits R ν i · x)).prod = weighs R ν i (x.testBit b) w * (all.map (overBits R ν i · x)).prod
  | [] => by simp [putIn, put_val (put_nil w b), overBits]
  | ws :: all => by
    rw [putIn]; split
    · simp only [List.map_cons, List.prod_cons, put_val ‹_›, mul_assoc]
    · simp only [List.map_cons, List.prod_cons, putIn_val w b x all, mul_left_comm]
theorem layers_val (bits) (x : ℕ) : ((layers bits).map (overBits R ν 0 · x)).prod =
    (bits.map fun b => if x.testBit b.1 then (ν b.2.1).tab (R.on ν) b.2.2 else 1 - (ν b.2.1).tab (R.on ν) b.2.2).prod := by
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton bits b ih => rw [layers, List.foldl_append, List.foldl_cons, List.foldl_nil, putIn_val, ← layers, ih, mul_comm]; simp [weighs, weight, Row.val]

theorem raise_ok {y n add} : (raise R rows y n add).Post ν fun z => ∀ i < rows, z.val R ν i = y.val R ν i ^ n + if add then y.val R ν i else 0 := by
  mb emit_ok => r h
  refine .pure fun i hi => ?_
  replace h : ν r = Op.Table.raise (R.on ν) [ν y.r] [rows, y.place, add.toNat, n % 2 ^ 64, n / 2 ^ 64] := by cases R <;> exact h
  rw [Row.val, h, zero_add, Op.Table.raise, Val.tab_table _ (by exact hi)]
  cases add <;> simp [Row.val, Nat.mod_add_div]
theorem raised_ok {y} (n) : (raised R rows y n).Post ν fun z => ∀ i < rows, z.val R ν i = y.val R ν i ^ n := by
  induction n using Nat.strong_induction_on with | _ n ih
  rw [raised]
  refine .ite (fun h => .pure (by simp [h])) fun _ => .ite (fun h => ?_) fun _ => raise_ok.mono (by simp)
  refine (ih _ (by omega)).bind fun _ half => raise_ok.mono fun _ whole i hi => ?_
  simp [whole i hi, half i hi, ← pow_mul, show n / 2 * 2 = n by omega]
theorem levelOf_ok {y} : ∀ l, (levelOf R rows y l).Post ν fun z => ∀ i < rows, z.val R ν i = level (y.val R ν i) l
  | 0 => .pure fun _ _ => rfl
  | l + 1 => (levelOf_ok l).bind fun _ h => raise_ok.mono fun _ g i hi => by simp [g i hi, h i hi, level]

theorem steps_power : ∀ n y, (steps R rows false n y).Post ν fun ws => ∀ i < rows, ∀ x : ℕ, x < 2 ^ n → overBits R ν i ws x = y.val R ν i ^ x
  | 0, _ => .pure fun _ _ x hx => by simp [show x = 0 by omega, overBits]
  | n + 1, y => raise_ok.bind fun z hz => (steps_power n z).bind fun ws ih => .pure fun i hi x hx => by
    rw [overBits_nat, List.tail_cons, ih i hi _ (by omega), hz i hi]
    conv_rhs => rw [← Nat.mod_add_div x 2, pow_add, pow_mul]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, weighs, weight]
theorem steps_basis : ∀ n y, (steps R rows true n y).Post ν fun ws => ∀ i < rows, ∀ (x first : ℕ) v, y.val R ν i = level v first →
    overBits R ν i ws x = basis first n x v
  | 0, _ => .pure fun _ _ _ _ _ _ => rfl
  | n + 1, y => raise_ok.bind fun z hz => (steps_basis n z).bind fun ws ih => .pure fun i hi x first v hv => by
    rw [overBits_nat, List.tail_cons, ih i hi _ (first + 1) v (by simp [hz i hi, hv, level]), basis, basis, Finset.prod_range_succ', mul_comm]
    simp only [Nat.testBit_succ, add_assoc, add_comm 1]
    simp [weighs, weight, hv]
theorem basis_min {K : Type} [CommRing K] {x k : ℕ} (h : x < 2 ^ k) (first width) (v : K) : basis first (min width k) x v = basis first width x v :=
  Finset.prod_subset (Finset.range_subset_range.2 (min_le_left ..)) fun l a b => by
    have : k ≤ l := by simp only [Finset.mem_range] at a b; omega
    simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos this))]

/-! ## Tables -/

theorem one_ok : (const R [1]).Post ν fun r => (ν r).tab (R.on ν) 0 = 1 := const_ok.mono fun _ h => (h 0 one_pos).trans (Base.ofWord_one _)

theorem window_ok : ∀ k ws l h, (window R rows k ws l h).Post ν fun t => ∀ i < rows, ∀ x, l ≤ x → x ≤ h →
    (ν t.r).tab (R.on ν) (t.first + t.stride * i + (x - l)) = overBits R ν i ws x
  | 0, ws, l, h => by
    rw [window]; mb need_ok => _ ⟨empty, rfl⟩; mb one_ok => r one
    exact .pure fun i _ x _ le => by simp [List.isEmpty_iff.1 empty, overBits, le, one]
  | k + 1, ws, l, h => by
    rw [window]; mb window_ok k _ _ _ => t ih
    refine .bind (P := fun q => ∀ i (set : Bool), weight q.1.eq ((ν q.1.r).tab (R.on ν) (q.1.place + q.2 * i)) set = weighs R ν i set (ws.headD none)) ?_ ?_
    · cases ws.headD none
      · exact one_ok.bind fun r one => .pure (by simp [weighs, weight, one])
      · exact .pure (by simp [weighs, Row.val])
    rintro ⟨w, step⟩ same
    mb emit_ok => r new
    refine .pure fun i hi x lo le => ?_
    generalize hm : h / 2 - l / 2 + 1 = m at new ⊢
    replace new : ν r = Op.Table.halve (R.on ν) [ν t.r, ν w.r] [rows, m, t.first, t.stride, w.place, step, w.eq.toNat] := by cases R <;> exact new
    have lt : l % 2 + (x - l) < 2 * m := by omega
    have room : 2 * m * i + (l % 2 + (x - l)) < 2 * m * rows := by nlinarith
    rw [new, show l % 2 + 2 * m * i + (x - l) = 2 * m * i + (l % 2 + (x - l)) by omega, Op.Table.halve, Val.tab_table _ (by exact room),
      overBits_nat, ← ih i hi _ (by omega) (by omega), ← same, mul_comm (weight ..)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div (by omega : 2 * m > 0), Nat.div_eq_of_lt lt,
      show (l % 2 + (x - l)) / 2 = x / 2 - l / 2 by omega, show (l % 2 + (x - l)) % 2 = x % 2 by omega]
    cases w.eq <;> simp [weight]

/-- The factors' product is g in each row i, where d is i. -/
def Gives (R : Base) (ν : Values) (rows : ℕ) (d : Lin) (g : ℕ → Env → (R.on ν).K) (fs : List Fac) : Prop :=
  ∀ e, Ok e → ∀ i < rows, d.val e = (i : ℕ) → product R ν fs e = g i e

theorem tabled_ok {eq d ws x} : (tabled R rows eq d ws x).Post ν fun f => Gives R ν rows d (fun i e => overBits R ν i ws (x.val e)) [f] := by
  unfold tabled; mb need_ok => _ pos
  extract_lets k whole g l
  have first : l ≤ x.lo.toNat := Nat.sub_le ..
  clear_value l
  mb window_ok _ _ _ _ => t h
  refine .pure fun e he i hi row => ?_
  have lo := x.lo_le he; have le := x.le_hi he
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (pos.trans lo)
  rw [product_cons, product_nil, mul_one]; dsimp only
  rw [hn, ← h i hi n (by omega) (by omega)]
  refine congrArg ((ν t.r).tab (R.on ν)) ?_
  simp only [List.map_cons, List.getD_cons_zero, Lin.val_add, Lin.val_const, hn, row, ← Nat.cast_mul]; omega

theorem parted_ok {eq d ws x} : (parted R rows eq d x ws).Post ν (Gives R ν rows d fun i e => overBits R ν i ws (x.val e)) :=
  (M.Post.mapM fun _ _ => tabled_ok).mono fun _ h e he i hi row =>
    .trans (congrArg List.prod (map_eq h fun _ _ g => by simpa using g e he i hi row)) (parts_val he eq 100 ws x)

theorem powers_ok {y d m} : (powers R rows y d m).Post ν fun f => Gives R ν rows d (fun i e => y.val R ν i ^ (m.1.toNat * e m.2)) [f] :=
  (raised_ok _).bind fun _ base => (steps_power _ _).bind fun _ h => tabled_ok.mono fun _ g e he i hi row => by
    rw [g e he i hi row]; dsimp only
    rw [pow_mul, ← base i hi, ← h i hi _ (lt_bitLength (he _))]; simp [Lin.val]

theorem power_ok {y d x} (pos : 0 ≤ x.lo) : (power R rows y d x).Post ν (Gives R ν rows d fun i e => y.val R ν i ^ (x.val e).toNat) := by
  refine .ite (fun ⟨first, each⟩ => ?_) fun _ => (steps_power _ _).bind fun _ h => parted_ok.mono fun _ g e he i hi row => ?_
  · mb M.Post.mapM (fun _ _ => powers_ok) => fs h
    have sum (e : Env) (v : (R.on ν).K) : v ^ (x.val e).toNat = v ^ x.c.toNat * (x.ms.map fun m => v ^ (m.1.toNat * e m.2)).prod := by
      have : x.val e = (x.c.toNat + (x.ms.map fun m => m.1.toNat * e m.2).sum : ℕ) := by
        rw [Nat.cast_add, Int.toNat_of_nonneg first, Nat.cast_list_sum, List.map_map]
        exact congrArg (x.c + List.sum ·) (List.map_congr_left fun m hm => by simp [each m hm])
      rw [this, Int.toNat_natCast, pow_add]
      congr 1; induction x.ms with
      | nil => exact pow_zero v
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, ih]
    have rest (e) (he : Ok e) (i) (hi : i < rows) (row : d.val e = (i : ℕ)) : product R ν fs e = (x.ms.map fun m => y.val R ν i ^ (m.1.toNat * e m.2)).prod :=
      congrArg List.prod (map_eq h fun _ _ g => by simpa using g e he i hi row)
    refine .ite (fun zero => .pure fun e he i hi row => ?_) fun _ => (raised_ok _).bind fun c hc => .pure fun e he i hi row => ?_
    · simp [sum, rest e he i hi row, zero]
    · simp only [sum, product_cons, rest e he i hi row, ← hc i hi, Fac.val_table, Lin.val_add, Lin.val_const, row]
      congr 2; omega
  · have lo := x.lo_le he; have le := x.le_hi he
    rw [g e he i hi row]; dsimp only
    rw [← h i hi _ (lt_bitLength (by omega)), Int.toNat_of_nonneg (by omega)]

theorem rowsFor_ok (count) {d : Lin} (pos : 0 ≤ d.lo) (he : Ok e) :
    ∃ i < (rowsFor count d).2, (d.add ⟨(rowsFor count d).1, []⟩ (-1)).val e = (i : ℕ) ∧ (d.val e).toNat = (rowsFor count d).1 + i := by
  have lo := d.lo_le he; have le := d.le_hi he
  refine ⟨(d.val e).toNat - (rowsFor count d).1, ?_⟩
  simp only [rowsFor, Lin.val_add, Lin.val_const]; split <;> dsimp only <;> omega

theorem tabulate_ok {f} : (tabulate R f).Post ν fun fs => ∀ e, Ok e → product R ν fs e = f.val R ν e := by
  obtain ⟨kind, args⟩ := f
  have arg (e : Env) (k) : (args.map (·.val e)).getD k 0 = (args.getD k ⟨0, []⟩).val e := List.getD_map args ⟨0, []⟩ (Lin.val · e)
  unfold tabulate Fac.val Kind.val
  simp only [arg]
  generalize hx : args.getD 0 ⟨0, []⟩ = x; generalize hd : args.getD 1 ⟨0, []⟩ = d
  split
  · mb need_ok => _ pos
    refine .map ((M.Post.mapM fun _ _ => parted_ok).mono fun _ h e he => ?_)
    rw [product_flatten, map_eq h fun _ _ g => g e he 0 one_pos rfl]
    simp only [← layers_val, Int.toNat_of_nonneg (pos.trans (x.lo_le he))]
  · mb need_ok => _ pos
    refine (power_ok pos.1).mono fun _ h e he => ?_
    obtain ⟨i, hi, row, same⟩ := rowsFor_ok ‹_› pos.2 he
    simp only [h e he i hi row, same, Row.val]
  · rename_i count first width
    mb need_ok => _ pos; mb levelOf_ok _ => y hy; mb steps_basis _ _ => ws hw
    refine parted_ok.mono fun _ h e he => ?_
    obtain ⟨i, hi, row, same⟩ := rowsFor_ok count pos.2 he
    have lo := x.lo_le he; have le := x.le_hi he
    have := hw i hi (x.val e).toNat _ _ (hy i hi)
    rw [Int.toNat_of_nonneg (by omega), basis_min (lt_bitLength (by omega))] at this
    simp only [h e he i hi row, this, same, Row.val]
  · exact .pure fun e _ => by simp only [product_cons, product_nil, mul_one, Fac.val, Kind.val, arg, hx, hd]

theorem tabulated_ok : (tabulated R).Sound R ν := fun j => (M.Post.mapM fun _ _ => tabulate_ok).bind fun _ h => .pure <| by
  rw [total_cons, total_nil, add_zero]
  exact Job.val_factors fun e he => by rw [product_flatten, map_eq h fun _ _ g => g e he]; rfl

theorem splits_ok : ∀ fuel, (splits fuel).Sound R ν
  | 0, _ => .pure (by simp)
  | fuel + 1, j => by
    rw [splits]; split
    exacts [splitBy_ok.andThen (splits_ok fuel) j, .pure (by simp)]
end Tables

theorem tables_ok : (tables R).Sound R ν := fun j => .ite (fun _ => (Tables.splits_ok 100).andThen Tables.tabulated_ok j) fun _ => .pure (by simp)
end FV.Low
