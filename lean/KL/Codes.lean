-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Codes.lean. -/
import KL.Law
import KL.CodesMix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {pt : ℕ → ZMod p} {C : Code}
namespace CodesKit
theorem up_le {q q' : ℚ≥0} (h : q ≤ q') : up q ≤ up q' := ENNReal.coe_le_coe.2 (NNRat.cast_le.2 h)
theorem law_count {ι α : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0)
    (few : counts.sum ≤ 2 ^ 60) (g : (ι → ZMod p) → α) (hg : Injective g) (S : Finset α) :
    Pr counts (fun raw => g (fun i => coinsOf p raw (place i).1 (place i).2) ∈ S) ≤ up (slack * #S / p ^ Fintype.card ι) := by
  refine (law_field place inj inside few fun x => g x ∈ S).trans (up_le ?_)
  refine div_le_div_of_nonneg_right (mul_le_mul_right (Nat.cast_le.2 ?_) _) (by positivity)
  exact card_le_card_of_injOn g (fun x hx => by simpa using hx) hg.injOn
theorem points_count (l : ℕ) (fit : Made.points.fits (counts.getD l 0)) (few : counts.sum ≤ 2 ^ 60) {rows : ℕ} (S : Finset (ZMod p × ZMod p))
    (size : #S ≤ rows * (C.list * C.len) ^ 2) :
    Pr counts (fun raw => (Made.points.val gen (raw l) [0], Made.points.val gen (raw l) [1]) ∈ S) ≤ up (errOutside p rows C) := by
  have two : 2 ≤ counts.getD l 0 := by simpa only [Made.fits, decide_eq_true_eq] using fit
  have law := law_count (p := p) (counts := counts) (fun i : Fin 2 => (l, i)) (fun i j e => Fin.ext (Prod.ext_iff.1 e).2)
    (fun i => i.2.trans_le two) few (piFinTwoEquiv _) (Equiv.injective _) S
  refine (Pr_mono fun raw bad => ?_).trans (law.trans (up_le ?_))
  · simpa [Made.val, Made.shape, clip, coinsOf] using bad
  · rw [errOutside, div_pow, ← mul_div_assoc, mul_assoc, Fintype.card_fin]
    refine div_le_div_of_nonneg_right (mul_le_mul_right ?_ _) (by positivity)
    exact_mod_cast size
theorem number_cons (x : UInt8) (b : Bytes) : number (x :: b) = x.toNat + 256 * number b := rfl
theorem number_take : ∀ (k : ℕ) (b : Bytes), number (b.take k) = number b % 256 ^ k
  | 0, _ => by simp [number, Nat.mod_one]
  | _ + 1, [] => by simp [number]
  | k + 1, x :: b => by
    have := x.toNat_lt
    rw [List.take_succ_cons, number_cons, number_cons, number_take k b, pow_succ', Nat.mod_mul,
      show (x.toNat + 256 * number b) % 256 = x.toNat by omega, show (x.toNat + 256 * number b) / 256 = number b by omega]
theorem number_drop : ∀ (k : ℕ) (b : Bytes), number (b.drop k) = number b / 256 ^ k
  | 0, _ => by simp
  | _ + 1, [] => by simp [number]
  | k + 1, x :: b => by
    have := x.toNat_lt
    rw [List.drop_succ_cons, number_cons, number_drop k b, pow_succ', ← Nat.div_div_eq_div_mul,
      show (x.toNat + 256 * number b) / 256 = number b by omega]
theorem chance_one {E E' : List Bytes → Prop} (h : ∀ point, E [point] ↔ E' [point]) : chance (List.range 1) E = chance (List.range 1) E' := by
  unfold chance
  congr 1
  ext value
  exact h _
open Classical in
/-- A pair of elements comes from at most four strings. -/
theorem halves (S : Finset (ZMod p × ZMod p)) :
    #{x ∈ range (2 ^ 256) | (((x % 256 ^ 16 : ℕ) : ZMod p), ((x / 256 ^ 16 % 256 ^ 16 : ℕ) : ZMod p)) ∈ S} ≤ 4 * #S := by
  have low := Big.low (p := p)
  have pos := (Big.prime (p := p)).pos
  have quo (x : ℕ) : x % 256 ^ 16 / p ∈ range 2 := mem_range.2 ((Nat.div_lt_iff_lt_mul pos).2 (by omega))
  have same {u v : ℕ} (a : (u : ZMod p) = v) (b : u / p = v / p) : u = v := by
    rw [← Nat.div_add_mod u p, ← Nat.div_add_mod v p, b, (ZMod.natCast_eq_natCast_iff' _ _ _).1 a]
  refine (card_le_card_of_injOn (t := (range 2 ×ˢ range 2) ×ˢ S) (fun x => ((x % 256 ^ 16 / p, x / 256 ^ 16 % 256 ^ 16 / p),
    (((x % 256 ^ 16 : ℕ) : ZMod p), ((x / 256 ^ 16 % 256 ^ 16 : ℕ) : ZMod p)))) (fun x hx => ?_) fun x hx y hy e => ?_).trans_eq (by simp)
  · exact mem_coe.2 (mem_product.2 ⟨mem_product.2 ⟨quo _, quo _⟩, (mem_filter.1 (mem_coe.1 hx)).2⟩)
  · have hx := mem_range.1 (mem_filter.1 (mem_coe.1 hx)).1
    have hy := mem_range.1 (mem_filter.1 (mem_coe.1 hy)).1
    simp only [Prod.mk.injEq] at e
    have a := same e.2.1 e.1.1
    have b := same e.2.2 e.1.2
    omega
end CodesKit
open CodesKit
/-- Two code words that agree off e places are equal. -/
theorem exact_unique (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.exact) {w w' : ℕ → ZMod p} (B : Finset ℕ) (few : #B ≤ C.e)
    (agree : ∀ i < C.n, i ∉ B → evalF w C.len (pt i) = evalF w' C.len (pt i)) : ∀ c < C.len, w c = w' c := CodesKit.unique inj h B few agree
/-- The value's row is a member if the row has one. -/
theorem value_row (h : C.exact) {f ans z : List ℕ → ZMod p} {rows r : ℕ} (hr : r < rows) {w} (hw : rowF pt w f ans z r C) :
    rowF pt (fun c => valueF pt f ans z rows C [c, r]) f ans z r C := by
  have ex : ∃ w, rowF pt w f ans z r C := ⟨w, hw⟩
  have same : ∀ c < C.len, valueF pt f ans z rows C [c, r] = ex.choose c := fun c hc => by
    have : List.Forall₂ (· ≤ ·) [c, r] [C.len - 1, rows - 1] := .cons (by omega) (.cons (by omega) .nil)
    rw [valueF, clip, if_pos this]
    exact dif_pos ex
  have spec := row_iff.1 ex.choose_spec
  simpa only [row_iff, evalF_congr same, pastF_congr fun c hc _ => same c hc] using spec
theorem mix_agrees (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.johnson) (l cnt : ℕ) (inside : 2 * cnt ≤ counts.getD l 0) (few : counts.sum ≤ 2 ^ 60)
    (b a f ans z : List ℕ → ZMod p) (lo₀ lo : ℕ) :
    Pr counts (fun raw => ¬ agreementF pt (coinsOf p raw l) b a lo₀ f ans lo cnt z C) ≤ up (errMix p cnt C) := by
  classical
  have := Fintype.ofFinite (GaloisField p 2)
  have β := (Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2) (GaloisField.finrank p two_ne_zero)).equivFun
  obtain ⟨E, size, good⟩ := mix_count β inj h cnt b a f ans z lo₀ lo
  rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 two_ne_zero] at size
  have law := law_count (p := p) (counts := counts) (fun i : Fin cnt × Fin 2 => (l, cnt * i.2 + i.1)) (fun ⟨t, s⟩ ⟨t', s'⟩ e => by
      have e := (Prod.ext_iff.1 e).2
      have := t.2; have := t'.2
      fin_cases s <;> fin_cases s' <;> simp [Fin.ext_iff] at e ⊢ <;> omega)
    (fun ⟨t, s⟩ => by
      have := t.2
      have := Nat.mul_le_mul_left cnt (Nat.le_of_lt_succ s.2)
      dsimp only; omega) few (fun x t => β.symm fun s => x (t, s))
    (fun x y e => funext fun i => congrFun (β.symm.injective (congrFun e i.1)) i.2) E
  refine (Pr_mono fun raw bad => by_contra fun out => bad (good _ out)).trans (law.trans (up_le ?_))
  have pos : (0 : ℚ≥0) < p := by exact_mod_cast (Big.prime (p := p)).pos
  rw [errMix, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_assoc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm cnt 2, pow_mul]
  refine mul_le_mul_right ?_ _
  exact_mod_cast size.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _))
theorem points_outside (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.johnson) (l : ℕ) (fit : Made.points.fits (counts.getD l 0)) (few : counts.sum ≤ 2 ^ 60)
    (f : List ℕ → ZMod p) (rows : ℕ) : Pr counts (fun raw => ¬ outsideF pt f (Made.points.val gen (raw l)) rows C) ≤ up (errOutside p rows C) := by
  obtain ⟨S, size, mem⟩ := (few_pairs inj h f f rows).1
  exact (Pr_mono fun raw bad => mem _ bad).trans (points_count gen l fit few S size)
theorem far_outside (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.johnson) (l : ℕ) {g} (fit : (Made.far g).fits (counts.getD l 0)) (few : counts.sum ≤ 2 ^ 60)
    (f : List ℕ → ZMod p) (rows : ℕ) : Pr counts (fun raw => ¬ outsideF pt f ((Made.far g).val gen (raw l)) rows C) ≤ up (errOutside p (4 * rows) C) := by
  classical
  obtain ⟨S, size, mem⟩ := (few_pairs inj h f f rows).1
  obtain ⟨two, g0, g1⟩ := of_decide_eq_true fit
  have ne : (g : ZMod p) ≠ 0 := fun e => by have := Nat.le_of_dvd g0 ((ZMod.natCast_eq_zero_iff _ _).1 e); have := Big.low (p := p); omega
  refine (Pr_mono fun raw bad => ?_).trans (points_count gen l (decide_eq_true two) few {c | ((g : ZMod p) * c.1 ^ 2, (g : ZMod p) * c.2 ^ 2) ∈ S} ?_)
  · simpa [Made.val, Made.shape, clip] using mem _ bad
  rw [mul_assoc]
  refine (card_le_mul_card_image_of_maps_to (f := fun c : ZMod p × ZMod p => ((g : ZMod p) * c.1 ^ 2, (g : ZMod p) * c.2 ^ 2)) (fun c hc => (mem_filter.1 hc).2) 4 fun y _ => ?_).trans (Nat.mul_le_mul_left _ size)
  refine le_of_not_gt fun many => ?_
  obtain ⟨a, ha⟩ := card_pos.1 (Nat.zero_lt_of_lt many)
  refine many.not_ge ((card_le_card (t := {a.1, -a.1} ×ˢ {a.2, -a.2}) fun b hb => ?_).trans ((card_product _ _).trans_le (Nat.mul_le_mul card_le_two card_le_two)))
  simpa [ne, sq_eq_sq_iff_eq_or_eq_neg] using (mem_filter.1 hb).2.trans (mem_filter.1 ha).2.symm
theorem points_pinned (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.johnson) (l : ℕ) (fit : Made.points.fits (counts.getD l 0)) (few : counts.sum ≤ 2 ^ 60)
    (g f : List ℕ → ZMod p) (rows : ℕ) : Pr counts (fun raw => ¬ pinnedF pt g f (Made.points.val gen (raw l)) rows C) ≤ up (errOutside p rows C) := by
  obtain ⟨S, size, mem⟩ := (few_pairs inj h g f rows).2
  exact (Pr_mono fun raw bad => mem _ bad).trans (points_count gen l fit few S size)
theorem sample_outside (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.johnson) (f : List ℕ → ZMod p) (rows : ℕ) :
    chance (List.range 1) (fun point => ¬ outsideF pt f (samplePoints p point.flatten) rows C) ≤ up (errSample rows C) := by
  classical
  obtain ⟨S, size, mem⟩ := (few_pairs inj h f f rows).1
  let z (x : ℕ) : List ℕ → ZMod p := clip [1] fun l => (x / 256 ^ (16 * l.headD 0) % 256 ^ 16 : ℕ)
  have hz (point : Bytes) : samplePoints p point = z (number point) := by
    simp only [samplePoints, number_take, number_drop, z]
  have law := law_raw (counts := [1]) (fun _ : Unit => (0, 0)) (fun _ _ _ => rfl) (fun _ => Nat.one_pos) fun x => ¬ outsideF pt f (z (x ())) rows C
  have same : chance (List.range 1) (fun point => ¬ outsideF pt f (samplePoints p point.flatten) rows C) =
      Pr [1] fun raw => ¬ outsideF pt f (z (raw 0 0)) rows C := by
    refine chance_one fun point => ?_
    simp [hz, rawOf]
  rw [same, law]
  have split : (2 : ℝ≥0∞) ^ 256 = 4 * (2 ^ 127) ^ 2 := by norm_num
  have right : up (errSample rows C) = ((4 * (rows * (C.list * C.len) ^ 2) : ℕ) : ℝ≥0∞) / (2 ^ 256) ^ Fintype.card Unit := by
    rw [Fintype.card_unit, pow_one, split, Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), up, errSample, div_pow,
      ← mul_div_assoc, NNRat.cast_div, ENNReal.coe_div (by simp)]
    simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_natCast, NNRat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast,
      ENNReal.coe_ofNat, Nat.cast_mul, Nat.cast_pow]
  rw [right]
  refine ENNReal.div_le_div_right (Nat.cast_le.2 (le_trans ?_ ((halves S).trans (Nat.mul_le_mul_left 4 size)))) _
  refine card_le_card_of_injOn (· ()) (fun x hx => ?_) fun x _ y _ e => funext fun _ => e
  simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hx ⊢
  refine ⟨hx.1 (), ?_⟩
  have := mem _ hx.2
  simp only [z, clip] at this
  rwa [if_pos (by simp), if_pos (by simp), List.headD_cons, List.headD_cons, mul_zero, pow_zero, Nat.div_one, mul_one] at this
/-- A tail of T coefficients takes any values at T points. -/
theorem tail_reaches (T : ℕ) (points : Finset (ZMod p)) (few : #points ≤ T) (v : ZMod p → ZMod p) : ∃ w : ℕ → ZMod p, ∀ x ∈ points, evalF w T x = v x := by
  classical
  have inj : Set.InjOn (id : ZMod p → ZMod p) points := Set.injOn_id _
  refine ⟨(Lagrange.interpolate points id v).coeff, fun x hx => ?_⟩
  rw [evalF_coeff ((Lagrange.degree_interpolate_lt v inj).trans_le (by exact_mod_cast few))]
  exact Lagrange.eval_interpolate_at_node v inj hx
end KL
