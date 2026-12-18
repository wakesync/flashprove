-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenFillNorm.lean: a norm's tables can be filled when its numbers fit (after IntsFillNorm). -/
import KL.TenLine
namespace KL.Ten
open Finset Function Spec
open Ints hiding Norm sixteenths
open Nemotron (tok)
variable [Dims] {W : World} {e : Env} {B : Batch} {a s t i b : ℕ} {N : Norm} {V : ℕ → ℤ} {L : ℤ}
namespace Norm
variable (N b V L)
def squares : ℤ := ∑ c ∈ range Dims.width, V c * V c + N.eps
def raised (c : ℕ) : ℤ := N.product V c / 2 ^ N.shift + 2 ^ (b - N.less - 1) + 2 ^ (2 - N.less)
def raw (c : ℕ) : ℤ := clamp (N.raised b V c) (b - N.less - N.top) N.top
def rootFields : List (ℕ × ℤ) := let q := N.squares V; let r := q.sqrt; [(N.root, r), (N.root + 1, q - r * r), (N.root + 1, 2 * r - (q - r * r))]
def scaleFields : List (ℕ × ℤ) := let L := N.length V; let g := N.gain * L
  [(N.m, N.target / L), (N.root, N.target % L), (N.root, L - 1 - N.target % L), (32, (g + 2 ^ 31) % 2 ^ 32), (24 - N.lower, (N.row b V).carry), (N.spill, round g 32 - (N.row b V).carry)]
def restFields (c : ℕ) : List (ℕ × ℤ) := (N.shift, N.product V c % 2 ^ N.shift) :: (N.top, held' (N.raised b V c) (b - N.less - N.top) N.top) :: N.spare (N.raised b V c) (b - N.less - N.top) []
def innerFields (share : ℤ) (cut n c : ℕ) : List (ℕ × ℤ) := (N.shift, N.product V c % 2 ^ N.shift) :: (b - N.less, N.raw b V c) ::
  N.spare (N.raised b V c) (b - N.less - N.top) [(cut + n, share * halfSteps b N.less (N.code b V c) + (2 ^ n + 1) * 2 ^ (cut - 1))]
/-- The excess has planes for all inputs. -/
def roomy : Bool := -2 ^ N.excess ≤ (-N.target / 2 ^ N.shift + 2 ^ (b - 1) + 4) / 2 ^ (b - N.top) ∧ (N.target / 2 ^ N.shift + 2 ^ (b - 1) + 4) / 2 ^ (b - N.top) - (2 ^ N.top - 1) < 2 ^ N.excess
def ample : Bool := let f (x : ℤ) := (x / 2 ^ N.shift + 2 ^ (b - N.less - 1) + 2 ^ (2 - N.less)) / 2 ^ (b - N.less - N.top); N.takes (f (-N.target)) (f N.target)
def Fits : Prop := N.ample b ∧ N.length V < 2 ^ N.root ∧ N.target / N.length V < 2 ^ N.m
def longest : ℤ := (L ^ 2 + N.eps).sqrt + 1
/-- For all inputs up to the length L, the fields fit their planes. -/
def suits : Bool := N.ample b ∧ N.target / N.longest 0 < 2 ^ N.m ∧ N.longest L < 2 ^ N.root ∧ 2 ≤ N.top
def carries : Bool := N.gain * N.longest L / 2 ^ 32 + 1 < 2 ^ N.spill
variable {N b V L}
theorem length_range (hV : ∑ c ∈ range Dims.width, V c ^ 2 ≤ L ^ 2) : 0 < N.longest 0 ∧ N.longest 0 ≤ N.length V ∧ N.length V ≤ N.longest L := by
  have m {x y : ℤ} (h : x ≤ y) : x.sqrt + 1 ≤ y.sqrt + 1 := add_le_add_left (Int.ofNat_le.2 (Nat.sqrt_le_sqrt (Int.toNat_le_toNat h))) 1
  exact ⟨Int.lt_add_one_of_le (Int.sqrt_nonneg _), m (add_le_add_left (sum_nonneg fun _ _ => mul_self_nonneg _) _), m (add_le_add_left (by simpa only [sq] using hV) _)⟩
theorem fits_of (ok : N.ok b) (h : N.suits b L) (hV : ∑ c ∈ range Dims.width, V c ^ 2 ≤ L ^ 2) : N.Fits b V :=
  have r := length_range (N := N) hV; have h := of_decide_eq_true h
  ⟨h.1, r.2.2.trans_lt h.2.2.1, (Int.le_ediv_of_mul_le r.1 ((mul_le_mul_of_nonneg_left r.2.1 (Int.ediv_nonneg (of_decide_eq_true ok).2.2.2.1 (by omega))).trans (Int.ediv_mul_le _ (by omega)))).trans_lt h.2.1⟩
theorem carries_of (ok : N.ok b) (h : N.carries L) (hV : ∑ c ∈ range Dims.width, V c ^ 2 ≤ L ^ 2) : round (N.gain * N.length V) 32 < 2 ^ N.spill ∧ |(N.row b V).carry| ≤ 2 ^ (24 - N.lower) := by
  have r := length_range (N := N) hV; have k := of_decide_eq_true ok; have hg : 0 ≤ N.gain := by omega
  have := mul_le_mul_of_nonneg_left r.2.2 hg; have := mul_nonneg hg (r.1.le.trans r.2.1); have := two_pow_pos (24 - N.lower)
  simp only [carries, row, Ints.round, decide_eq_true_eq, abs_le] at h ⊢; omega
theorem entry_le (ok : N.ok b) (h : N.Fits b V) {c} (hc : c < Dims.width) : |V c| ≤ 2 ^ 126 := by
  have k := of_decide_eq_true ok; have : 0 ≤ N.eps := by omega
  have q := single_le_sum (f := fun c => V c * V c) (fun _ _ => mul_self_nonneg _) (mem_range.2 hc)
  have r := Ints.Norm.sqrt_is (q := N.squares V) (add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) this)
  exact (abs_le_of_sq_le_sq (b := (N.squares V).sqrt + 1) (by unfold squares at *; linarith) (by omega)).trans (h.2.1.le.trans (two_pow_le (by omega)))
theorem raised_range (ok : N.ok b) (h : N.ample b) {c} (hc : c < Dims.width) : let y := N.raised b V c / 2 ^ (b - N.less - N.top); N.takes y y := by
  have k := of_decide_eq_true h
  have p := abs_le.1 (abs_le_of_sq_le_sq ((single_le_sum (f := fun c => N.product V c ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hc)).trans (products ok)) (of_decide_eq_true ok).2.2.2.1)
  have m {x y : ℤ} (h : x ≤ y) := Int.ediv_le_ediv (two_pow_pos (b - N.less - N.top)) (add_le_add_left (add_le_add_left (Int.ediv_le_ediv (two_pow_pos N.shift) h) (2 ^ (b - N.less - 1))) (2 ^ (2 - N.less)))
  exact ⟨k.1.trans (m p.1), (sub_le_sub_right (m p.2) _).trans_lt k.2⟩
theorem code_raw (c) : N.code b V c = 2 ^ N.less * N.raw b V c := rfl
theorem raw_range (ok : N.ok b) (c) : 0 ≤ N.raw b V c ∧ N.raw b V c < 2 ^ (b - N.less) := Nat.sub_add_cancel (show N.top ≤ b - N.less by have := of_decide_eq_true ok; omega) ▸ clamp_range ..
variable (ok : N.ok b) (fits : N.Fits b V) (H : Here B a s t e) {key name : String} (hV : ∀ c < Dims.width, W ⟨.cell, i, key⟩ [a, s, t, c] = V c)
section
variable (r : Laid W ⟨.cell, i, name ++ "/length"⟩ [a, s, t] (N.rootFields V)) (m : Laid W ⟨.cell, i, name ++ "/scale"⟩ [a, s, t] (N.scaleFields b V))
include ok fits H m in
theorem times_fill : (N.times B i name).val W e = N.target / N.length V := by
  values [Norm.times, scale, H.tok]
  exact m.2.1 (Int.ediv_nonneg (of_decide_eq_true ok).2.2.2.1 length_pos.le) fits.2.2
include ok fits H hV r m
theorem words_fill (more) : (N.words B i name key more).At W e ∧ (N.divisor B i name).val W e = N.length V := by
  have k := of_decide_eq_true ok
  have q := Ints.Norm.sqrt_is (q := N.squares V) (add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by omega)); have l : N.length V = (N.squares V).sqrt + 1 := rfl
  have f1 := fits.2.1
  have := Int.emod_nonneg N.target (show N.length V ≠ 0 by omega); have := Int.emod_lt_of_pos N.target (show 0 < N.length V by omega)
  obtain ⟨u, r1, r2, r3, -⟩ := r
  have tm := times_fill ok fits H m
  obtain ⟨u', -, m2, m3, -⟩ := m
  dsimp only at r1 r2 r3 m2 m3
  rw [zero_add] at r2 r3 m2 m3; rw [pow_succ] at r2 r3; rw [show N.root + (N.root + 1) = 2 * N.root + 1 by omega] at r3
  have : N.squares V - (N.squares V).sqrt * (N.squares V).sqrt ≤ 2 * (N.squares V).sqrt := by linarith
  replace r1 := r1 (by omega) (by omega); replace r2 := r2 (by omega) (by omega); replace r3 := r3 (by omega) (by omega)
  have dv : (N.divisor B i name).val W e = N.length V := by values [divisor, roots, H.tok, r1, l]
  have sq := H.sum (W := W) channel (x := held i key (tok B [channel]) * held i key (tok B [channel])) (f := fun c => V c * V c) channel_size fun c hc H => by values [H.tok, hV c hc]
  refine ⟨⟨show Zero _ W e from ?_, by simp only [words, List.forall_mem_cons, roots, scale, bits_cell, H.tok]; exact ⟨u _, u' _, by simp⟩, by simp [words]⟩, dv⟩
  values [words, sq, dv, tm, roots, scale, H.tok, r1, r2, r3, m2 (by omega) (by omega), m3 (by omega) (by omega)]
  exact ⟨dvd_eq (by rw [squares]; ring), dvd_eq (by ring), dvd_eq (Int.ediv_mul_add_emod ..), dvd_eq (by ring)⟩
end
include ok fits H
include hV in
theorem outer_fill (r : Laid W ⟨.cell, i, "outer/length"⟩ [a, s, t] (N.rootFields V)) (m : Laid W ⟨.cell, i, "outer/scale"⟩ [a, s, t] (N.scaleFields b V)) (gain : round (N.gain * N.length V) 32 < 2 ^ N.spill)
    (rest : Laid W ⟨.cell, i, "stream/rest"⟩ [a, s, t, e channel] (N.restFields b V (e channel)))
    (code : Laid W ⟨.cell, i, "stream"⟩ [a, s, t, e channel] [(b - N.less, N.raw b V (e channel))]) (x : W ⟨.cell, i, "stream/x"⟩ [a, s, t, e channel] = halfSteps b N.less (N.code b V (e channel)))
    (carry : W ⟨.cell, i, "carry"⟩ [a, s, t] = (N.row b V).carry) : (N.outer B i b key).At W e := by
  have k := of_decide_eq_true ok; have hc : e channel < Dims.width := channel_lt H.ok; have tb : N.top ≤ b - N.less := by omega
  replace x := x.trans (halfSteps_eq (by omega) (N.raw b V (e channel))); have := two_pow_pos (24 - N.lower)
  have tm := times_fill (name := "outer") ok fits H m
  obtain ⟨p, dv⟩ := words_fill (name := "outer") ok fits H hV r m (56 - N.lower + N.spill)
  have cd : spell _ 0 (b - N.less) = N.raw b V _ := code.2.1 (raw_range ok _).1 (raw_range ok _).2
  have tp := clamp_top' (f := 0) (y := N.raised b V (e channel)) (low := b - N.less - N.top) (top := N.top) code.1 (by rw [Nat.sub_add_cancel tb]; exact cd)
  have := two_pow_pos N.top
  obtain ⟨u0, s1⟩ := rest
  have s2 := s1.2.1 (le_max_left ..) (by simp only [held']; omega)
  have cl := (clamps_fill (W := W) (e := e) (t := cell i "stream/rest" (tok B [channel])) (top := N.shift) (first := N.shift + N.top) (by values [H.tok]; exact u0) (by values [H.tok]; simpa using s1.2.2) (by values [H.tok]; simpa using s2) (raised_range ok fits.1 hc)).1
  obtain ⟨-, -, -, m4⟩ := m.2
  have g := mul_nonneg (a := N.gain) (b := N.length V) (by omega) length_pos.le; have g' := gain
  have m5 := m4.2.1; have m6 := m4.2.2.1; replace m4 := spell_mod m4
  simp only [zero_add, row, Ints.round, show N.m + N.root + N.root = N.m + 2 * N.root by omega, show N.m + 2 * N.root + 32 + (24 - N.lower) = N.m + 2 * N.root + (56 - N.lower) by omega] at m4 m5 m6 s2 tp carry g'
  refine .all (List.forall_mem_cons.2 ⟨p, List.forall_mem_cons.2 ⟨tab_of (by values [H.tok]; exact u0) (zero_append.2 ⟨cl.1, ?_⟩), List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, by simp only [List.forall_mem_singleton, stream, bits_cell, H.tok]; exact code.1 _, by simp⟩⟩⟩)
  · have u := cl.2
    have split := spell_add (b := planes W ⟨.cell, i, "stream"⟩ [a, s, t, e channel]) (first := 0) (b - N.less - N.top) N.top
    rw [Nat.sub_add_cancel tb, cd, zero_add, tp, raw] at split
    values [tm, stream, H.tok, hV _ hc, spell_mod s1, s2, val_past] at u ⊢
    have d := Int.mul_ediv_add_emod (N.product V (e channel)) (2 ^ N.shift)
    refine dvd_eq ?_
    rw [← product]; nth_rw 2 [raised] at u
    linear_combination -d - 2 ^ N.shift * u + 2 ^ N.shift * split
  · values [dv, scale, stream, H.tok, String.reduceAppend, m4, m5 (by omega) (by omega), m6 (by omega) (by omega), carry, cd, x, s2, tp]
    exact ⟨dvd_or (by omega), dvd_eq (by omega), dvd_eq rfl, dvd_eq rfl, dvd_eq rfl⟩
theorem inner_fill (m : Laid W ⟨.cell, i, "inner/scale"⟩ [a, s, t] (N.scaleFields b V)) {share : Option (Ex × ℕ × ℕ)} {S j n} (hS : ∀ y ∈ share, y.1.val W e = S ∧ y.2 = (j, n) ∧ (0 < n ∧ 0 < j) ∧
    let z := round (S * halfSteps b N.less (N.code b V (e channel))) j + 2 ^ (n - 1); 0 ≤ z ∧ z < 2 ^ n) (hV : W ⟨.cell, i, "middle"⟩ [a, s, t, e channel] = V (e channel))
    (c : Laid W ⟨.cell, i, "inner"⟩ [a, s, t, e channel] (N.innerFields b V S j n (e channel))) (x : W ⟨.cell, i, "inner/x"⟩ [a, s, t, e channel] = halfSteps b N.less (N.code b V (e channel))) :
    (N.inner B i b share).own.At W e := by
  have k := of_decide_eq_true ok; have hc : e channel < Dims.width := channel_lt H.ok; have tb : N.top ≤ b - N.less := by omega
  have tm := times_fill (name := "inner") ok fits H m; have g := raw_range (V := V) ok (e channel)
  have cd := c.2.2.1 g.1 g.2; have s3 := c.2.2.2
  simp only [zero_add] at cd s3
  obtain ⟨cl, s4, -⟩ := clamps_fill (W := W) (e := e) (t := cell i "inner" (tok B [channel])) (top := N.shift + (b - N.less - N.top)) (first := N.shift + (b - N.less)) (by values [H.tok]; exact c.1) (by values [H.tok]; exact s3)
    (by values [H.tok]; exact clamp_top' c.1 ((Nat.sub_add_cancel tb).symm ▸ cd)) (raised_range ok fits.1 hc)
  values [H.tok] at s4
  refine tab_of (by values [H.tok]; exact c.1) (zero_append.2 ⟨cl.1, zero_cons.2 ⟨?_, ?_⟩⟩)
  · have u := cl.2
    values [tm, H.tok, hV, spell_mod c.2, cd, val_past] at u ⊢
    rw [← product, raw, u, raised]
    exact dvd_eq (by linear_combination -Int.mul_ediv_add_emod (N.product V (e channel)) (2 ^ N.shift))
  · obtain _ | ⟨y, _⟩ := share; · exact zero_nil
    obtain ⟨h1, rfl, h0, z⟩ := hS _ rfl
    rw [Ints.round, ← Int.add_mul_ediv_left _ _ (two_pow_pos j).ne', add_assoc, ← raised_eq h0.1 h0.2] at z
    replace s4 := s4 ((Int.ediv_nonneg_iff_of_pos (two_pow_pos j)).1 z.1) (by rw [add_comm j, pow_add]; exact Int.lt_mul_of_ediv_lt (two_pow_pos j) z.2)
    values [Option.elim, H.tok, show y.val W e = S from h1, x, cd, s4]
    exact ⟨dvd_eq (halfSteps_eq (by omega) _), dvd_eq rfl⟩
end Norm
end KL.Ten
