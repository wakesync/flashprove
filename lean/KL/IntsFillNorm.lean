-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsFillNorm.lean: a norm's tables can be filled when its words fit, and the lengths of its output. -/
import KL.IntsFillSteps
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {N : Norm} {w : Layer} {V : ℕ → ℤ}

def Laid (W : World) (n : Nm) (l : List ℕ) (fields : List (ℕ × ℤ)) : Prop := (∀ k, Bits (planes W n l) k) ∧ Spells (planes W n l) 0 fields
theorem laid_at {n g} (h : Filled W n g) (l) : Laid W n l (g l) := by
  have v : vals 0 (l.map .num) = l := by simp [vals, Ix.val, comp_def]
  have := h ⟨n, l.map .num⟩ 0 l rfl v
  unfold Cell.bits at this; rwa [v] at this
theorem dvd_or {x y : ℤ} (h : x = 0 ∨ y = 0) : prime ∣ x * y := mul_eq_zero.2 h ▸ dvd_zero _
theorem spell_mod {b f n x l} (h : Spells b f ((n, x % 2 ^ n) :: l)) : spell b f n = x % 2 ^ n := h.1 (Int.emod_nonneg _ (two_pow_pos n).ne') (Int.emod_lt_of_pos _ (two_pow_pos n))
def held' (y : ℤ) (low top : ℕ) : ℤ := max 0 (min (y / 2 ^ low) (2 ^ top - 1))
/-- What the clamp takes off, and its sign. -/
def excess (n : ℕ) (y : ℤ) (low top : ℕ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := (n, (y / 2 ^ low - held' y low top) % 2 ^ n) :: (1, if y / 2 ^ low < 0 then 1 else 0) :: l
theorem clamp_fill {c : Cell} {y low top f first n l} (s : Spells (c.bits W e) first (excess n y low top l)) (hT : spell (c.bits W e) f top = held' y low top)
    (h : -2 ^ n ≤ y / 2 ^ low ∧ y / 2 ^ low - (2 ^ top - 1) < 2 ^ n) : Zero (clampRules c f top first n) W e ∧ clamp y low top + 2 ^ low * signed (c.bits W e) first n = y := by
  have p := spell_mod s; have q : _ = if _ then _ else _ := spell_one.symm.trans (s.2.1 (by dsimp only; omega) (by dsimp only; omega))
  have := two_pow_pos top; have := two_pow_pos n; have d := Int.mul_ediv_add_emod y (2 ^ low)
  values [clampRules, hT, p, q, signed, spell_succ, clamp, pow_succ, held']
  split_ifs with u
  · rw [show max 0 (min (y / 2 ^ low) (2 ^ top - 1)) = 0 by omega, (floor_eq (q := -1) (r := y / 2 ^ low + 2 ^ n) (by ring) (by omega) (by omega)).2]
    exact ⟨by simp, by linarith⟩
  · rw [Int.emod_eq_of_lt (a := y / 2 ^ low - _) (by omega) (by omega)]
    exact ⟨⟨by simp, dvd_or (by omega)⟩, by linarith⟩
theorem clamp_upper {b f y low top} (h : Bits b (f + (low + top))) (e : spell b f (low + top) = clamp y low top) : spell b (f + low) top = held' y low top := by
  have := (spell_cut h f (low + top) low (by omega) le_rfl).1
  rw [Nat.add_sub_cancel_left, e] at this
  exact this.symm.trans (floor_eq rfl (Int.emod_nonneg _ (two_pow_pos _).ne') (Int.emod_lt_of_pos _ (two_pow_pos _))).1
theorem clamp_top' {b f y low top} (h : ∀ k, Bits b k) (e : spell b f (low + top) = clamp y low top) : spell b (f + low) top = held' y low top := clamp_upper (h _) e

namespace Norm
variable (N w V)
def squares : ℤ := ∑ c ∈ range N.width, V c * V c + word w ("words/" ++ N.name ++ "_eps")
def floor : ℤ := if N.floored then word w ("words/" ++ N.name ++ "_floor") else 0
def product (c : ℕ) : ℤ := N.target / N.length w V * V c
def raised (c : ℕ) : ℤ := N.product w V c / 2 ^ N.shift + 2 ^ 13 + 4
def rootFields : List (ℕ × ℤ) := let q := N.squares w V; let r := q.sqrt
  [(N.root, r), (N.root + 1, q - r * r), (N.root + 1, 2 * r - (q - r * r)), (N.floorBits, N.length w V - (r + 1)), (N.root, N.length w V - N.floor w)]
def scaleFields : List (ℕ × ℤ) := let L := N.length w V; let g := word w "words/gain" * L
  [(N.m, N.target / L), (N.root, N.target % L), (N.root, L - 1 - N.target % L), (32, (g + 2 ^ 31) % 2 ^ 32), (24, (N.row w V).carry), (N.spill, round g 32 - (N.row w V).carry)]
def restFields (c : ℕ) : List (ℕ × ℤ) := (N.shift, N.product w V c % 2 ^ N.shift) :: (N.top, held' (N.raised w V c) (14 - N.top) N.top) :: Ints.excess N.excess (N.raised w V c) (14 - N.top) N.top []
def innerFields (share : ℤ) (c : ℕ) : List (ℕ × ℤ) := (N.shift, N.product w V c % 2 ^ N.shift) :: (14, N.code w V c) ::
  Ints.excess N.excess (N.raised w V c) (14 - N.top) N.top [(26, share * sixteenths (N.code w V c) + 2049 * 2 ^ 14)]
/-- The excess has planes for all inputs. -/
def roomy : Bool := 0 < N.width ∧ 0 ≤ N.target ∧ 0 < N.shift ∧ 4 ≤ N.top ∧ N.top ≤ 14 ∧ -2 ^ N.excess ≤ (-N.target / 2 ^ N.shift + 2 ^ 13 + 4) / 2 ^ (14 - N.top) ∧
  (N.target / 2 ^ N.shift + 2 ^ 13 + 4) / 2 ^ (14 - N.top) - (2 ^ N.top - 1) < 2 ^ N.excess
/-- The length and m fit their planes. -/
def Fits : Prop := 0 ≤ word w ("words/" ++ N.name ++ "_eps") ∧ (0 ≤ N.floor w ∧ N.floor w ≤ 2 ^ N.floorBits) ∧ N.length w V < 2 ^ N.root ∧ N.target / N.length w V < 2 ^ N.m
variable {N w V}
theorem sqrt_is {q : ℤ} (h : 0 ≤ q) : 0 ≤ q.sqrt ∧ q.sqrt * q.sqrt ≤ q ∧ q < (q.sqrt + 1) * (q.sqrt + 1) := by
  lift q to ℕ using h
  rw [Int.sqrt, Int.toNat_natCast]; exact_mod_cast And.intro (Nat.zero_le _) (And.intro (Nat.sqrt_le q) (Nat.lt_succ_sqrt q))
theorem length_eq : N.length w V = max ((N.squares w V).sqrt + 1) (N.floor w) := rfl
theorem products (ok : N.roomy) (h : 0 ≤ word w ("words/" ++ N.name ++ "_eps")) : ∑ c ∈ range N.width, N.product w V c ^ 2 ≤ N.target ^ 2 := by
  have r := sqrt_is (q := N.squares w V) (add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) h); have l := length_eq (N := N) (w := w) (V := V)
  have m := Int.ediv_nonneg (of_decide_eq_true ok).2.1 (show 0 ≤ N.length w V by omega)
  have := mul_self_le_mul_self (a := (N.squares w V).sqrt + 1) (b := N.length w V) (by omega) (by omega)
  simp only [product, mul_pow, ← mul_sum, sq (V _)]
  exact (mul_le_mul_of_nonneg_left (c := N.length w V ^ 2) (by unfold squares at *; linarith) (sq_nonneg _)).trans
    (mul_pow _ (N.length w V) 2 ▸ pow_le_pow_left₀ (mul_nonneg m (by omega)) (Int.ediv_mul_le _ (by omega)) 2)
theorem raised_range (ok : N.roomy) (h : 0 ≤ word w ("words/" ++ N.name ++ "_eps")) {c} (hc : c < N.width) :
    -2 ^ N.excess ≤ N.raised w V c / 2 ^ (14 - N.top) ∧ N.raised w V c / 2 ^ (14 - N.top) - (2 ^ N.top - 1) < 2 ^ N.excess := by
  have k := of_decide_eq_true ok
  have p := abs_le.1 (abs_le_of_sq_le_sq ((single_le_sum (f := fun c => N.product w V c ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hc)).trans (products ok h)) k.2.1)
  have m {x y : ℤ} (h : x ≤ y) := Int.ediv_le_ediv (two_pow_pos (14 - N.top)) (add_le_add_left (add_le_add_left (Int.ediv_le_ediv (two_pow_pos N.shift) h) (2 ^ 13)) 4)
  have := m p.1; have := m p.2; unfold raised; omega
theorem code_range (ok : N.roomy) (c) : 0 ≤ N.code w V c ∧ N.code w V c < 2 ^ 14 := Nat.sub_add_cancel (of_decide_eq_true ok).2.2.2.2.1 ▸ clamp_range ..
variable (ok : N.roomy) (fits : N.Fits w V) (hw : W.weights i = w) (H : Here B a s t e) {key : String} (hV : ∀ c < N.width, W ⟨.cell, i, key⟩ [a, s, t, c] = V c)
  (r : Laid W ⟨.cell, i, N.name ++ "/length"⟩ [a, s, t] (N.rootFields w V)) (m : Laid W ⟨.cell, i, N.name ++ "/scale"⟩ [a, s, t] (N.scaleFields w V))
include ok H in
theorem channel_lt : e N.channel < N.width := by have := H.ok N.channel; have := (of_decide_eq_true ok).1; simp at *; omega
include ok fits H m in
theorem times_fill : (N.times B i).val W e = N.target / N.length w V := by
  values [Norm.times, scale, H.tok]
  exact m.2.1 (Int.ediv_nonneg (of_decide_eq_true ok).2.1 (fits.2.1.1.trans (le_max_right ..))) fits.2.2.2
include ok fits hw H hV r m
theorem words_fill (more) : (N.words B i key more).At W e ∧ (N.divisor B i).val W e = N.length w V := by
  have q := sqrt_is (q := N.squares w V) (add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) fits.1); have l := length_eq (N := N) (w := w) (V := V)
  obtain ⟨-, f, f1, -⟩ := id fits
  have := Int.emod_nonneg N.target (show N.length w V ≠ 0 by omega); have := Int.emod_lt_of_pos N.target (show 0 < N.length w V by omega)
  obtain ⟨b, r1, r2, r3, r4, r5, -⟩ := r
  have tm := times_fill ok fits H m
  obtain ⟨b', -, m2, m3, -⟩ := m
  dsimp only at r1 r2 r3 r4 r5 m2 m3
  rw [zero_add] at r2 r3 r4 r5 m2 m3; rw [pow_succ] at r2 r3; rw [show N.root + (N.root + 1) = 2 * N.root + 1 by omega] at r3 r4 r5
  rw [show 2 * N.root + 1 + (N.root + 1) = 3 * N.root + 2 by omega] at r4 r5; have := two_pow_pos N.floorBits
  have u : N.squares w V - (N.squares w V).sqrt * (N.squares w V).sqrt ≤ 2 * (N.squares w V).sqrt := by linarith
  replace r1 := r1 (by omega) (by omega); replace r2 := r2 (by omega) (by omega); replace r3 := r3 (by omega) (by omega); replace r4 := r4 (by omega) (by omega); replace r5 := r5 (by omega) (by omega)
  have sh : (N.short B i).val W e = N.length w V - ((N.squares w V).sqrt + 1) := by
    unfold short; unfold floor at l; split_ifs at l ⊢
    exacts [by values [roots, H.tok, r4], by rw [Ex.val_zero]; omega]
  have dv : (N.divisor B i).val W e = N.length w V := by values [divisor, sh, roots, H.tok, r1]; ring
  have sq := H.sum (W := W) N.channel (x := held i key (tok B [N.channel]) * held i key (tok B [N.channel])) (f := fun c => V c * V c) (n := N.width) (by have := (of_decide_eq_true ok).1; simp; omega)
    fun c hc H => by values [H.tok, hV c hc]
  refine ⟨⟨zero_append.2 ⟨?_, ?_⟩, by simp only [words, List.forall_mem_cons, roots, scale, bits_cell, H.tok]; exact ⟨b _, b' _, by simp⟩, by simp [words]⟩, dv⟩
  · values [sq, dv, tm, roots, scale, H.tok, r1, r2, r3, m2 (by omega) (by omega), m3 (by omega) (by omega), hw]
    exact ⟨dvd_eq (by rw [squares]; ring), dvd_eq (by ring), dvd_eq (Int.ediv_mul_add_emod ..), dvd_eq (by ring)⟩
  · split_ifs with c; swap; · exact zero_nil
    values [sh, dv, roots, H.tok, r5, hw]
    exact ⟨dvd_or (by omega), dvd_eq (by rw [floor, if_pos c]; ring)⟩
theorem outer_bits (gain : 0 ≤ word w "words/gain" ∧ round (word w "words/gain" * N.length w V) 32 < 2 ^ N.spill) (rest : Laid W ⟨.cell, i, "stream/rest"⟩ [a, s, t, e N.channel] (N.restFields w V (e N.channel)))
    (code : Bits (planes W ⟨.cell, i, "stream"⟩ [a, s, t, e N.channel]) 14) (cd : spell (planes W ⟨.cell, i, "stream"⟩ [a, s, t, e N.channel]) 0 14 = N.code w V (e N.channel)) (x : W ⟨.cell, i, "stream/x"⟩ [a, s, t, e N.channel] = sixteenths (N.code w V (e N.channel)))
    (carry : W ⟨.cell, i, "carry"⟩ [a, s, t] = (N.row w V).carry) : (N.outer B i key).At W e := by
  have k := of_decide_eq_true ok; have hc := channel_lt ok H
  obtain ⟨p, dv⟩ := words_fill ok fits hw H hV r m (56 + N.spill)
  have tp := clamp_upper (f := 0) (by rwa [zero_add, Nat.sub_add_cancel k.2.2.2.2.1]) ((Nat.sub_add_cancel k.2.2.2.2.1).symm ▸ cd)
  have := two_pow_pos N.top
  obtain ⟨b, s1⟩ := rest
  have s2 := s1.2.1 (le_max_left ..) (by simp only [held']; omega)
  have cl := clamp_fill (W := W) (e := e) (c := cell i "stream/rest" (tok B [N.channel])) (f := N.shift) (first := N.shift + N.top) (by values [H.tok]; simpa using s1.2.2) (by values [H.tok]; simpa using s2) (raised_range ok fits.1 hc)
  obtain ⟨-, -, -, m4⟩ := m.2
  have g := mul_nonneg (b := N.length w V) gain.1 (fits.2.1.1.trans (le_max_right ..)); have g' := gain.2
  have m5 := m4.2.1; have m6 := m4.2.2.1; replace m4 := spell_mod m4
  simp only [zero_add, row, round, show N.m + N.root + N.root = N.m + 2 * N.root by omega, show N.m + 2 * N.root + 32 + 24 = N.m + 2 * N.root + 56 by omega] at m4 m5 m6 s2 tp carry g'
  refine .all (List.forall_mem_cons.2 ⟨p, List.forall_mem_cons.2 ⟨tab_of (by values [H.tok]; exact b) (zero_append.2 ⟨cl.1, ?_⟩), List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, by simp only [List.forall_mem_singleton, stream, bits_cell, H.tok]; exact code, by simp⟩⟩⟩)
  · have u := cl.2
    have split := spell_add (b := planes W ⟨.cell, i, "stream"⟩ [a, s, t, e N.channel]) (first := 0) (14 - N.top) N.top
    rw [Nat.sub_add_cancel k.2.2.2.2.1, cd, zero_add, tp, Norm.code, ← product, ← raised] at split
    values [times_fill ok fits H m, stream, H.tok, hV _ hc, spell_mod s1, s2] at u ⊢
    have d := Int.mul_ediv_add_emod (N.product w V (e N.channel)) (2 ^ N.shift)
    refine dvd_eq ?_
    rw [← product]; nth_rw 2 [raised] at u
    linear_combination -d - 2 ^ N.shift * u + 2 ^ N.shift * split
  · values [dv, scale, stream, Norm.x, H.tok, hw, m4, m5 (by omega) (by omega), m6 (by omega) (by omega), carry, cd, x, sixteenths, s2, tp]
    exact ⟨dvd_or (by omega), dvd_eq (by omega), dvd_eq rfl, dvd_eq rfl, dvd_eq rfl⟩
omit hw hV r in
theorem inner_fill {share : Option Ex} {S} (hS : ∀ y ∈ share, y.val W e = S) (h0 : 0 ≤ S ∧ S ≤ 2048) (hV : W ⟨.cell, i, "middle"⟩ [a, s, t, e N.channel] = V (e N.channel))
    (c : Laid W ⟨.cell, i, "inner"⟩ [a, s, t, e N.channel] (N.innerFields w V S (e N.channel))) (x : W ⟨.cell, i, "inner/x"⟩ [a, s, t, e N.channel] = sixteenths (N.code w V (e N.channel))) :
    (N.inner B i share).own.At W e := by
  have k := of_decide_eq_true ok; have hc := channel_lt ok H; have g := code_range (w := w) (V := V) ok (e N.channel)
  have cd := c.2.2.1 g.1 g.2; have s3 := c.2.2.2; have s4 := s3.2.2.1
  simp only [zero_add] at cd s3 s4
  have cl := clamp_fill (W := W) (e := e) (c := N.table B i) (f := N.shift + (14 - N.top)) (first := N.shift + 14) (by values [table, H.tok]; exact s3)
    (by values [table, H.tok]; exact clamp_top' c.1 ((Nat.sub_add_cancel k.2.2.2.2.1).symm ▸ cd)) (raised_range ok fits.1 hc)
  refine tab_of (by values [table, H.tok]; exact c.1) (zero_append.2 ⟨cl.1, zero_cons.2 ⟨?_, ?_⟩⟩)
  · have u := cl.2
    values [times_fill ok fits H m, table, H.tok, hV, spell_mod c.2, cd] at u ⊢
    rw [← product, Norm.code, ← product, ← raised, u, raised]
    exact dvd_eq (by linear_combination -Int.mul_ediv_add_emod (N.product w V (e N.channel)) (2 ^ N.shift))
  · cases share; · exact zero_nil
    values [Option.elim, innerX, table, H.tok, hS _ rfl, x, cd, s4 (by unfold sixteenths; nlinarith) (by unfold sixteenths; nlinarith)]
    exact ⟨dvd_eq rfl, dvd_eq rfl⟩
end Norm

theorem minkowski {ι} {S : Finset ι} {u r : ι → ℤ} {A C : ℤ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : ∑ c ∈ S, u c ^ 2 ≤ A ^ 2) (hr : ∑ c ∈ S, r c ^ 2 ≤ C ^ 2) : ∑ c ∈ S, (u c + r c) ^ 2 ≤ (A + C) ^ 2 := by
  have := (abs_le.1 (abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq S u r).trans (mul_pow A C 2 ▸ mul_le_mul hu hr (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))) (mul_nonneg hA hC))).2
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]; linarith
/-- A row that is at most a rounding of another. -/
theorem rounded_short {ι} {S : Finset ι} {x u : ι → ℤ} {K R A h L : ℤ} (hK : 0 < K) (hR : 0 ≤ R) (hA : 0 ≤ A) (hh : 0 ≤ h) (hn : S.card ≤ h ^ 2) (hu : ∑ c ∈ S, u c ^ 2 ≤ A ^ 2)
    (hx : ∀ c ∈ S, K * |x c| ≤ |u c| + R) (hL : A + h * R ≤ K * L) : ∑ c ∈ S, x c ^ 2 ≤ L ^ 2 := by
  have := minkowski (u := fun c => |u c|) (r := fun _ => R) hA (mul_nonneg hh hR) (by simpa using hu) (by rw [sum_const, nsmul_eq_mul, mul_pow]; exact mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  refine le_of_mul_le_mul_left ?_ (pow_pos hK 2)
  rw [mul_sum, ← mul_pow]
  exact (sum_le_sum fun c m => by rw [← sq_abs (x c), ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hx c m) 2).trans (this.trans (pow_le_pow_left₀ (by positivity) hL 2))
/-- The lengths of x, of the next matrices' input and of a fine head's. -/
theorem Norm.lengths (ok : N.roomy) (he : 0 ≤ word w ("words/" ++ N.name ++ "_eps")) {h L : ℤ} (hh : 0 ≤ h) (hn : N.width ≤ h ^ 2) (hL : N.target ≤ 2 ^ N.shift * (8 * L)) :
    ∑ c ∈ range N.width, sixteenths (N.code w V c) ^ 2 ≤ (16 * L + h) ^ 2 ∧ ∑ c ∈ range N.width, (2 * (N.code w V c / 8 - 1024)) ^ 2 ≤ (2 * L + h) ^ 2 ∧
    ∑ c ∈ range N.width, ((sixteenths (N.code w V c) + 3) / 8) ^ 2 ≤ (2 * L + h) ^ 2 := by
  have k := of_decide_eq_true ok; have p := two_pow_pos N.shift
  have near (c) : let y := N.product w V c / 2 ^ N.shift; let z := N.code w V c - 8196; z = y ∨ 8 ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ -8 := by
    have := k.2.2.2.1; have := k.2.2.2.2.1
    simp only [Norm.code, clamp, ← Norm.product.eq_1]
    generalize N.top = n at *; interval_cases n <;> omega
  have one (j : ℤ) (hj : 0 < j) (g : ℤ → ℤ) (L') (hL' : 16 * L + h * j ≤ j * L') (hg : ∀ y z, z = y ∨ 8 ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ -8 → j * |g z| ≤ (if 0 ≤ y then 2 * y else -2 * y - 2) + j) :
      ∑ c ∈ range N.width, g (N.code w V c - 8196) ^ 2 ≤ L' ^ 2 :=
    rounded_short (u := fun c => 2 * N.product w V c) (A := 2 * N.target) (K := 2 ^ N.shift * j) (R := 2 ^ N.shift * j) (by positivity) (by positivity) (by omega) hh (by simpa using hn)
      (by simp only [mul_pow, ← mul_sum]; linarith [Norm.products (V := V) ok he]) (fun c _ => by
        have := mul_le_mul_of_nonneg_left (hg _ _ (near c)) p.le
        have := Int.mul_ediv_add_emod (N.product w V c) (2 ^ N.shift); have := Int.emod_nonneg (N.product w V c) p.ne'; have := Int.emod_lt_of_pos (N.product w V c) p
        have := le_abs_self (2 * N.product w V c); have := neg_abs_le (2 * N.product w V c)
        split_ifs at * <;> linarith) (by linarith [mul_le_mul_of_nonneg_left hL' p.le])
  exact ⟨by simpa using one 1 (by omega) (fun z => sixteenths (z + 8196)) _ (by omega) fun y z h => by rw [sixteenths, abs_eq_max_neg]; omega,
    by simpa using one 8 (by omega) (fun z => 2 * ((z + 8196) / 8 - 1024)) _ (by omega) fun y z h => by rw [abs_eq_max_neg]; omega,
    by simpa using one 8 (by omega) (fun z => (sixteenths (z + 8196) + 3) / 8) _ (by omega) fun y z h => by rw [sixteenths, abs_eq_max_neg]; omega⟩
end KL.Ints
