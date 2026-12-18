-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The fingerprint's polynomial N and the binary end's polynomial T, on plain values. -/
import Direct.FingerprintReduce
import Direct.Slab
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Bin
variable {p : ℕ} [Big p]

/-! ## Bits of elements -/
def bitsOfE (e : E) (j : ℕ) : ZMod p := if (e.co (j / 64)).toNat.testBit (j % 64) then 1 else 0
theorem bitsOfE_bit (e j) : IsBit (bitsOfE (p := p) e j) := by unfold bitsOfE IsBit; split <;> simp
theorem sum_128 {R : Type} [AddCommMonoid R] (f : ℕ → R) : ∑ j ∈ range 128, f j = ∑ h ∈ range 2, ∑ i ∈ range 64, f (64 * h + i) := by
  rw [show 128 = 64 + 64 from rfl, sum_range_add]; simp [sum_range_succ _ 1]
theorem unitE_at (h) {i} (hi : i < 64) : unitE (64 * h + i) = y ^ h * x ^ i := by
  rw [unitE, show (64 * h + i) / 64 = h by omega, show (64 * h + i) % 64 = i by omega]
theorem spell_bitsOfE (e : E) : spell 128 (bitsOfE (p := p) e) = e := by
  conv_rhs => rw [← words e]
  rw [spell, sum_128]
  refine sum_congr rfl fun h _ => ?_
  rw [word_bits, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [unitE_at h this, bitsOfE, show (64 * h + i) / 64 = h by omega, show (64 * h + i) % 64 = i by omega]
  split <;> simp [least_one]
theorem spell_congr {n} {a b : ℕ → ZMod p} (h : ∀ j < n, a j = b j) : spell n a = spell n b :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]
theorem spell_inj {a b : ℕ → ZMod p} (ha : ∀ j < 128, IsBit (a j)) (hb : ∀ j < 128, IsBit (b j)) (e : spell 128 a = spell 128 b) :
    ∀ j < 128, a j = b j := fun j hj => by
  have := apart (b := fun h i => (a (64 * h + i)).valMinAbs - (b (64 * h + i)).valMinAbs) (fun h hh i hi => by
    have lt : 64 * h + i < 128 := by unfold extTop at hh; omega
    rcases ha _ lt with u | u <;> rcases hb _ lt with v | v <;> simp [u, v, least_one, CharTwo.neg_eq]) (by
    rw [spell, spell, sum_128, sum_128, ← sub_eq_zero] at e; simp only [← sum_sub_distrib] at e
    exact Eq.trans (sum_congr rfl fun h _ => sum_congr rfl fun i hi => by rw [unitE_at h (mem_range.1 hi)]; ring) e)
    (j / 64) (by unfold extTop; omega) (j % 64) (by omega)
  rw [Nat.div_add_mod] at this
  rcases ha _ hj with u | u <;> rcases hb _ hj with v | v <;> simp_all [least_one]
theorem spell_low (a : ℕ → ZMod p) : spell 128 (fun j => if j < 64 then a j else 0) = spell 64 a := by
  rw [spell, show 128 = 64 + 64 from rfl, sum_range_add, sum_eq_zero (f := fun j => _ * unitE (64 + j)) (by simp), add_zero]
  exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
/-- 64 bits that spell an element are its low bits, and it has no others. -/
theorem bits_of_spell {a : ℕ → ZMod p} (ha : ∀ j < 64, IsBit (a j)) {e} (h : spell 64 a = e) :
    ∀ j < 128, bitsOfE e j = if j < 64 then a j else 0 :=
  spell_inj (fun _ _ => bitsOfE_bit ..) (fun j _ => by split; exacts [ha _ ‹_›, .inl rfl]) (by rw [spell_bitsOfE, spell_low, h])

/-! ## The fingerprint. A slab's first is the number of its first chunk. -/
def _root_.Readable.Factors.map {α β : Type} (k : Factors α) (f : α → β) : Factors β := ⟨f k.b1, f k.b2, f k.d, f k.c1, f k.c2⟩
def _root_.Readable.Factors.All {α : Type} (k : Factors α) (P : α → Prop) : Prop := P k.b1 ∧ P k.b2 ∧ P k.d ∧ P k.c1 ∧ P k.c2
section
variable {R S : Type} [CommSemiring R] [CommSemiring S]
/-- One table's sum of b1 b2 d c1 c2 x pair. -/
def Slab.print (t : Slab) (c : ℕ) (k : Factors (ℕ → R)) (pair : (card j1 a j2 q : ℕ) → R) : R :=
  ∑ card ∈ range c, ∑ j1 ∈ range t.J1, ∑ a ∈ range t.A, ∑ j2 ∈ range t.J2, ∑ q ∈ range (t.rows / 2),
    k.b1 (a % 4096) * k.b2 (a / 4096) * k.d q * k.c1 card * k.c2 (t.first + t.J2 * j1 + j2) * pair card j1 a j2 q
def print (ts : List Slab) (c : ℕ) (k : Factors (ℕ → R)) (pair : Slab → (card j1 a j2 q : ℕ) → R) : R :=
  (ts.map fun t => t.print c k (pair t)).sum
theorem print_map (φ : R →+* S) (ts c k pair) :
    φ (print ts c k pair) = print ts c (k.map (φ ∘ ·)) fun t card j1 a j2 q => φ (pair t card j1 a j2 q) := by
  simp [print, Slab.print, map_list_sum, Function.comp_def, Factors.map]
theorem print_congr {ts c} {k : Factors (ℕ → R)} {u v : Slab → (card j1 a j2 q : ℕ) → R}
    (h : ∀ t ∈ ts, ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, ∀ q < t.rows / 2, u t card j1 a j2 q = v t card j1 a j2 q) :
    print ts c k u = print ts c k v := congrArg List.sum <| List.map_congr_left fun t m => sum_congr rfl fun _ a => sum_congr rfl fun _ b =>
  sum_congr rfl fun _ c => sum_congr rfl fun _ d => sum_congr rfl fun _ e => by simp only [mem_range] at *; rw [h t m _ a _ b _ c _ d _ e]
end
theorem print_value {S : Type} [CommSemiring S] (u v : S) (ts c k pair) : valueAt u v (print ts c k pair) =
    print ts c (k.map (valueAt u v ∘ ·)) fun t card j1 a j2 q => valueAt u v (pair t card j1 a j2 q) := print_map (R := Bivariate) (valueAt u v) ..
/-- Row number row of the forms of a column x. -/
def formRow {R : Type} [CommSemiring R] (slots n width : ℕ) (coef : ℕ → ℕ → R) (x : ℕ → R) (row : ℕ) : R :=
  ∑ slot ∈ range slots, ∑ form ∈ range n, ∑ plane ∈ range width, (if row = n * slot + form then 1 else 0) * coef form plane * x (width * slot + plane)
/-- The 64 bits of a pair of rows. -/
def Slab.pair (t : Slab) (θ : Tabs (ZMod p)) (card j1 a j2 q j : ℕ) : ZMod p := t.entry θ card j1 a j2 (2 * q + j / 32) (j % 32)
def Slab.Bits (t : Slab) (c : ℕ) (θ : Tabs (ZMod p)) : Prop :=
  ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, ∀ row < t.rows, ∀ lane < 32, IsBit (t.entry θ card j1 a j2 row lane)
section
variable (ts : List Slab) (c : ℕ) (k : Factors (List ℕ → ZMod p)) (θ : Tabs (ZMod p))
/-- **The true N**, of coin bits on (bit, number). -/
def trueN : Bivariate := print ts c (k.map fun b n => ofBitsW 128 (b [·, n])) fun t card j1 a j2 q => ofBitsW 64 (t.pair θ card j1 a j2 q)
/-- The same sum in E. -/
def printE : E := print ts c (k.map fun b n => spell 128 (b [·, n])) fun t card j1 a j2 q => spell 64 (t.pair θ card j1 a j2 q)
/-- The same sum at a point mod p. -/
def printAt (u v : ZMod p) : ZMod p := print ts c (k.map fun b n => ∑ j ∈ range 128, b [j, n] * (u ^ (j / 64) * v ^ (j % 64)))
  fun t card j1 a j2 q => ∑ j ∈ range 64, t.pair θ card j1 a j2 q j * (u ^ (j / 64) * v ^ (j % 64))
theorem trueN_fits : (trueN ts c k θ).Fits 5 378 := by
  have a (b : ℕ → ZMod p) : (ofBitsW 128 b).Fits 1 63 := ofBitsW_fits 128 b
  have b (b : ℕ → ZMod p) : (ofBitsW 64 b).Fits 0 63 := ofBitsW_fits 64 b
  unfold trueN print Slab.print Factors.map
  refine .list fun _ _ => .sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .sum fun _ _ => ?_
  dsimp only
  rw [show 378 = 63 + 63 + 63 + 63 + 63 + 63 by norm_num, show 5 = 1 + 1 + 1 + 1 + 1 + 0 by norm_num]
  exact (((((a _).mul (a _)).mul (a _)).mul (a _)).mul (a _)).mul (b _)
theorem trueN_count : valueAt 1 1 (trueN ts c k θ) ≤ 128 ^ 5 * 32 * c * (ts.map fun t => t.J1 * t.A * t.J2 * t.rows).sum := by
  rw [trueN, print_value, print, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun t _ => ?_
  have all {n} {f : ℕ → ℕ} {b} (h : ∀ i, f i ≤ b) : ∑ i ∈ range n, f i ≤ n * b := (sum_le_card_nsmul _ _ b fun i _ => h i).trans_eq (by simp)
  refine (all fun _ => all fun _ => all fun _ => all fun _ => all (b := 128 * 128 * 128 * 128 * 128 * 64) fun _ => ?_).trans ?_
  · simp only [Factors.map, Function.comp_apply]
    with_reducible exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ofBitsW_count 128 _)
      (ofBitsW_count 128 _)) (ofBitsW_count 128 _)) (ofBitsW_count 128 _)) (ofBitsW_count 128 _)) (ofBitsW_count 64 _)
  · calc _ = 128 ^ 5 * 32 * c * (t.J1 * t.A * t.J2 * (t.rows / 2 * 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.div_mul_le_self ..
variable {ts c k θ} (coins : k.All fun b => ∀ l, IsBit (b l)) (bits : ∀ t ∈ ts, t.Bits c θ)
include bits in
theorem pair_bits : ∀ t ∈ ts, ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ j2 < t.J2, ∀ q < t.rows / 2, ∀ j < 64, IsBit (t.pair θ card j1 a j2 q j) :=
  fun t m _ a _ b _ c _ d _ e _ f => bits t m _ a _ b _ c _ d _ (by omega) _ (by omega)
include coins bits
theorem trueN_E : valueAt y x (trueN ts c k θ) = printE ts c k θ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := coins
  rw [trueN, print_value, printE, print_congr fun t m _ a _ b _ c _ d _ e => ofBitsW_spell (pair_bits bits t m _ a _ b _ c _ d _ e)]
  simp only [Factors.map, Function.comp_def, ofBitsW_spell fun _ _ => h1 _, ofBitsW_spell fun _ _ => h2 _, ofBitsW_spell fun _ _ => h3 _,
    ofBitsW_spell fun _ _ => h4 _, ofBitsW_spell fun _ _ => h5 _]
theorem trueN_at (u v) : valueAt u v (trueN ts c k θ) = printAt ts c k θ u v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := coins
  rw [trueN, print_value, printAt, print_congr fun t m _ a _ b _ c _ d _ e => ofBitsW_at (pair_bits bits t m _ a _ b _ c _ d _ e) u v]
  simp only [Factors.map, Function.comp_def, ofBitsW_at fun _ _ => h1 _, ofBitsW_at fun _ _ => h2 _, ofBitsW_at fun _ _ => h3 _,
    ofBitsW_at fun _ _ => h4 _, ofBitsW_at fun _ _ => h5 _]
end

/-- What the point makes true: N is P mod p if they agree there. -/
def PointTells (Y X : ℕ) (N : ℕ → ℕ → ZMod p) (P : Bivariate) (u v : ZMod p) : Prop :=
  ∑ h ∈ range Y, ∑ i ∈ range X, u ^ h * v ^ i * N h i = valueAt u v P → ∀ h < Y, ∀ i < X, N h i = P.co h i
theorem point_tells (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {a b Y X} {P : Bivariate} (fits : P.Fits a b) (ha : a ≤ Y) (hb : b ≤ X) (low : Y + X < 2 ^ 127) (N) :
    Pr [2] (fun raw => ¬ PointTells (Y + 1) (X + 1) N P (Made.points.val gen (raw 0) [0]) (Made.points.val gen (raw 0) [1])) ≤ up (slack * (Y + X : ℕ) / p) := by
  refine le_trans ?_
    (RulesKit.point_catch (counts := [2]) gen 0 Y X (by decide) (by decide) low fun l => N (l.getD 0 0) (l.getD 1 0) - P.co (l.getD 0 0) (l.getD 1 0))
  refine Pr_mono fun raw bad good => bad fun e h hh i hi => sub_eq_zero.1 (good ?_ h (by omega) i (by omega))
  rw [fits.value (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb), ← sub_eq_zero] at e
  simp only [← sum_sub_distrib] at e
  exact Eq.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring) e

/-- **Steps 1 to 3**: the parities spell the sum in E. -/
theorem parities_spell {ts c k} {θ : Tabs (ZMod p)} (coins : k.All fun b => ∀ l, IsBit (b l)) (bits : ∀ t ∈ ts, t.Bits c θ) {w N u v}
    (hw : w = reducedWidth 6 384 (128 ^ 5 * 32 * c * (ts.map fun t => t.J1 * t.A * t.J2 * t.rows).sum)) (narrow : w ≤ 126)
    (tells : PointTells 6 384 N (trueN ts c k θ) u v) (total : ∑ h ∈ range 6, ∑ i ∈ range 384, u ^ h * v ^ i * N h i = printAt ts c k θ u v)
    {π half : ℕ → ZMod p} (odd : ∀ j < 128, IsBit (π j)) (small : ∀ j < 128, ∃ n : ℤ, |n| ≤ 2 ^ (w - 1) ∧ half j = n)
    (split : ∀ j < 128, reduced 6 384 N j = π j + 2 * half j) : spell 128 π = printE ts c k θ := by
  rw [← trueN_E coins bits]
  refine spell_of_split (trueN_fits ..) (by decide) (by decide) reduces_N (trueN_count ..) (hw ▸ narrow) (tells (by rw [total, trueN_at coins bits])) odd fun j hj => ?_
  obtain ⟨n, a, b⟩ := small j hj
  exact ⟨n, a.trans (pow_le_pow_right₀ one_le_two (by omega)), by rw [split j hj, b]⟩

/-! ## The end: weights in E on elements that are given by their bits -/
section
variable (all : List (E × (ℕ → ZMod p)))
/-- **The true T.** -/
def trueT : Bivariate := (all.map fun q => ofBitsW 128 (bitsOfE (p := p) q.1) * ofBitsW 128 q.2).sum
theorem trueT_fits : (trueT all).Fits 2 126 := .list fun _ _ => (ofBitsW_fits 128 _).mul (ofBitsW_fits 128 _)
theorem trueT_count : valueAt 1 1 (trueT all) ≤ 128 ^ 2 * all.length := by
  rw [trueT, map_list_sum, List.map_map]
  refine (List.sum_le_card_nsmul _ (128 * 128) (List.forall_mem_map.2 fun q _ => ?_)).trans_eq (by simp [mul_comm])
  rw [Function.comp_apply, map_mul]; exact Nat.mul_le_mul (ofBitsW_count ..) (ofBitsW_count ..)
variable {all} (bits : ∀ q ∈ all, ∀ j < 128, IsBit (q.2 j))
include bits
theorem trueT_E : valueAt y x (trueT all) = (all.map fun q => q.1 * spell 128 q.2).sum := by
  rw [trueT, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun q m => ?_)
  rw [Function.comp_apply, map_mul, ofBitsW_spell fun _ _ => bitsOfE_bit .., spell_bitsOfE, ofBitsW_spell (bits q m)]
theorem trueT_at (u v : ZMod p) : valueAt u v (trueT all) = (all.map fun q => (∑ j ∈ range 128, bitsOfE q.1 j * (u ^ (j / 64) * v ^ (j % 64))) *
    ∑ j ∈ range 128, q.2 j * (u ^ (j / 64) * v ^ (j % 64))).sum := by
  rw [trueT, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun q m => ?_)
  rw [Function.comp_apply, map_mul, ofBitsW_at fun _ _ => bitsOfE_bit .., ofBitsW_at (bits q m)]
/-- **The end**: the weighted elements add up to φ. -/
theorem end_spell {w} {T : ℕ → ℕ → ZMod p} (hw : w = reducedWidth 3 128 (128 ^ 2 * all.length)) (narrow : w ≤ 126) (pos : 0 < w) (isT : ∀ h < 3, ∀ i < 128, T h i = (trueT all).co h i)
    {digit : ℕ → ℕ → ZMod p} (digits : ∀ j < 128, ∀ b < w, IsBit (digit j b)) (split : ∀ j < 128, reduced 3 128 T j = ∑ b ∈ range w, 2 ^ b * digit j b)
    {φ} (lowest : ∀ j < 128, digit j 0 = bitsOfE φ j) : (all.map fun q => q.1 * spell 128 q.2).sum = φ := by
  rw [← trueT_E bits, ← spell_bitsOfE (p := p) φ, ← spell_congr lowest]
  refine (spell_of_split (trueT_fits _) (by decide) (by decide) reduces_T (trueT_count _) (hw ▸ narrow) isT (fun j hj => digits j hj 0 pos) fun j hj => ?_).symm
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine ⟨(∑ b ∈ range w, 2 ^ b * bitOf (digit j (b + 1)) : ℕ), ?_, ?_⟩
  · rw [Nat.abs_cast]
    have : ∑ b ∈ range w, 2 ^ b * bitOf (digit j (b + 1)) ≤ 2 ^ 125 :=
      (sum_le_sum (g := (2 ^ ·)) fun b _ => by unfold bitOf; split <;> simp).trans
        ((Nat.geomSum_lt le_rfl fun _ => mem_range.1).le.trans (Nat.pow_le_pow_right two_pos (by omega)))
    exact_mod_cast this
  · rw [split j hj, sum_range_succ']; push_cast
    rw [mul_sum, add_comm, pow_zero, one_mul]
    exact congrArg _ (sum_congr rfl fun b hb => by rw [(digits j hj _ (Nat.succ_lt_succ (mem_range.1 hb))).cast]; ring)
end

/-! ## Honest values -/
/-- Bit b of number j of the reduction. -/
def digitOfReduced (Y X : ℕ) (P : Bivariate) (j b : ℕ) : ZMod p := if (reduced Y X P.co j).testBit b then 1 else 0
def halfOfReduced (Y X : ℕ) (P : Bivariate) (j : ℕ) : ℕ := reduced Y X P.co j / 2
theorem digit_bit (Y X P j b) : IsBit (digitOfReduced (p := p) Y X P j b) := by unfold digitOfReduced IsBit; split <;> simp
theorem honest_split (Y X P j) : reduced Y X (fun h i => (P.co h i : ZMod p)) j = digitOfReduced Y X P j 0 + 2 * (halfOfReduced Y X P j : ZMod p) := by
  rw [← reduced_cast, digitOfReduced, halfOfReduced]
  generalize reduced Y X P.co j = r
  conv_lhs => rw [← Nat.mod_add_div r 2]
  rcases Nat.mod_two_eq_zero_or_one r with e | e <;> simp [Nat.testBit_zero, e]
variable {P : Bivariate} {a b Y X largest : ℕ} (fits : P.Fits a b) (ha : a < Y) (hb : b < X) (count : valueAt 1 1 P ≤ largest)
include fits ha hb count
theorem honest_lt (j) : reduced Y X P.co j < 2 ^ reducedWidth Y X largest := reduced_lt (le_trans (by simp [fits.value ha hb]) count) j
theorem honest_half (j) : halfOfReduced Y X P j < 2 ^ (reducedWidth Y X largest - 1) := by
  have := honest_lt fits ha hb count j
  unfold halfOfReduced
  rcases e : reducedWidth Y X largest with _ | w <;> rw [e] at this <;> simp [pow_succ] at this ⊢ <;> omega
theorem honest_digits (j) : reduced Y X (fun h i => (P.co h i : ZMod p)) j = ∑ b ∈ range (reducedWidth Y X largest), 2 ^ b * digitOfReduced Y X P j b := by
  have := honest_lt fits ha hb count j
  simp only [← reduced_cast, digitOfReduced]
  rw [← Nat.mod_eq_of_lt this]; simp only [Nat.mod_eq_of_lt this]; conv_lhs => rw [← Nat.mod_eq_of_lt this]
  induction reducedWidth Y X largest with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [Nat.mod_pow_succ, sum_range_succ, ← ih, ← Nat.toNat_testBit]; cases (reduced Y X P.co j).testBit w <;> simp
theorem honest_spell (ok : Reduces Y X) (narrow : reducedWidth Y X largest ≤ 126) : spell 128 (digitOfReduced (p := p) Y X P · 0) = valueAt y x P :=
  spell_of_split fits ha hb ok count narrow (fun _ _ _ _ => rfl) (fun _ _ => digit_bit ..) fun j _ => ⟨halfOfReduced Y X P j, by
    rw [Nat.abs_cast]; exact_mod_cast (honest_half fits ha hb count j).le.trans (Nat.pow_le_pow_right two_pos (by omega)), by simpa using honest_split Y X P j⟩
theorem honest_lowest (ok : Reduces Y X) (narrow : reducedWidth Y X largest ≤ 126) : ∀ j < 128, digitOfReduced (p := p) Y X P j 0 = bitsOfE (valueAt y x P) j :=
  spell_inj (fun _ _ => digit_bit ..) (fun _ _ => bitsOfE_bit ..) (by rw [honest_spell fits ha hb count ok narrow, spell_bitsOfE])
end Readable.Direct
