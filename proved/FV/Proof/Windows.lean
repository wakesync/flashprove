-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- windows.rs multiplies in any ring of characteristic 2 where a vector's words are polynomials in x, the second times y. -/
import FV.Gen.Funs
import FV.Proof.Clmul
import KL.ThirdClmul
open Aeneas Aeneas.Std Result fv Tie FV.Clmul
open fv.simd_clmul (X)
open KL.Clmul (pv pv_xor pv_split pv_shift pv_zero)
namespace FV.Windows
variable {R : Type} [CommRing R] [CharP R 2] (x y : R)

def val (a : X) : R := pv x a.low.toNat + y * pv x a.high.toNat
def Under (n : ℕ) (a : X) : Prop := a.low.toNat < 2 ^ n ∧ a.high.toNat < 2 ^ n
def up (k : ℕ) (a : X) : X := .of (a.low <<< k) (a.high <<< k)
def down (k : ℕ) (a : X) : X := .of (a.low >>> k) (a.high >>> k)
def Folds {T} (I : windows.Fold T) : Prop := ∀ a b, Under 60 b → I.fold a b ⦃ r => val x y r = val x y a + x ^ 64 * val x y b ⦄ok
/-- Entry d is s times d's polynomial. -/
def Multiples (t : List X) (s : R) : Prop := ∀ d e, t[d]? = some e → val x y e = pv x d * s
def Is (f : windows.Factor) (s : R) : Prop := match f with
  | .One => s = 1
  | .Bare a b => val x y a = s ∧ val x y b = y * s
  | .Short a b => Multiples x y a.val s ∧ Multiples x y b.val (y * s)
  | .Long a b => Multiples x y a.val s ∧ Multiples x y b.val (y * s)
/-- Shifts by k and by 64 - k. -/
def Shifts (K Q : I32) (k : ℕ) : Prop := K.val = k ∧ Q.val = (64 - k : ℕ) ∧ (IScalar.hcast .U32 K).val = k ∧ 0 < k ∧ k ≤ 8
instance (K Q k) : Decidable (Shifts K Q k) := by unfold Shifts; infer_instance

theorem val_plus (a b) : val x y (plus a b) = val x y a + val x y b := by simp only [val, plus, low_of, high_of, BitVec.toNat_xor, pv_xor]; ring
omit [CharP R 2] in
theorem val_zero : val x y (.ofNat 0) = 0 := by simp [val, ofNat_eq, low_of, high_of, pv_zero]
omit [CharP R 2] in
theorem val_up {k} (h : k ≤ 64) (a) : val x y (up k a) + x ^ 64 * val x y (down (64 - k) a) = x ^ k * val x y a := by
  have word (w : BitVec 64) : pv x (w <<< k).toNat + x ^ 64 * pv x (w >>> (64 - k)).toNat = x ^ k * pv x w.toNat := by
    rw [add_comm, ← pv_split _ _ _ _ (w <<< k).isLt, ← pv_shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      ← Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k), ← pow_add, Nat.sub_add_cancel h, Nat.div_add_mod, mul_comm]
  simp only [val, up, down, low_of, high_of]; linear_combination word a.low + y * word a.high
theorem down_under {k} (h : k ≤ 64) (a) : Under k (down (64 - k) a) := by
  have word (w : BitVec 64) : (w >>> (64 - k)).toNat < 2 ^ k := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_cancel' h]; exact w.isLt
  exact ⟨word _, word _⟩
theorem Under.mono {m n a} (h : Under m a) (le : m ≤ n) : Under n a := ⟨h.1.trans_le (Nat.pow_le_pow_right two_pos le), h.2.trans_le (Nat.pow_le_pow_right two_pos le)⟩
theorem Under.plus {n a b} (h : Under n a) (g : Under n b) : Under n (plus a b) := ⟨Nat.xor_lt_two_pow h.1 g.1, Nat.xor_lt_two_pow h.2 g.2⟩
theorem Under.up {n a} (h : Under n a) (k) : Under (n + k) (up k a) := by
  have word (w : BitVec 64) (h : w.toNat < 2 ^ n) : (w <<< k).toNat < 2 ^ (n + k) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_add]; exact (Nat.mod_le ..).trans_lt (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k))
  exact ⟨word _ h.1, word _ h.2⟩
omit [CharP R 2] in
theorem Under.val_up {n a} (h : Under n a) {k} (le : n + k ≤ 64) : val x y (Windows.up k a) = x ^ k * val x y a := by
  have word (w : BitVec 64) (h : w.toNat < 2 ^ n) : (w >>> (64 - k)).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  rw [← Windows.val_up x y (by omega)]; simp only [val, down, low_of, high_of, word _ h.1, word _ h.2, pv_zero]; ring

theorem Shifts.left {K Q k} (h : Shifts K Q k) (a) : simd_clmul.left K a = ok (up k a) := by
  obtain ⟨p, -, -, _, _⟩ := h; rw [left_eq _ _ (by omega), p]; rfl
theorem Shifts.right {K Q k} (h : Shifts K Q k) (a) : simd_clmul.right Q a = ok (down (64 - k) a) := by
  obtain ⟨-, p, -, _, _⟩ := h; rw [right_eq _ _ (by omega), p]; rfl

variable {x y} {T : Type} {I : windows.Fold T}

section
variable {N : Usize} {K Q : I32} {k : ℕ} (h : Shifts K Q k) (size : N.val = 2 ^ k)
include h size

theorem pick {β} {t : Array X N} {s} (ht : Multiples x y t.val s) (b : U64) (i : U32) {f : X → Result β} {P}
    (next : ∀ e, x ^ k * (pv x (b.val >>> (i.val + k)) * s) + val x y e = pv x (b.val >>> i.val) * s → f e ⦃ P ⦄ok) :
    (do let u ← b >>> i; let d ← UScalar.cast .Usize u % N; let e ← t.index_usize d; f e) ⦃ P ⦄ok := by
  ob o_shr _ _ => u ⟨-, hu⟩; ob o_rem _ _ => d ⟨-, hd⟩; ob o_aidx _ _ => e he
  refine next e ?_
  have le : k ≤ UScalarTy.Usize.numBits := by have := h.2.2.2.2; rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;> omega
  rw [ht _ _ he, hd, size, UScalar.cast_val_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le), Nat.shiftRight_add, ← hu, ← mul_assoc, ← add_mul,
    ← pv_split _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos k)), Nat.shiftRight_eq_div_pow, Nat.div_add_mod]

omit h size in
/-- The digits from bit r.1 on are done. -/
def Done (x y : R) (k : ℕ) (s s' : R) (b b' : ℕ) (r : U32 × X × X) : Prop :=
  val x y r.2.1 + x ^ 64 * val x y r.2.2 = pv x (b >>> r.1.val) * s + pv x (b' >>> r.1.val) * s' ∧
    (r.1.val + k ≤ 64 ∧ Under (64 - r.1.val - k) r.2.2 ∨ r.1.val ≤ 64 ∧ r.2 = (.ofNat 0, .ofNat 0))

variable {t t' : Array X N} {s s' : R} (ht : Multiples x y t.val s) (ht' : Multiples x y t'.val s')
include ht ht'

theorem digits_spec (b b' : U64) (n) {i low high} (start : Done x y k s s' b.val b'.val (i, low, high)) :
    windows.digits K Q t t' b b' n i low high ⦃ Done x y k s s' b.val b'.val ⦄ok := by
  refine for_inv (fun _ => Done x y k s s' b.val b'.val) start ?_
  rintro j ⟨i, low, high⟩ - - ⟨sum, small⟩
  unfold windows.digits_loop.body; for_next hj
  swap; · oend; exact ⟨sum, small⟩
  simp only [lift, bind_tc_ok, xor_eq, h.left, h.right]
  ob o_sub _ _ => i' ⟨le, hi⟩
  obtain ⟨-, -, cast, _, _⟩ := id h
  replace hi : i'.val + k = i.val := by omega
  refine pick h size ht _ _ fun e he => pick h size ht' _ _ fun e' he' => ?_
  oend; dsimp only at sum small
  have both : Under (64 - k) high ∧ i.val ≤ 64 ∧ Under (64 - i.val) (plus (up k high) (down (64 - k) low)) := by
    obtain ⟨_, u⟩ | ⟨_, u⟩ := small
    · exact ⟨u.mono (by omega), by omega, ((u.up k).mono (by omega)).plus ((down_under (by omega) _).mono (by omega))⟩
    · cases u; simp [Under, plus, up, down, ofNat_eq, low_of, high_of, *]
  refine ⟨hj, ‹_›, rfl, ?_, .inl ⟨by dsimp only; omega, both.2.2.mono (by dsimp only; omega)⟩⟩
  simp only [val_plus, both.1.val_up x y (k := k) (by omega)]
  rw [hi] at he he'
  linear_combination he + he' + x ^ k * sum + val_up x y (k := k) (by omega) low

theorem times_spec (F : Folds x y I) (four : 4 ≤ k) (e : s' = y * s) (n b) : windows.times K Q I t t' n b ⦃ r => val x y r = s * val x y b ⦄ok := by
  unfold windows.times
  ob store_spec _ => w hw; simp only [lift, bind_tc_ok, load_eq]; ob o_shr _ _ => u ⟨-, (hu : _ = _ >>> 64)⟩
  have top (c : U64) : c.val >>> (64#u32).val = 0 := Nat.shiftRight_eq_zero _ _ c.bv.isLt
  ob digits_spec h size ht ht' _ _ _ ⟨by simp only [top, pv_zero]; erw [val_zero]; ring, .inr ⟨le_rfl, rfl⟩⟩ => ⟨i, low, high⟩ half
  ob digits_spec h size ht ht' _ _ _ half => ⟨i, low, high⟩ ⟨sum, small⟩
  ob o_assert _ => _ rfl
  refine ospec_mono (F _ _ ?_) fun r hr => ?_
  · obtain ⟨_, u⟩ | ⟨_, u⟩ := small
    · exact u.mono (by omega)
    · cases u; constructor <;> decide
  have : b.lo.val < 2 ^ 64 := b.lo.bv.isLt
  have : b.hi.val < 2 ^ 64 := b.hi.bv.isLt
  have p : (UScalar.cast .U64 w).val >>> (0#u32).val = b.low.toNat := by show _ >>> 0 = b.lo.val; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega
  have q : (UScalar.cast .U64 u).val >>> (0#u32).val = b.high.toNat := by show _ >>> 0 = b.hi.val; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega
  rw [hr, sum, p, q, e, val]; ring
end

variable (F : Folds x y I)
include F

theorem short_spec {t t' s} (h : Is x y (.Short t t') s) (b) : windows.short I t t' b ⦃ r => val x y r = s * val x y b ⦄ok :=
  times_spec (k := 4) (by decide) rfl h.1 h.2 F le_rfl rfl _ b
theorem long_spec {t t' s} (h : Is x y (.Long t t') s) (b) : windows.long I t t' b ⦃ r => val x y r = s * val x y b ⦄ok :=
  times_spec (k := 8) (by decide) rfl h.1 h.2 F (by decide) rfl _ b

omit [CharP R 2] in
theorem shifted_spec {K Q} (k) (h : Shifts K Q k) (a) : windows.shifted K Q I a ⦃ r => val x y r = x ^ k * val x y a ⦄ok := by
  have := h.2.2.2.2
  simp only [windows.shifted, h.left, h.right, bind_tc_ok]
  exact ospec_mono (F _ _ ((down_under (by omega) _).mono (by omega))) fun _ e => e.trans (val_up x y (by omega) a)

theorem sixteen_spec (a) : windows.sixteen I a ⦃ t => Multiples x y t.val (val x y a) ⦄ok := by
  unfold windows.sixteen
  ob shifted_spec F 1 (by decide) _ => b hb; ob shifted_spec F 2 (by decide) _ => c hc; ob shifted_spec F 3 (by decide) _ => d hd
  simp only [xor_eq, load_eq, bind_tc_ok]; oend
  intro i e he
  have lt : i < 16 := (List.getElem?_eq_some_iff.1 he).1
  interval_cases i <;> cases he <;> simp [val_plus, val_zero, hb, hc, hd, pv, Nat.ofDigits] <;> ring

theorem bytes_spec (a) : windows.bytes I a ⦃ t => Multiples x y t.val (val x y a) ⦄ok := by
  unfold windows.bytes
  ob sixteen_spec F _ => low hl; ob shifted_spec F 4 (by decide) _ => b hb; ob sixteen_spec F _ => high hh; simp only [load_eq, bind_tc_ok]
  let Upto (n : ℕ) (t : Array X 256#usize) := ∀ d < n, ∀ e, t.val[d]? = some e → val x y e = pv x d * val x y a
  refine for_inv (fun i => Upto (16 * i)) (fun _ h => absurd h (Nat.not_lt_zero _)) ?_
  rintro i t - - inv
  unfold windows.bytes_loop.body; for_next hi
  swap; · oend; exact fun d e he => inv d (by have := (List.getElem?_eq_some_iff.1 he).1; scalar_tac) e he
  rename_i next _
  ob o_aidx _ _ => c hc
  refine ospec_bind (P := Upto (16 * (i.val + 1))) ?_ fun r h => (ospec_ok _).2 ⟨hi, ‹_›, rfl, h⟩
  refine for_inv (fun j => Upto (16 * i.val + j)) inv ?_
  rintro j t - - inv
  unfold windows.row_loop.body; for_next hj
  swap; · oend; exact fun d lt => inv d (by scalar_tac)
  simp only [xor_eq, bind_tc_ok]
  ob o_aidx _ _ => l he; ob o_mul _ _ => p (hp : _ = 16 * _); ob o_add _ _ => q hq; ob o_aupdate _ _ _ => r ⟨-, hr⟩; oend
  refine ⟨hj, ‹_›, rfl, fun d lt e g => ?_⟩
  rw [hr, List.getElem?_set] at g
  split at g
  · subst d; split at g <;> cases g
    rw [val_plus, hl _ _ he, hh _ _ hc, hb, hq, hp, show pv x (16 * _ + _) = _ from pv_split x 4 _ _ hj]; ring
  · exact inv d (by omega) e g

theorem product_spec {s ys} (h : val x y ys = y * val x y s) (b) : windows.product I s ys b ⦃ r => val x y r = val x y s * val x y b ⦄ok := by
  unfold windows.product
  ob sixteen_spec F _ => t ht; ob sixteen_spec F _ => t' ht'
  exact short_spec F ⟨ht, h ▸ ht'⟩ b

theorem prepare_spec {s ys} (h : val x y ys = y * val x y s) (n) : windows.prepare I s ys n ⦃ f => Is x y f (val x y s) ⦄ok := by
  unfold windows.prepare
  ob store_spec _ => n hn; split
  · oend; rw [‹n = _›] at hn
    have lo : s.low.toNat = 1 := (show s.lo.val = 1 by simp at hn; omega); have hi : s.high.toNat = 0 := (show s.hi.val = 0 by simp at hn; omega)
    simp [Is, val, lo, hi, pv_zero, KL.Clmul.pv_bit]
  ob o_any _ => _ -; split; split
  · ob sixteen_spec F _ => t ht; ob sixteen_spec F _ => t' ht'; oend; exact ⟨ht, h ▸ ht'⟩
  · ob bytes_spec F _ => t ht; ob bytes_spec F _ => t' ht'; oend; exact ⟨ht, h ▸ ht'⟩
  · oend; exact ⟨rfl, h⟩
end FV.Windows
