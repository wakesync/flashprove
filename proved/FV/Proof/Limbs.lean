-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- limbs.rs: no sum wraps around, since the digits are short. -/
import FV.Gen.Funs
import FV.Proof.Field
open Aeneas Aeneas.Std Result Tie fv FV.Field
namespace FV.Limbs

/-- t has the number x, and no limb is over k half words. -/
structure Holds (S k : ℕ) (t : limbs.Limbs) (x : ℕ) : Prop where
  num : t.a.val + 2 ^ S * (t.b.val + 2 ^ 32 * t.c.val + 2 ^ 64 * t.d.val) = x
  small : t.a.val ≤ k * 2 ^ 32 ∧ t.b.val ≤ k * 2 ^ 32 ∧ t.c.val ≤ k * 2 ^ 32 ∧ t.d.val ≤ k * 2 ^ 32

theorem half : limbs.HALF.val = 2 ^ 32 := by unfold limbs.HALF; rfl
theorem zero (S) : Holds S 0 limbs.ZERO 0 := by unfold limbs.ZERO; constructor <;> simp
theorem size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem cut_spec {S : U32} (hS : S.val = 30 ∨ S.val = 32) (x : U128) : limbs.cut S x ⦃ t => Holds S.val 1 t x.val ⦄ok := by
  unfold limbs.cut
  ob (o_shr _ _) => y ⟨-, hy⟩; step as ⟨d, hd⟩; ob (o_assert _) => _ (short : d.val < _); step as ⟨l, hl⟩; ob (o_shl _ _) => u ⟨-, (hu : _ = 1 <<< _ % 2 ^ 64)⟩
  ob (o_rem _ _) => a ⟨-, ha⟩; step as ⟨m, hm⟩; ob (o_rem _ _) => b ⟨-, hb⟩; ob (o_div _ _) => c ⟨-, hc⟩; oend
  rw [half] at short hb hc; rw [hu] at ha
  rcases hS with h | h <;> rw [h] at hy ha ⊢ <;> simp only [Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMod] at ha <;> constructor <;> dsimp only <;> omega

variable {S i j : ℕ} {t w : limbs.Limbs} {x y : ℕ}

theorem more_spec (ht : Holds S j t x) (hw : Holds S 1 w y) {k : U64} (hk : k.val ≤ i) (room : j + i < 2 ^ 32) :
    limbs.more t k w ⦃ r => Holds S (j + i) r (x + k.val * y) ⦄ok := by
  have one {a b : U64} (ha : a.val ≤ j * 2 ^ 32) (hb : b.val ≤ 1 * 2 ^ 32) : let r := core.num.U64.wrapping_add a (core.num.U64.wrapping_mul k b)
      r.val = a.val + k.val * b.val ∧ r.val ≤ (j + i) * 2 ^ 32 := by
    have := Nat.mul_le_mul hk hb; simp only [wa64, core.num.U64.wrapping_mul_val_eq, size]; omega
  obtain ⟨a, b, c, d⟩ := ht.small; obtain ⟨a', b', c', d'⟩ := hw.small
  simp only [limbs.more, lift, bind_tc_ok]; oend
  refine ⟨?_, (one a a').2, (one b b').2, (one c c').2, (one d d').2⟩
  rw [(one a a').1, (one b b').1, (one c c').1, (one d d').1, ← ht.num, ← hw.num]; ring

theorem upper_spec {S : U32} (hS : S.val = 30 ∨ S.val = 32) (ht : Holds S.val j t x) (room : j ≤ 3 * 2 ^ 30) :
    limbs.upper S t ⦃ r => t.a.val % 2 ^ S.val + 2 ^ S.val * r.val = x ⦄ok := by
  obtain ⟨num, a, b, c, d⟩ := ht
  simp only [limbs.upper, lift, bind_tc_ok]
  ob (o_shr _ _) => u ⟨-, hu⟩; ob (o_div _ _) => v ⟨-, hv⟩; ob (o_rem _ _) => p ⟨-, hp⟩; ob (o_rem _ _) => q ⟨-, hq⟩; ob (o_mul _ _) => e he; ob (o_add _ _) => f hf
  ob (o_div _ _) => g ⟨-, hg⟩
  refine ospec_mono (join_spec _ _) fun r hr => ?_
  simp only [half, wa64] at hv hp hq he hg hr
  rcases hS with h | h <;> rw [h] at hu num ⊢ <;> omega

variable {R : Type} [CommRing R]
/-- The limbs are half words, and their number is s in R. -/
def Is (S : ℕ) (t : limbs.Limbs) (s : R) : Prop := ∃ x, Holds S 1 t x ∧ x = s
def Weigh (S : ℕ) (w : limbs.Weights) (s : R) : Prop := Is S w.w0 s ∧ Is S w.w24 (s * 2 ^ 24) ∧ Is S w.w48 (s * 2 ^ 48) ∧ Is S w.w73 (s * 2 ^ 73) ∧ Is S w.w98 (s * 2 ^ 98)

theorem weigh_spec (ht : Holds S j t x) (room : j ≤ 1) (b : U128) {w} {s : R} (hw : Weigh S w s) :
    limbs.weigh t b w ⦃ r => ∃ y, Holds S (j + 2 ^ 24 + 2 ^ 24 + 2 ^ 25 + 2 ^ 25 + 2 ^ 30) r y ∧ (y : R) = x + s * b.val ⦄ok := by
  obtain ⟨⟨_, w0, e0⟩, ⟨_, w1, e1⟩, ⟨_, w2, e2⟩, ⟨_, w3, e3⟩, _, w4, e4⟩ := hw
  have := lt128 b
  unfold limbs.weigh
  step as ⟨l, hl⟩; step as ⟨h, hh⟩
  ob (o_rem _ _) => b0 ⟨-, (h0 : _ = _ % 16777216)⟩; ob (more_spec (i := 2 ^ 24) ht w0 (by omega) (by omega)) => _ ht
  ob (o_div _ _) => _ ⟨-, (_ : _ = _ / 16777216)⟩; ob (o_rem _ _) => b1 ⟨-, (h1 : _ = _ % 16777216)⟩; ob (more_spec (i := 2 ^ 24) ht w1 (by omega) (by omega)) => _ ht
  ob (o_div _ _) => _ ⟨-, (_ : _ = _ / 281474976710656)⟩; ob (o_rem _ _) => _ ⟨-, (_ : _ = _ % 512)⟩; ob (o_mul _ _) => _ (_ : _ = _ * 65536)
  ob (o_add _ _) => b2 h2; ob (more_spec (i := 2 ^ 25) ht w2 (by omega) (by omega)) => _ ht
  ob (o_div _ _) => _ ⟨-, (_ : _ = _ / 512)⟩; ob (o_rem _ _) => b3 ⟨-, (h3 : _ = _ % 33554432)⟩; ob (more_spec (i := 2 ^ 25) ht w3 (by omega) (by omega)) => _ ht
  ob (o_div _ _) => b4 ⟨-, (h4 : _ = _ / 17179869184)⟩
  refine ospec_mono (more_spec (i := 2 ^ 30) ht w4 (by omega) (by omega)) fun r hr => ⟨_, hr, ?_⟩
  rw [show b.val = b0.val + 2 ^ 24 * b1.val + 2 ^ 48 * b2.val + 2 ^ 73 * b3.val + 2 ^ 98 * b4.val by omega]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, e0, e1, e2, e3, e4]; ring
end FV.Limbs
