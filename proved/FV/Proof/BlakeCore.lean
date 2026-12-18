-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- blake_ref.rs is KL's compression function, on words and in each lane of a vector. Cf. the BLAKE2 reference code (Copyright 2012, Samuel Neves; CC0-1.0) for a part. -/
import FV.Gen.Funs
import FV.Proof.ByteIo
import FV.Proof.Simd
import FV.Proof.BlakeMath
import FV.ThirdParty.HalfG
open Aeneas Aeneas.Std Result fv Tie FV.Simd
open Run.Blake2b (ChainingValue WorkVector Quad rotr64 G ROUND)
namespace FV.Blake

/-- φ reads a word out of a W, and commutes with the operations. -/
structure Sees {W : Type} (I : blake_core.Word W) (φ : W → UInt64) : Prop where
  of : ∀ x, I.of x ⦃ r => φ r = u64 x ⦄ok
  plus : ∀ a b, I.plus a b ⦃ r => φ r = φ a + φ b ⦄ok
  xor : ∀ a b, I.xor a b ⦃ r => φ r = φ a ^^^ φ b ⦄ok
  ror32 : ∀ a, I.ror32 a ⦃ r => φ r = rotr64 (φ a) 32 ⦄ok
  ror24 : ∀ a, I.ror24 a ⦃ r => φ r = rotr64 (φ a) 24 ⦄ok
  ror16 : ∀ a, I.ror16 a ⦃ r => φ r = rotr64 (φ a) 16 ⦄ok
  ror63 : ∀ a, I.ror63 a ⦃ r => φ r = rotr64 (φ a) 63 ⦄ok

theorem rotate32 (x : UInt64) : ⟨x.toBitVec.rotateRight 32⟩ = rotr64 x 32 := by
  apply UInt64.eq_of_toBitVec_eq; simp [rotr64, BitVec.rotateRight, BitVec.rotateRightAux]
theorem rotate24 (x : UInt64) : ⟨x.toBitVec.rotateRight 24⟩ = rotr64 x 24 := by
  apply UInt64.eq_of_toBitVec_eq; simp [rotr64, BitVec.rotateRight, BitVec.rotateRightAux]
theorem rotate16 (x : UInt64) : ⟨x.toBitVec.rotateRight 16⟩ = rotr64 x 16 := by
  apply UInt64.eq_of_toBitVec_eq; simp [rotr64, BitVec.rotateRight, BitVec.rotateRightAux]
theorem rotate63 (x : UInt64) : ⟨x.toBitVec.rotateRight 63⟩ = rotr64 x 63 := by
  apply UInt64.eq_of_toBitVec_eq; simp [rotr64, BitVec.rotateRight, BitVec.rotateRightAux]

theorem sees_word : Sees U64.Insts.FvBlake_coreWord u64 where
  of _ := (ospec_ok _).2 rfl
  plus _ _ := (ospec_ok _).2 rfl
  xor _ _ := (ospec_ok _).2 rfl
  ror32 a := (ospec_ok _).2 (rotate32 (u64 a))
  ror24 a := (ospec_ok _).2 (rotate24 (u64 a))
  ror16 a := (ospec_ok _).2 (rotate16 (u64 a))
  ror63 a := (ospec_ok _).2 (rotate63 (u64 a))

theorem at_lane {x : Result simd.V} {f y} (h : x = ok (.of f)) (l) (e : f l = y) : x ⦃ r => r.lane l = y ⦄ok :=
  h ▸ (ospec_ok _).2 ((lane_of f l).trans e)
theorem sees_lane (l : Fin 8) : Sees simd.V.Insts.FvBlake_coreWord (·.lane l) where
  of x := at_lane (splat_eq x) l rfl
  plus a b := at_lane (Simd.add_eq a b) l rfl
  xor a b := at_lane (Simd.xor_eq a b) l rfl
  ror32 a := at_lane (rotate_eq 32#i32 a) l (rotate32 (a.lane l))
  ror24 a := at_lane (rotate_eq 24#i32 a) l (rotate24 (a.lane l))
  ror16 a := at_lane (rotate_eq 16#i32 a) l (rotate16 (a.lane l))
  ror63 a := at_lane (rotate_eq 63#i32 a) l (rotate63 (a.lane l))

def _root_.fv.simd.P.side (x : simd.P) (l : Fin 2) : UInt64 := u64 (if l = 0 then x.a else x.b)
theorem sees_side (l : Fin 2) : Sees simd.P.Insts.FvBlake_coreWord (·.side l) where
  of _ := (ospec_ok _).2 (by fin_cases l <;> rfl)
  plus _ _ := by simp only [simd.P.Insts.FvBlake_coreWord.plus, simd.add2, lift, bind_tc_ok]; oend; fin_cases l <;> rfl
  xor _ _ := by simp only [simd.P.Insts.FvBlake_coreWord.xor, simd.xor2, lift, bind_tc_ok]; oend; fin_cases l <;> rfl
  ror32 _ := by simp only [simd.P.Insts.FvBlake_coreWord.ror32, simd.rotate2, lift, bind_tc_ok]; oend; rw [← rotate32]; fin_cases l <;> rfl
  ror24 _ := by simp only [simd.P.Insts.FvBlake_coreWord.ror24, simd.rotate2, lift, bind_tc_ok]; oend; rw [← rotate24]; fin_cases l <;> rfl
  ror16 _ := by simp only [simd.P.Insts.FvBlake_coreWord.ror16, simd.rotate2, lift, bind_tc_ok]; oend; rw [← rotate16]; fin_cases l <;> rfl
  ror63 _ := by simp only [simd.P.Insts.FvBlake_coreWord.ror63, simd.rotate2, lift, bind_tc_ok]; oend; rw [← rotate63]; fin_cases l <;> rfl

theorem G_eq (s t a b c d) : G s t a b c d = let q := halfG 32 24 s a b c d; halfG 16 63 t q.a q.b q.c q.d := by simp only [G, halfG]

section
variable {W : Type} (φ : W → UInt64)
def view (e : blake_core.Eight W) : ChainingValue := ⟨φ e.w0, φ e.w1, φ e.w2, φ e.w3, φ e.w4, φ e.w5, φ e.w6, φ e.w7⟩
def work (v : blake_ref.Work W) : WorkVector :=
  ⟨φ v.v0, φ v.v1, φ v.v2, φ v.v3, φ v.v4, φ v.v5, φ v.v6, φ v.v7, φ v.v8, φ v.v9, φ v.v10, φ v.v11, φ v.v12, φ v.v13, φ v.v14, φ v.v15⟩

variable {φ} {I : blake_core.Word W} (S : Sees I φ)
include S

theorem early_sees (s a b c d) : blake_ref.g1 I s a b c d ⦃ r =>
    halfG 32 24 (φ s) (φ a) (φ b) (φ c) (φ d) = ⟨φ r.1, φ r.2.1, φ r.2.2.1, φ r.2.2.2⟩ ⦄ok := by
  unfold blake_ref.g1
  ob S.plus _ _ => _ h1; ob S.plus _ _ => _ h2; ob S.xor _ _ => _ h3; ob S.ror32 _ => _ h4
  ob S.plus _ _ => _ h5; ob S.xor _ _ => _ h6; ob S.ror24 _ => _ h7
  oend
  simp only [halfG, h1, h2, h3, h4, h5, h6, h7, show φ a + φ s + φ b = φ a + φ b + φ s by ac_rfl]

theorem late_sees (s a b c d) : blake_ref.g2 I s a b c d ⦃ r =>
    halfG 16 63 (φ s) (φ a) (φ b) (φ c) (φ d) = ⟨φ r.1, φ r.2.1, φ r.2.2.1, φ r.2.2.2⟩ ⦄ok := by
  unfold blake_ref.g2
  ob S.plus _ _ => _ h1; ob S.plus _ _ => _ h2; ob S.xor _ _ => _ h3; ob S.ror16 _ => _ h4
  ob S.plus _ _ => _ h5; ob S.xor _ _ => _ h6; ob S.ror63 _ => _ h7
  oend
  simp only [halfG, h1, h2, h3, h4, h5, h6, h7, show φ a + φ s + φ b = φ a + φ b + φ s by ac_rfl]

theorem round_sees {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 v} :
    blake_ref.round I s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 v ⦃ r => work φ r =
      ROUND (φ s0) (φ s1) (φ s2) (φ s3) (φ s4) (φ s5) (φ s6) (φ s7) (φ s8) (φ s9) (φ s10) (φ s11) (φ s12) (φ s13) (φ s14) (φ s15) (work φ v) ⦄ok := by
  unfold blake_ref.round
  iterate 2
    iterate 4 ob early_sees S _ _ _ _ _ => ⟨_, _, _, _⟩ _
    iterate 4 ob late_sees S _ _ _ _ _ => ⟨_, _, _, _⟩ _
  oend
  clear S
  simp only [ROUND, work, G_eq, *]

theorem first_sees : blake_ref.first I ⦃ r => view φ r = Quick.Run.iv ⦄ok := by
  simp only [blake_ref.first, lift, bind_tc_ok]
  ob ByteIo.take_word_spec _ _ => p ⟨-, hp⟩
  obtain rfl : p = 0x01010040#u64 := UScalar.eq_of_val_eq (hp.trans (by decide))
  iterate 8 ob S.of _ => _ _
  oend
  simp only [view, *]; decide

theorem zeros_sees : blake_core.zeros I ⦃ r => view φ r = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ⦄ok := by
  unfold blake_core.zeros
  ob S.of _ => _ h
  oend
  simp only [view, h]; rfl

theorem compress_sees (h a b length mark) :
    blake_ref.compress I h a b length mark ⦃ r => view φ r = F (view φ h) (view φ a) (view φ b) (u64 length) (u64 mark) ⦄ok := by
  unfold blake_ref.compress
  simp only [lift, bind_tc_ok]
  ob S.of _ => x0 (i0 : φ x0 = Run.Blake2b.IV.h0)
  ob S.of _ => x1 (i1 : φ x1 = Run.Blake2b.IV.h1)
  ob S.of _ => x2 (i2 : φ x2 = Run.Blake2b.IV.h2)
  ob S.of _ => x3 (i3 : φ x3 = Run.Blake2b.IV.h3)
  ob S.of _ => x4 (i4 : φ x4 = Run.Blake2b.IV.h4 ^^^ u64 length)
  ob S.of _ => x5 (i5 : φ x5 = Run.Blake2b.IV.h5)
  ob S.of _ => x6 (i6 : φ x6 = Run.Blake2b.IV.h6 ^^^ u64 mark)
  ob S.of _ => x7 (i7 : φ x7 = Run.Blake2b.IV.h7)
  ob round_sees S => _ r0; ob round_sees S => _ r1; ob round_sees S => _ r2; ob round_sees S => _ r3
  ob round_sees S => _ r4; ob round_sees S => _ r5; ob round_sees S => _ r6; ob round_sees S => _ r7
  ob round_sees S => _ r8; ob round_sees S => _ r9; ob round_sees S => _ r10; ob round_sees S => v r11
  rw [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0] at r11
  conv_rhs at r11 => simp only [work, i0, i1, i2, i3, i4, i5, i6, i7]
  have e : F (view φ h) (view φ a) (view φ b) (u64 length) (u64 mark) = let w := work φ v
      ⟨φ h.w0 ^^^ w.v0 ^^^ w.v8, φ h.w1 ^^^ w.v1 ^^^ w.v9, φ h.w2 ^^^ w.v2 ^^^ w.v10, φ h.w3 ^^^ w.v3 ^^^ w.v11,
        φ h.w4 ^^^ w.v4 ^^^ w.v12, φ h.w5 ^^^ w.v5 ^^^ w.v13, φ h.w6 ^^^ w.v6 ^^^ w.v14, φ h.w7 ^^^ w.v7 ^^^ w.v15⟩ := by
    simp only [r11, F, Run.Blake2b.compress, view, UInt64.xor_zero]
  rw [e]
  clear * - S
  iterate 16 ob S.xor _ _ => _ _
  oend
  simp only [view, work, *]
end

/-- Lane l of eight vectors. -/
abbrev lanes (e : blake_core.Eight simd.V) (l : Fin 8) : ChainingValue := view (·.lane l) e

theorem ospec_forall {α ι : Type} {x : Result α} {P : ι → α → Prop} (h : ∀ i, ospec x (P i)) : ospec x fun r => ∀ i, P i r := fun y e i => h i y e

@[step] theorem first_spec : blake_ref.first U64.Insts.FvBlake_coreWord ⦃ r => view u64 r = Quick.Run.iv ⦄ok := first_sees sees_word

theorem u64_eq (x : U64) : u64 x = .ofNat x.val := UInt64.ofNat_toNat.symm

end FV.Blake
