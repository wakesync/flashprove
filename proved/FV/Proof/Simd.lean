-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the functions of simd.rs do, but for load_bytes and store_bytes (HashLanes.lean). fast/simd.rs is trusted to do the same. -/
import FV.Gen.Funs
import FV.Ok
open Aeneas Aeneas.Std Result fv
namespace FV.Simd

/-- A Rust word as one of Lean's. -/
def u64 (x : U64) : UInt64 := ⟨x.bv⟩
@[simp] theorem toNat_u64 (x : U64) : (u64 x).toNat = x.val := rfl

def _root_.fv.simd.V.lane (a : simd.V) (l : Fin 8) : UInt64 := u64 ([a.l0, a.l1, a.l2, a.l3, a.l4, a.l5, a.l6, a.l7][l.val]!)
def _root_.fv.simd.V.of (f : Fin 8 → UInt64) : simd.V := let g (l) : U64 := ⟨(f l).toBitVec⟩; ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7⟩
instance : Inhabited simd.V := ⟨.of fun _ => 0⟩
@[simp] theorem lane_of (f) (l : Fin 8) : (simd.V.of f).lane l = f l := by fin_cases l <;> rfl

theorem index_eq {n : Usize} (x : Std.Array U64 n) (i : Usize) (h : i.val < n.val) : x.index_usize i = ok x.val[i.val]! := by
  obtain ⟨y, e, p⟩ := WP.spec_imp_exists (Array.index_usize_spec x i (by simpa using h))
  rw [e, p]; simp [h]

theorem load_eq (x : Std.Array U64 8#usize) : simd.load x = ok (.of fun l => u64 x.val[l.val]!) := by
  simp (disch := decide) only [simd.load, index_eq, bind_tc_ok]; rfl
theorem splat_eq (x : U64) : simd.splat x = ok (.of fun _ => u64 x) := rfl
theorem add_eq (a b : simd.V) : simd.add a b = ok (.of fun l => a.lane l + b.lane l) := by simp only [simd.add, lift, bind_tc_ok]; rfl
theorem xor_eq (a b : simd.V) : simd.xor a b = ok (.of fun l => a.lane l ^^^ b.lane l) := by simp only [simd.xor, lift, bind_tc_ok]; rfl
theorem rotate_eq (R : I32) (a : simd.V) : simd.rotate R a = ok (.of fun l => ⟨(a.lane l).toBitVec.rotateRight (IScalar.hcast .U32 R).val⟩) := by
  simp only [simd.rotate, lift, bind_tc_ok]; rfl

theorem pick_eq (a b : simd.V) (k : U64) : simd.pick a k b = ok ⟨((if k.val / 8 % 2 = 0 then a else b).lane (.ofNat 8 k.val)).toBitVec⟩ := by
  obtain ⟨i, ei, hi⟩ := UScalar.div_spec k (y := 8#u64) (by decide)
  obtain ⟨j, ej, hj⟩ := WP.spec_imp_exists (UScalar.rem_spec i (y := 2#u64) (by decide))
  obtain ⟨l, el, hl⟩ := WP.spec_imp_exists (UScalar.rem_spec k (y := 8#u64) (by decide))
  have side : j = 0#u64 ↔ k.val / 8 % 2 = 0 := by scalar_tac
  have place : (UScalar.cast .Usize l).val = k.val % 8 := by
    rw [UScalar.cast_val_eq, hl]; rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega
  simp only [simd.pick, ei, ej, el, side, lift, bind_tc_ok]
  split <;> simp only [simd.store, bind_tc_ok] <;> rw [index_eq _ _ (by scalar_tac), place, Array.make_val] <;> rfl
theorem permute2_eq (a which b : simd.V) : simd.permute2 a which b =
    ok (.of fun l => (if (which.lane l).toNat / 8 % 2 = 0 then a else b).lane (.ofNat 8 (which.lane l).toNat)) := by
  simp only [simd.permute2, pick_eq, bind_tc_ok]; rfl

theorem spec_of {x : Result simd.V} {f} (h : x = ok (.of f)) : x ⦃ r => ∀ l, r.lane l = f l ⦄ := h ▸ (WP.spec_ok _).2 (lane_of f)
@[step] theorem load_spec (x : Std.Array U64 8#usize) : simd.load x ⦃ r => ∀ l, r.lane l = u64 (x.val[l.val]!) ⦄ := spec_of (load_eq x)
@[step] theorem store_spec (a : simd.V) : simd.store a ⦃ r => ∀ l : Fin 8, u64 (r.val[l.val]!) = a.lane l ⦄ := by
  simp only [simd.store, WP.spec_ok, Array.make_val]; exact fun _ => rfl
@[step] theorem splat_spec (x : U64) : simd.splat x ⦃ r => ∀ l, r.lane l = u64 x ⦄ := spec_of (splat_eq x)
@[step] theorem add_spec (a b : simd.V) : simd.add a b ⦃ r => ∀ l, r.lane l = a.lane l + b.lane l ⦄ := spec_of (add_eq a b)
@[step] theorem xor_spec (a b : simd.V) : simd.xor a b ⦃ r => ∀ l, r.lane l = a.lane l ^^^ b.lane l ⦄ := spec_of (xor_eq a b)

end FV.Simd
