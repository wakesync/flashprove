-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Salt40.lean: a drawn salt of 40 bytes is 32 uniform bytes followed by 8 uniform bytes, drawn apart; one of 32 bytes is salt32 of a uniform number.
-/
import Hide.Twin2.SealedBatch
import Hide.Twin2.Fresh

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin

/-- The last 8 bytes of a salt of 40 bytes. -/
abbrev Tail : Type := Fin (256 ^ 8 - 1 + 1)

def salt40 (salt : Salt) (tail : Tail) : Bytes := littleEndian 32 salt.val ++ littleEndian 8 tail.val

theorem resalted_salt40 (s s' : Salt) (t : Tail) : resalted s (salt40 s' t) = salt40 s t := by
  simp [resalted, salt40, salt32, littleEndian]

theorem littleEndian_succ (k n : ℕ) : littleEndian (k + 1) n = n.toUInt8 :: littleEndian k (n / 256) := by
  unfold littleEndian
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg (List.cons _) (List.map_congr_left fun i _ => ?_)
  show (n >>> (8 * (i + 1))).toUInt8 = _
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow n 8]

theorem toUInt8_congr {a b : ℕ} (h : a % 256 = b % 256) : a.toUInt8 = b.toUInt8 := by
  apply UInt8.toNat_inj.1
  simpa [Nat.toUInt8, UInt8.toNat_ofNat] using h

/-- The low bytes, then the high bytes. -/
theorem littleEndian_add (b t : ℕ) : ∀ (a s : ℕ), s < 256 ^ a → littleEndian (a + b) (s + 256 ^ a * t) = littleEndian a s ++ littleEndian b t
  | 0, s, h => by
    have : s = 0 := by simpa using h
    subst this
    simp [littleEndian]
  | a + 1, s, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega, littleEndian_succ, littleEndian_succ, List.cons_append]
    have e : (s + 256 ^ (a + 1) * t) / 256 = s / 256 + 256 ^ a * t := by
      rw [pow_succ, show s + 256 ^ a * 256 * t = s + 256 * (256 ^ a * t) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [e, littleEndian_add b t a (s / 256) (by rw [pow_succ] at h; omega)]
    refine congrArg (· :: _) (toUInt8_congr ?_)
    rw [pow_succ, show s + 256 ^ a * 256 * t = s + 256 * (256 ^ a * t) by ring, Nat.add_mul_mod_self_left]

/-- A number below 256^40 as its 8 high and its 32 low bytes. -/
def split40 : Tail × Salt ≃ Fin (256 ^ 40 - 1 + 1) := finProdFinEquiv.trans (finCongr (by norm_num))

theorem split40_val (x : Tail × Salt) : (split40 x).val = x.2.val + 256 ^ 32 * x.1.val := by
  simp [split40, finProdFinEquiv]

theorem lawOf_draw32 : lawOf (drawBytes 32) = (unif Salt).map salt32 := rfl

/-- **A salt of 40 bytes.** -/
theorem lawOf_draw40 : lawOf (drawBytes 40) = (unif Salt).bind fun s => (unif Tail).map fun t => salt40 s t := by
  have e : PMF.uniformOfFintype (Fin (256 ^ 40 - 1 + 1)) = (unif (Tail × Salt)).map split40 := (map_unif_equiv split40).symm
  rw [lawOf_drawBytes, e, unif_prod, Prob.prod, PMF.map_comp, PMF.map_bind]
  simp only [PMF.map_comp]
  show ((unif Tail).bind fun t => (unif Salt).bind fun s => PMF.pure (littleEndian 40 (split40 (t, s)).val)) =
    (unif Salt).bind fun s => (unif Tail).bind fun t => PMF.pure (salt40 s t)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun s => congrArg _ (funext fun t => congrArg _ ?_))
  rw [split40_val]
  exact littleEndian_add 8 t.val 32 s.val (by have := s.isLt; norm_num at this ⊢; exact this)

end FlashProve.Compiler.Twin2.Seals
