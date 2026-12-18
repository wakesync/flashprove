-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- ext_table.rs computes KL.Bin.point. -/
import FV.Proof.ExtLoop
import FV.Gen.Funs
import KL.BinRoot
import KL.Half
import KL.RunNest
open Aeneas Aeneas.Std Result Tie fv Finset
open KL (Ef)
namespace FV.Ext

theorem beta_eq : ∀ l < 32, HashCore.Bf.ofNat (ext_table.BETA.val[l]!).val = HashCore.HashPts.be l := by
  unfold ext_table.BETA; decide +kernel

@[step] theorem point_spec (i : U64) : ext_table.point i ⦃ r => r.val = KL.Bin.point i.val ⦄ok := by
  refine sum_of_spec (n := 32#usize) fun l hl => ?_
  ob o_aidx _ _ => b hb; ob o_shr _ _ => s ⟨-, hs⟩; ob o_rem _ _ => m ⟨-, (hm : _ = _ % 2)⟩; ob o_mul _ _ => w hw
  refine ospec_mono (of_word_spec _) fun r e => ?_
  have be := beta_eq l.val hl
  rw [List.getElem!_eq_getElem?_getD, hb, Option.getD_some] at be
  rw [e, hw, hm, hs, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit, ← be]
  cases i.val.testBit l.val
  · rfl
  · rw [Bool.toNat_true, mul_one]; rfl

end FV.Ext
