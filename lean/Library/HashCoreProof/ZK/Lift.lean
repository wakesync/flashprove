-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/ZK/Lift.lean: facts on oracle inputs.
-/
import HashCoreProof.ZK.Defer
import HashCoreProof.Base.Chance
import HashCore.HashPts
import HashCore.Oracle
import HashCoreProof.FS.Bits

noncomputable section
open scoped ENNReal Classical
namespace HashCore.ZK
open Prob VerifiableInference

variable {α β : Type}

theorem last_eq {a b : Bytes} {x y : UInt8} (h : a ++ [x] = b ++ [y]) : x = y := by
  simpa using (List.append_inj' h rfl).2

theorem byte_eq {a b : ℕ} (ha : a < 256) (hb : b < 256) (e : a.toUInt8 = b.toUInt8) : a = b := by
  have := congrArg UInt8.toNat e
  simpa [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem hInput_use {u v : ℕ} {x y : Bytes} (hu : u < 128) (hv : v < 128)
    (h : hInput u x = hInput v y) : u = v := by
  unfold hInput at h
  split_ifs at h with a b b
  · exact byte_eq (by omega) (by omega) (last_eq h)
  · have := byte_eq (a := u) (b := v + 128) (by omega) (by omega)
      (last_eq (h.trans (by simp : y ++ [0, (v + 128).toUInt8] = (y ++ [0]) ++ [(v + 128).toUInt8])))
    omega
  · have := byte_eq (a := u + 128) (b := v) (by omega) (by omega)
      (last_eq ((by simp : (x ++ [0]) ++ [(u + 128).toUInt8] = x ++ [0, (u + 128).toUInt8]).trans h))
    omega
  · have := byte_eq (a := u + 128) (b := v + 128) (by omega) (by omega)
      (last_eq ((by simp : (x ++ [0]) ++ [(u + 128).toUInt8] = x ++ [0, (u + 128).toUInt8]).trans
        (h.trans (by simp : y ++ [0, (v + 128).toUInt8] = (y ++ [0]) ++ [(v + 128).toUInt8]))))
    omega

theorem length_hInput (u : ℕ) (x : Bytes) : (hInput u x).length % 2 = 1 := by
  unfold hInput; split <;> simp <;> omega

end HashCore.ZK
