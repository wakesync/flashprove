-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- field_small.rs: bits of bytes. -/
import FV.Proof.FieldLoop
import FV.Gen.Funs
open Aeneas Aeneas.Std Result Tie fv Finset FV.Field
namespace FV.FieldSmall

@[step] theorem bit_spec (bytes : Slice U8) (k : Usize) : field_small.bit bytes k ⦃ r => r.val = bitAt (nats bytes.val) k.val ⦄ok := by
  unfold field_small.bit; simp only [lift, bind_tc_ok]
  ob (o_div _ _) => i ⟨-, hi⟩; ob (o_sidx _ _) => y hy; ob (o_rem _ _) => j ⟨-, hj⟩; ob (o_shr _ _) => x ⟨-, hx⟩
  exact ospec_mono (o_rem _ _) fun r h => by rw [h.2, hx, U8.cast_U64_val_eq, nats_of_some hy, hi, hj, Nat.shiftRight_eq_div_pow]; rfl

end FV.FieldSmall
