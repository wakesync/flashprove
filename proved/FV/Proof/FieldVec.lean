-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- field_vec.rs. -/
import FV.Proof.FieldLoop
import FV.Gen.Funs
open Aeneas Aeneas.Std Result Tie fv Finset FV.Field
namespace FV.FieldVec
variable (n : Usize)

@[step] theorem zeros_spec : field_vec.zeros n ⦃ r => r.val = List.replicate n.val 0#u128 ⦄ok :=
  ospec_mono (oo (alloc.vec.from_elem_spec _ _ n rfl)) fun _ h => h.1

end FV.FieldVec
