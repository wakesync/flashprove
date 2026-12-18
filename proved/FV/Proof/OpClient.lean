-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_client.rs computes FV.Op.Client.eval. -/
import FV.Gen.Funs
import FV.Proof.Noise
import FV.Proof.OwnLeaves
open Aeneas Aeneas.Std Result Tie fv
namespace FV.OpClient

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_client.run code x w ⦃ v => v.abs = Op.Client.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_client.run Op.Client.eval
  by_cases h : code = 0#usize
  · rw [if_pos h, if_pos (by scalar_tac)]; exact Noise.times_spec _ _
  · rw [if_neg h, if_neg (by scalar_tac)]; exact OwnLeaves.run_spec _ _ _
end FV.OpClient
