-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A head begins with its commitment's id, whatever the program. -/
import FV.Proof.Once
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo
namespace FV.Once

theorem head_id_spec (id : Std.Array U8 32#usize) (front names) : once.head id front names ⦃ head => id.val <+: head.val ⦄ok := by
  unfold once.head; simp only [lift, bind_tc_ok]
  iterate 10 ob o_any _ => _ -
  ob o_any _ => _ -; ob joined_spec _ _ => _ h1; ob o_any _ => _ -; ob o_any _ => _ -
  ob joined_spec _ _ => _ h2; ob joined_spec _ _ => _ h3; ob o_any _ => _ -; ob o_any _ => _ -
  refine ospec_mono (joined_spec _ _) fun head h => ?_
  have same : bytes (head.val.take 32) = bytes id.val := by
    rw [show bytes (head.val.take 32) = (bytes head.val).take 32 from List.map_take]
    simp [h, h1, h2, h3]
  have : Function.Injective u8 := fun ⟨_⟩ ⟨_⟩ e => by cases e; rfl
  exact List.map_injective_iff.2 this same ▸ List.take_prefix _ _

theorem id_spec (program) (given : files.Committed) : once.check program given ⦃ head => given.id.val <+: head.val ⦄ok := by
  unfold once.check
  ob o_any _ => _ -
  split
  · exact head_id_spec _ _ _
  · ob o_any _ => _ -; exact head_id_spec _ _ _
end FV.Once
