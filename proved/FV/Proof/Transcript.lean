-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- transcript.rs computes KL.File.chain. -/
import FV.Gen.Funs
import FV.Proof.TreeKit
open Aeneas Aeneas.Std Result fv Tie FV.ByteIo FV.Hash FV.TreeKit
open Quick.Run (L)
open KL.Hash (blake)
namespace FV.Chain

/-- A label's bytes. For a literal, `by decide` shows that they are the Rust's. -/
def letters (label : String) : List UInt8 := label.toList.map fun letter => letter.toNat.toUInt8

theorem L_chain (state label data) : L (KL.File.chain (blake true) state label data) =
    H (FlashProve.Compiler.tagged 2 (L state ++ FlashProve.Compiler.littleEndian 4 (letters label).length ++ letters label ++ L data)) := by
  simp only [KL.File.chain, L_blake, Quick.Run.L_hIn, Quick.Run.L_append, Quick.Run.L_pushL, Quick.Run.L_pushLE, Quick.Run.L_room, List.nil_append]; rfl

@[step] theorem chain_spec (state : Std.Array U8 32#usize) (label data : Slice U8) : transcript.chain state label data ⦃ r =>
    ∀ text, bytes label.val = letters text → arr r.val = KL.File.chain (blake true) (arr state.val) text (arr data.val) ⦄ok := by
  simp only [transcript.chain, lift, bind_tc_ok]
  ob o_assert _ => _ short
  ob new_spec => _ h0; ob update_spec _ _ => _ h1; ob update_spec _ _ => _ h2; ob update_spec _ _ => _ h3; ob update_spec _ _ => _ h4
  ob tag_spec _ _ => _ h5
  refine ospec_mono (finish_spec _) fun r h text same => arr_eq ?_
  rw [h _ (h5 _ (h4 _ (h3 _ (h2 _ (h1 _ h0))))), L_chain, ← same]
  replace short : label.val.length < 256 := by scalar_tac
  have : FlashProve.Compiler.littleEndian 4 label.val.length = [u8 (UScalar.cast .U8 label.len), 0, 0, 0] := by
    simp [show FlashProve.Compiler.littleEndian = HashCore.le from rfl, HashCore.le, List.range_succ, ← UInt8.toNat_inj, UScalar.cast_val_eq]; omega
  simp [this]

@[step] theorem start_spec (label statement : Slice U8) : transcript.start label statement ⦃ r =>
    ∀ text, bytes label.val = letters text → arr r.val = KL.File.chain (blake true) KL.File.zero32 text (arr statement.val) ⦄ok := by
  unfold transcript.start
  refine ospec_mono (chain_spec _ _ _) fun r h text same => (h text same).trans ?_
  rw [show arr (Array.repeat 32#usize 0#u8).val = KL.File.zero32 from congrArg List.toByteArray (by rw [Array.repeat_val]; decide)]
end FV.Chain
