-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StringKnown.lean: a table that holds the values of a string that can be drawn holds the answers of drawString, and they give the string: the
premise "known" of start_under, started and makerUnder, and the premise "drawn" of cleanStart. With the two tables of the theorems at a fixed string.
-/
import Hide.Twin2.Average
import Hide.Twin2.StartClean

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2

/-- **The table knows the string.** -/
theorem string_known {names string : List Bytes} (drawn : Drawn names string) {t : Table} (le : Within (stringValues names string) t)
    {v : BitString → Option Digest} (quiet : ∀ x, Quiet4 x → v x = none) :
    Asked t ((drawString names).withValues v) ∧ ((drawString names).withValues v).evaluate (asHash t) = string := by
  obtain ⟨d, rfl⟩ := drawn
  have program : (names.mapM fun name => ask name (tagged 11 name) : Addr Bytes (List Bytes)).forget = drawString names := forget_mapM (fun _ => forget_ask _ _) names
  have both := asked_of_log v d t (names.mapM fun name => ask name (tagged 11 name)) fun e m => by
    rw [labRun_mapM] at m
    obtain ⟨name, mem, m⟩ := List.mem_flatMap.1 m
    obtain rfl := List.mem_singleton.1 m
    exact ⟨quiet _ (quiet_tagged (by omega) (by simp) _), le _ _ (stringValues_at names d mem)⟩
  rw [program, labRun_mapM] at both
  exact both

theorem Drawn.evaluate {names string : List Bytes} (drawn : Drawn names string) : ∃ h, string = (drawString names).evaluate h :=
  ⟨_, (drawString_at drawn fun _ => default).symm⟩

/-- The values of the string with a further table behind them hold the string's values. -/
theorem within_orElse (values : BitString → Option Digest) (table : List (BitString × Digest)) :
    Within values fun input => (values input).orElse fun _ => table.lookup input := fun x d e => by
  simp only [e, Option.orElse_some]

theorem unasked_quiet : ∀ x, Quiet4 x → unasked x = none := fun _ h => if_neg h

end FlashProve.Compiler.Twin2
