-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeTie.lean: steps 5 and 7 at the indexer's keys are the Lean verifier under the key. After KL/KeyedTop. -/
import KL.PathsSchemeRooms
import KL.KeyedTop
import KL.FinalKeyedEntry
noncomputable section
namespace KL.Keyed.Indexed
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.Top (CutAtHeads cutAtHeads proofOfFiles)
open Quick.Run (L)
open scoped ENNReal Classical
namespace Proof
open Keyed.Proof.Sound
theorem tagged {files : PublicFiles} {places} {tag tag' : Tag} {sealed} (taken : Check.at (endRule.on blake2b) (files.sealing.take (places, tag) sealed) = some ()) (named : files.Tags sealed tag') : tag' = tag := by
  simp only [PublicFiles.sealing, Guarded.sealing, Guarded.unseals, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at taken
  obtain ⟨_, -, _, ⟨⟨a, -⟩, -⟩, ⟨b, -⟩, -⟩ := taken
  exact Subtype.ext (named.trans (by rw [a, ← b, List.take_append_drop]))
end Proof
end KL.Keyed.Indexed
