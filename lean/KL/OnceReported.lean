-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceReported.lean: KL/SlotReported‡ and the two ways, for the verifier that also takes the one-time files under keys. -/
import KL.FinalTwoPartyKits
import KL.PathsOuterRecast
noncomputable section
open scoped ENNReal Classical
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference
namespace Outer
theorem some_of_all {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} {Y : Outer modes} {h c π y v} (k : Check.at h (Y.read c π y) = some v) : Check.at h (Y.readSome c π y) = some v := by
  rw [read, Check.at_bind] at k; rw [readSome, Check.at_bind]
  obtain ⟨b, e, k⟩ := Option.bind_eq_some_iff.1 k
  change Check.at h (Protocol.bitCheckRest ..) = _ at k
  simp only [Protocol.bitCheckRest, Check.at_bind, Check.at_guard, Check.at_pure, Check.at_mapM, Option.bind_eq_some_iff, e, Option.some.injEq, exists_eq_left'] at k ⊢
  obtain ⟨l, r, _, p, rfl⟩ := k
  have p : (l.map (·.1)).Perm (List.range (modes.at π.1).slots) := by simpa using p
  exact ⟨(), if_pos (by rw [← (mem_of_mapM r).1]; simpa using p.length_eq.le), r⟩
end Outer
end KL.Paths
