-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Tables.lean: the table under a root stays as it is once the root was seen.
-/
import HashCoreProof.FS.TablesLeaf
import HashCore.Code
noncomputable section
open scoped Classical ENNReal
namespace HashCore.Game
variable {X : Bytes → List Dig} {f : Fn} {L L' H : Log} {r : Dig}

theorem down_seen (m : r ∈ seen X L) : ∀ {k n i v}, down L r k n i = some v → v ∈ seen X L
  | 0, _, _, _, e => Option.some.inj e ▸ m
  | k + 1, n, i, v, e => by
    obtain ⟨w, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    have hw := down_seen m e1
    split at e2
    · obtain ⟨y, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
      have := digAt_mem (X := X) y (i := i % 2) (by omega)
      exact seen_place (pre_some e3) this
    · exact Option.some.inj e2 ▸ hw

theorem Good.down_stable (c : Good X L') (s : L <:+ L') (m : r ∈ seen X L) :
    ∀ (k n i : ℕ), down L' r k n i = down L r k n i
  | 0, _, _ => rfl
  | k + 1, n, i => by
    rw [down, down, c.down_stable s m k]
    refine Option.bind_congr fun v e => ?_
    split
    · rw [c.pre_stable s (down_seen m e)]
    · rfl

end HashCore.Game
