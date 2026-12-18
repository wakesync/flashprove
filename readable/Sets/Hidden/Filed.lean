-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Digest.Hints
import Sets.Hidden.Spec
open KL.Dsl Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Sets.Hidden
namespace File0
run_cmd Lean.Elab.Command.liftCoreM (hints "llama-like" ``contents 0 1000)
noncomputable def fields := fieldsAt contents 0
theorem read : readOne (file fields) = (digits, .node "constants" fields) :: pieces.flatMap (·.2) ∧ fileDigest (file fields) = digits :=
  readOne_of (N := whole) (n := size) (M := hashed) (i := 0 + last) (S := state0) (pieces_of (by kern) fun i h => by
    rw [show fields.length = 83 by clear * -; kern] at h; interval_cases i <;> exact ⟨by quick, by kern, by quick⟩)
    (by quick) (by kern) ⟨by kern, by kern, by kern⟩ (.next last (by swift) .start) (by swift)
end File0
namespace File1
run_cmd Lean.Elab.Command.liftCoreM (hints "nemotron-like" ``contents 336 1000)
noncomputable def fields := fieldsAt contents 336
theorem read : readOne (file fields) = (digits, .node "constants" fields) :: pieces.flatMap (·.2) ∧ fileDigest (file fields) = digits :=
  readOne_of (N := whole) (n := size) (M := hashed) (i := 0 + last) (S := state0) (pieces_of (by kern) fun i h => by
    rw [show fields.length = 62 by clear * -; kern] at h; interval_cases i <;> exact ⟨by quick, by kern, by quick⟩)
    (by quick) (by kern) ⟨by kern, by kern, by kern⟩ (.next last (by swift) .start) (by swift)
end File1
namespace File2
run_cmd Lean.Elab.Command.liftCoreM (hints "general" ``contents 579 1000)
noncomputable def fields := fieldsAt contents 579
theorem read : readOne (file fields) = (digits, .node "constants" fields) :: pieces.flatMap (·.2) ∧ fileDigest (file fields) = digits :=
  readOne_of (N := whole) (n := size) (M := hashed) (i := 0 + last) (S := state0) (pieces_of (by kern) fun i h => by
    rw [show fields.length = 74 by clear * -; kern] at h; interval_cases i <;> exact ⟨by quick, by kern, by quick⟩)
    (by quick) (by kern) ⟨by kern, by kern, by kern⟩ (.next last (by swift) .start) (by swift)
end File2
noncomputable def data := [file File0.fields, file File1.fields, file File2.fields]
/-- **The contents are those of the files**, which have the digests in the spec. -/
theorem filed : readFiles data = contents ∧ data.map fileDigest = spec.files.eraseDups := by
  simp only [data, readFiles, List.flatMap_cons, List.map_cons, File0.read, File1.read, File2.read]; exact ⟨by kern, by quick⟩
end Sets.Hidden
