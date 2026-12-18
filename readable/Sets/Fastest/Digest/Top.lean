-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Digest.P0
import Sets.Fastest.Digest.P1
import Sets.Fastest.Digest.P2
import Sets.Fastest.Digest.P3
import Sets.Fastest.Digest.B0
import Sets.Fastest.Digest.B1
import Sets.Fastest.Digest.B2
import Sets.Fastest.Digest.B3
import Sets.Fastest.Digest.B4
import Sets.Fastest.Digest.B5
open KL.Dsl Consts Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Fastest.Digest
/-- **The contents are those of the file**, which has the digest in the spec. -/
theorem read : readFiles [file fields] = contents ∧ fileDigest (file fields) = digits ∧ spec.files.eraseDups = [digits] := by
  have := readOne_of (d := digits) (l := fields) (ys := pieces) (N := whole) (n := size) (pieces_of (by kern) fun i h => by
      rw [show fields.length = 93 by clear * -; kern] at h
      exact if a : i < 17 then pieces0 i (by omega) else if b : i < 47 then pieces1 i (by omega) else if c : i < 65 then pieces2 i (by omega) else pieces3 i (by omega))
    (by quick) (by kern) ⟨by kern, by kern, by kern⟩ (blocks5 (blocks4 (blocks3 (blocks2 (blocks1 (blocks0 .start)))))) (by swift)
  exact ⟨(List.flatMap_singleton ..).trans (this.1.trans (by clear this; kern)), this.2, by clear this; quick⟩
end Fastest.Digest
