-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key names all listed matrices, so that their distances count whichever a stage picks. No step reads these arrays. -/
import Protocol.Planes
import Protocol.Key
namespace Readable
open KL
def listedKinds : Run.Kinds := matrices.mapIdx fun i A => (2 ^ 22 + i, A.kind)
def listedMade : List (ℕ × ℕ × Made) :=
  matrices.mapIdx fun i A => (2 ^ 23 + i, i, .matrix (2 ^ 22 + i) [2 * A.places - 1, A.syndromes - 1] A.bound)
def Key.listing (K : Key) : Key := { K with kinds := listedKinds ++ K.kinds, batch.drawn := listedMade ++ K.batch.drawn }
end Readable
