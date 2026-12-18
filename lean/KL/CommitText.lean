-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CommitText.lean: what a commit text says ahead of its last two digests. -/
import KL.CardsSays
import KL.IndexPlain
namespace KL.Says
open KL.Klv
/-- All but the digests of block and layout. -/
def front (frame : List UInt8) : List UInt8 := frame.take (frame.length - 147)
/-- The number of the generator, in the model's commit text. -/
def generator (frame : List UInt8) : List UInt8 := (front frame).drop 94
def made (commitment : String) (generator : List UInt8) : List UInt8 := ", commitment ".toUTF8.toList ++ digest commitment.toUTF8.toList ++ ", generator ".toUTF8.toList ++ generator
/-- **Both commit texts name the commitment's parameters and the generator, that of the constraints also the model block, and nothing else** ahead of the two last digests. Each text of an index names its digest once. -/
def headed (T : Papers) (model commitment : String) : Bool := let G := generator T.model.frame
  (G ≠ [] ∧ G.all (·.toChar.isDigit)) ∧ (front T.model.frame = "model".toUTF8.toList ++ made commitment G ∧
    front T.guard.frame = "constraints, for ".toUTF8.toList ++ digest model.toUTF8.toList ++ made commitment G) ∧ Bridge.plainIndexes T
/-- Head and block fix all of a commit text but the layout's digest. -/
theorem title_eq {x y text} (a : Last x text) (b : Last y text) (e : front x = front y) (some : front x ≠ []) : x.take (x.length - 64) = y.take (y.length - 64) := by
  have k {x : List UInt8} (some : front x ≠ []) : x.take (x.length - 64) = front x ++ (x.drop (x.length - 147)).take 83 := by
    have : 147 < x.length := by by_contra no; exact some (by rw [front, show x.length - 147 = 0 by omega]; rfl)
    rw [front, ← List.take_add, show x.length - 147 + 83 = x.length - 64 by omega]
  rw [k some, k (e ▸ some), e, a, b]
end KL.Says
