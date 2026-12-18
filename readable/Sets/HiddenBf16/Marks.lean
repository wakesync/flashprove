-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commitment's parameters, sizes and counts, and a tensor that no one-time rule reads. -/
import Sets.HiddenBf16.Terms
import Sets.HiddenBf168K.Terms
import Direct.KinRooms
import Direct.Unread
open KL KL.Dsl
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Sets.HiddenBf16
def mark : List UInt8 := "721d8a8aa3a5abffe76dc57880301d751de3dc2d30f5f76c91f8aee14aef73d4".toUTF8.toList
theorem marked : Says.digest (tag ++ commitmentText parameters).toUTF8.toList = mark := by rw [Readable.digest_eq]; decide +kernel
theorem made : let c := parameters.field "commitment"; let p := HiddenBf168K.parameters; (atKey parameters (key 0)).fields.lookup "commitment" = some c ∧
    p.field "commitment" = c ∧ (atKey p (HiddenBf168K.key 0)).fields.lookup "commitment" = some c := by kern
def sizes (g : Bool) : List ℕ := bif g then [2 ^ 28, 2 ^ 23, 2 ^ 20, 8] else [2 ^ 32, 5 * 2 ^ 28, 2 ^ 20, 3104]
def proofs := 7973
def opened (g : Bool) : ℕ × ℕ × ℕ := bif g then (1044480, 46, 46) else (1044480, 131, 131)
theorem spares (B q) : ∀ X ∈ (lineup 0).blend B q, Proofs.Multiples.unread X.late.sets X.late.once X.onceData "last/gain" := by
  rintro _ ⟨⟩; exact Readable.Unread.mixed _ _ (by kern) (by kern) (by kern)
end Sets.HiddenBf16
