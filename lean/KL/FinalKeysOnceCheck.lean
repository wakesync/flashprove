-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysOnceCheck.lean: behind klr copy and klv's seals, kits on one copy have the form that keys for one-time files ask. -/
import KL.FinalKeysCheck
import KL.FinalOnceOneIndex
namespace KL.Final.Sets
open KL.Klv KL.Main KL.Bridge KL.Klp.Rooms
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)}
/-- **The form for KL/FinalKeysOnce, -Late, -LateLinked and -Sound**, behind klr copy's yes and klv's seals on each room, if no digests of indexes collide. The holder is that of copyChecker_givesKeeper. -/
theorem copyChecker_formedOnce (kept : Kept sets) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}
    (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
    {batches links : ℕ} (yes : oneCopy (List.ofFn (lines · 0)) batches links) (indexed : indexedAlike (List.ofFn (lines · 0)))
    (noCollision : Set.InjOn hexDigest {x | ∃ kit room, x ∈ ((sets kit).setup room).onceDigested}) (sealed : ∀ kit room, ∃ build, ((sets kit).setup room).SealedAllAs build) : OneCopy sets ∧ AllFormedOnce sets :=
  ⟨oneCopy_ofLines kept lined fit yes, kept.formedOnce (indexedAlike_ofLines (lined · 0) indexed) noCollision sealed⟩
end KL.Final.Sets
