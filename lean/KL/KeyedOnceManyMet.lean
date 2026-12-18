-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceManyMet.lean: the check of KL/KeyedOnceManySealed passes once the programs have answered yes. After KL/KeyedManyMet. -/
import KL.KeyedManyMet
import KL.KeyedOnceManySealed
import KL.FinalOnceSetsRun
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
open OneSetup (Pinned)
open scoped ENNReal Classical
variable [Lifetime]
open ManySafeguards in
/-- **Not empty.** Rules exist. Given klv's keep of each room with the tie, klr's yes answers on each kit, and klr copy at N and the links, the check without keys passes; given also klv's seal of all indexes of each room and up to 32 rooms, so does the check under commit keys.
Further premises: neither the kept files nor the digests of indexes collide, kit 0's statement fixes no part or it has weights, and on each side all commit programs have an index or none has. -/
theorem Once.ManySafeguards.notEmpty : Nonempty Keyed.ManySafeguards.Rule ∧ ∀ {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String),
    (∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) →
    ∀ {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}, (∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i)) →
    (∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) → ∀ {requests links : ℕ}, oneCopy (List.ofFn (lines · 0)) requests links →
    Sets.Kept sets → ((sets 0).setup 0).Unfixed 0 ∨ Nonempty (sets 0).Weights →
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ ∀ turns, 1 ≤ requests → requests ≤ turns → turns + 8 * links ≤ 2 ^ 18 →
      let pp : PublicParameters := ⟨⟨last, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩⟩, List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
      (pp.Passes ∧ pp.HasRequests) ∧ ((∀ kit room, ∃ build, ((sets kit).setup room).SealedAllAs build) → (∀ kit guard, ((sets kit).setup 0).kernel.hasIndex guard = ((sets 0).setup 0).kernel.hasIndex guard) →
        Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((sets kit).setup room).onceDigested} → ∑ kit, ((sets kit).last + 1) ≤ 32 → Once.ManySafeguards.Passes pp) := by
  refine ⟨rulesExist, fun sets pinned spec parameters read _ _ _ runs fit _ _ yes kept weights => ?_⟩
  obtain ⟨checked, planned, k⟩ := Indexed.ManySafeguards.notEmpty.2 sets pinned spec parameters read runs fit yes kept weights
  exact ⟨checked, planned, fun turns a b c => have k := (k turns a b c).1; ⟨k, fun sealed alike apart few => ⟨k.1, kept.formedOnce alike apart sealed, few⟩⟩⟩
end KL.Keyed
