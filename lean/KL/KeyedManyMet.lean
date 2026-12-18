-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedManyMet.lean: the check of KL/KeyedManyTop and KL/KeyedManySealed passes behind the programs' yeses. After KL/KeyedKits. -/
import KL.KeyedManySealed
import KL.FinalKeysCheck
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
open OneSetup (Pinned)
open scoped ENNReal Classical
variable [Lifetime]
namespace ManySafeguards
/-- There are weights and safeguards, and room 0 of each kit isn't first. In each room that isn't first some places take every well-formed request; each class has a right request with bits, and class 0 a wrong well-formed one without. -/
def PublicParameters.HasRequests (pp : PublicParameters) : Prop := (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬(pp.kit kit).first 0) ∧ ∀ kit i, let total := ¬(pp.kit kit).first i; ∃ places,
  (total → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
  (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (total → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
  ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request
end ManySafeguards
open ManySafeguards in
/-- **Not empty**, with and without keys. Rules exist. Behind klv's keep of each room with the tie, klr's yeses on each kit and klr copy at N and the links, the check passes; with klv's seal of each room and up to 32 rooms, so does that under keys.
Further premises: the kept files don't collide, and kit 0's statement fixes no part or it has weights. -/
theorem Indexed.ManySafeguards.notEmpty : Nonempty Keyed.ManySafeguards.Rule ∧ ∀ {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String),
    (∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome) →
    ∀ {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}, (∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i)) →
    (∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) → ∀ {requests links : ℕ}, oneCopy (List.ofFn (lines · 0)) requests links →
    Sets.Kept sets → ((sets 0).setup 0).Unfixed 0 ∨ Nonempty (sets 0).Weights →
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ ∀ turns, 1 ≤ requests → requests ≤ turns → turns + 8 * links ≤ 2 ^ 18 →
      let pp : PublicParameters := ⟨⟨last, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩⟩, List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
      (pp.Passes ∧ pp.HasRequests) ∧ ((∀ kit room, ∃ build, ((sets kit).setup room).SealedAs build) → ∑ kit, ((sets kit).last + 1) ≤ 32 → Indexed.ManySafeguards.Passes pp) := by
  refine ⟨rulesExist, fun {last kinds} sets pinned spec parameters read plans first lines runs fit requests links yes kept weights => ?_⟩
  have lined kit i : ((sets kit).setup i).Lined (plans kit i) (first kit i) (lines kit i) := ⟨_, _, _, _, (read kit i).1, runs kit i⟩
  obtain ⟨⟨w⟩, ⟨keeper, on, -, renews⟩, -⟩ := Sets.copyChecker_givesKeeper kept lined fit yes weights fun _ _ => []
  choose checked planned _ safe each using fun kit => Rooms.checker_givesPasses (sets kit) (pinned kit) (spec kit) (parameters kit) (read kit) (runs kit) (fit kit) ⟨w.1 kit⟩
  refine ⟨checked, planned, fun turns some le all => ?_⟩; intro pp
  have within kit := ((of_decide_eq_true yes).2 _ (List.mem_ofFn.2 ⟨kit, rfl⟩)).1.2
  replace each kit := each kit requests links some (le_min (le_min_iff.1 (within kit).1).1 (by have := Lifetime.least; omega)) (within kit).2
  have e kit : pp.kit kit = ⟨⟨_, kinds kit, pinned kit, (sets kit).files, (sets kit).further, checked kit, first kit⟩, spec kit, parameters kit, requests, links⟩ := by
    have at' {α : Type} {d : α} (f : Fin (last + 1) → α) : (List.ofFn f).getD kit d = f kit := by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos kit.2]; rfl
    exact congrArg₂ (fun a b => (⟨_, a, b, requests, links⟩ : Rooms.PublicParameters)) (at' spec) (at' parameters)
  have passes kit : (pp.kit kit).Passes := e kit ▸ (each kit).1
  have all' : pp.Passes := ⟨passes, ⟨List.length_ofFn, List.length_ofFn⟩, kept, ⟨keeper, fun kit => ⟨(on kit).2.1, funext fun i => Option.some.inj (((on kit).1 i).symm.trans (planned kit i))⟩, renews⟩, le, all⟩
  refine ⟨⟨all', ⟨⟨w⟩, ⟨fun kit => (safe kit).some⟩, fun kit => (Final.Rooms.Proof.sizes (passes kit).planned).1⟩, fun kit i => ?_⟩, fun sealed few => ⟨all', kept.formed sealed, few⟩⟩
  obtain ⟨places, takes, right⟩ := ((each kit).2 i).2
  refine ⟨places, takes, fun w s => ?_⟩
  obtain ⟨yes, request, a, b, wrong⟩ := right (w.1 kit) (s kit)
  have is := (passes kit).toAreRooms; have is' := (each kit).1.toAreRooms
  exact ⟨fun c => let ⟨request, a, ⟨⟨_, valid⟩, verdict⟩, b⟩ := yes c; ⟨request, a, ⟨⟨is, valid⟩, fun bits m => ⟨is, (verdict bits m).2⟩⟩, b⟩, request, a, b, fun ⟨⟨_, valid⟩, verdict⟩ => wrong ⟨⟨is', valid⟩, fun bits m => ⟨is', (verdict bits m).2⟩⟩⟩
end KL.Keyed
