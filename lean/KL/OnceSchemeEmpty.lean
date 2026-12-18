-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeEmpty.lean: behind klv's keep and seal and the plans' checkers, the indexer's check passes. -/
import KL.OnceSchemeSetup
import KL.OnceSchemeRooms
import KL.OnceSchemeKeys
import KL.PathsSchemeKeysMet
import KL.FinalOnceRun
import KL.FinalKeyedFrames
import KL.KeyedTop
import KL.FinalKeyedAsked
namespace KL.Keyed.Once
open KL.Klv KL.Hash KL.Final KL.Klp.Rooms
open KL.Bridge hiding Setup
open Keyed.OneSetup (Spec Pinned)
variable [Lifetime]
/-- **Not empty.** Rules exist. Given klv's keep with a spec, its seal and klq's acceptance, weights and safeguards exist, the indexer's check passes for all numbers within the printed ones,
and some places take every well-formed request. There each class has a right request with bits, and class 0 a wrong well-formed one without. -/
theorem OneSetup.notEmpty : Nonempty Keyed.OneSetup.Rules ∧ ∀ {pin texts statement tokens certificates oneTimeNames batchNames build kept sealed out plans veil report inputs} (spec : Spec) (parameters : String),
    Dsl.tiedKey pin texts statement spec parameters = some inputs → Entry.keep pin texts certificates oneTimeNames batchNames (some statement) tokens build = some kept → Entry.sealingAll build (blake false kept) kept sealed = some out →
    Klp.checks certificates oneTimeNames batchNames plans veil (some statement) tokens pin texts = some report → report.yes →
    ∃ setup : Setup, setup.KeptAs build kept ∧ setup.Beside certificates oneTimeNames batchNames ∧ Nonempty setup.Weights ∧
      (2 ^ 13 ≤ report.serves ∧ 1 ≤ report.links ∧ Nonempty setup.Safeguard ∧ ∃ places : setup.Places, ∀ requests links,
      let pp : Keyed.OneSetup.PublicParameters := ⟨⟨⟨pin, texts, statement, tokens⟩, setup, plans⟩, spec, parameters, requests, links⟩
      (1 ≤ requests → requests ≤ min report.serves Lifetime.turns → links ≤ min report.links (2 ^ 15) → OneSetup.Passes pp) ∧
      (∀ (scoreClass : Fin 42) (request : Request), setup.WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (places, scoreClass) request) ∧ ∀ weights safeguard,
        (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (places, scoreClass) weights safeguard request ∧ pp.relation.takes (places, scoreClass) request) ∧
        ∃ request : Request, request.bits = none ∧ setup.WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (places, 0) weights safeguard request) := by
  refine ⟨Keyed.OneSetup.rulesExist, fun spec parameters tied keeps seals runs yes => ?_⟩
  obtain ⟨setup, read, ⟨rfl, rfl, rfl⟩, kept⟩ := keep_givesSetup keeps
  obtain ⟨⟨ok, -, texts⟩, providers, -⟩ := plansChecker_givesProvider setup read runs yes
  obtain ⟨w⟩ := (tiedFiles_haveWeights setup read _ (tiedKey_ties setup read tied).1).2 runs yes
  refine ⟨setup, kept, ⟨rfl, rfl, rfl⟩, ⟨w⟩, ?_⟩
  obtain ⟨P, rfl, -, limit, once, renews⟩ := providers w fun _ => []
  refine ⟨((provider_served P).2.2.trans_eq limit).trans (min_le_left ..), once, ⟨P.tables.blank⟩, P.somePlaces, fun requests links => ⟨fun a b c => ?_, fun _ _ => P.takesAnyOne _ _, fun w s => ?_⟩⟩
  · have k := renews ⟨links, requests⟩ c (le_min_iff.1 b).1
    exact ⟨⟨⟨read, Option.isSome_of_eq_some tied⟩, setup.accepted, ok, ⟨a, k.2.2.2, (le_min_iff.1 b).2⟩, k.1, k.2.1, k.2.2.1⟩, (Setup.SealedAllAs.formed ⟨_, _, _, kept, seals⟩).1⟩
  obtain ⟨right, words, reply, fit, wrong⟩ := Keyed.OneSetup.Proof.both setup w s (texts w).2
  exact ⟨fun c => let ⟨p, o, v, valid, is⟩ := right c c.2; ⟨⟨p, o, some v⟩, rfl, ⟨valid, by rintro _ ⟨⟩; exact is⟩, P.takesAnyOne _ _ valid.1⟩, ⟨words, reply, none⟩, rfl, fit, fun k => wrong k.1⟩
/-- **Not empty, for rooms**: given the tie, a seal on each room's kept file and klr's acceptance of each room and of all, short of a collision among the digests of the rooms' indexes.
Each room has a total one on its terms. In a total room some places take every well-formed request. In each room each class has a right request with bits, and class 0 a wrong well-formed one without. -/
theorem Rooms.notEmpty : Nonempty Keyed.Rooms.Rule ∧ ∀ {kinds} (rooms : Final.Rooms kinds) (pinned : rooms.Room → Pinned) (spec : Spec) (parameters : String),
    (∀ i, let own := pinned i; (rooms.setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement spec parameters).isSome) → ∀ {build : rooms.Room → String}, (∀ i, (rooms.setup i).SealedAllAs (build i)) →
    (∀ room other, IndexesApart (rooms.setup room) (rooms.setup other)) →
    ∀ {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Klp.Rooms.Line}, (∀ i, let files := rooms.files i; let own := pinned i
      room files.certificates files.oneTimeNames files.batchNames (plans i) (first i) (some own.statement) own.tokens own.pin own.texts = some (lines i)) →
    Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines) →
    ∃ checked, (∀ i, (plans i).map Klp.Rooms.wide = some (checked i)) ∧ (2 ^ 13 ≤ (lines 0).serves ∧ 1 ≤ (lines 0).links) ∧ (Nonempty rooms.Weights ∧ Nonempty rooms.Safeguard) ∧
      ∀ requests links, 1 ≤ requests → requests ≤ min (lines 0).serves Lifetime.turns → links ≤ min (lines 0).links (2 ^ 15) →
        let pp : Keyed.Rooms.PublicParameters := ⟨⟨rooms.last, kinds, pinned, rooms.files, rooms.further, checked, first⟩, spec, parameters, requests, links⟩
        Rooms.Passes pp ∧ ∀ i, (∃ total, ¬first total ∧ (rooms.files total).schedules.terms = (rooms.files i).schedules.terms) ∧ ∃ places,
          (¬first i → ∀ (scoreClass : Fin 42) (request : Request), (pp.room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨i, places⟩, scoreClass) request) ∧ ∀ weights safeguard,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨i, places⟩, scoreClass) weights safeguard request ∧ (¬first i → pp.relation.takes (⟨i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ (pp.room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨i, places⟩, 0) weights safeguard request := by
  refine ⟨Keyed.Rooms.rulesExist, fun rooms pinned spec parameters tied _ seals noCollision _ first _ runs yes => ?_⟩
  have some : (rooms.setup 0).Unfixed 0 ∨ Nonempty rooms.Weights := let ⟨_, e⟩ := Option.isSome_iff_exists.1 (tied 0).2; (tiedFiles_haveWeights _ (tied 0).1 _ (tiedKey_ties _ (tied 0).1 e).1).1
  have weights : Nonempty rooms.Weights := let ⟨staff, _⟩ := (roomsChecker_givesStaff rooms (first := first) (fun i => ⟨_, _, _, _, (tied i).1, runs i⟩) yes).1 some fun _ => []; ⟨staff.tables.model.blank⟩
  obtain ⟨checked, a, b, c, k⟩ := Keyed.Rooms.checker_givesPasses rooms pinned spec parameters tied runs yes weights
  exact ⟨checked, a, b, ⟨weights, c⟩, fun requests links x y z => (k requests links x y z).imp_left
    (⟨·, rooms.sealedAreFormedOnce seals noCollision⟩)⟩
open Late.Any (Rostered) in
/-- **Not empty, for any keys**: as Late.Any.notEmpty, behind the seal of all indexes. -/
theorem Any.notEmpty (pp : Keyed.Any.PublicParameters) {line} (rosters : ∀ name, Rostered pp line name) (tied : ∀ name : pp.Name, (pp.pinned name).States (pp.publicFiles name) (pp.spec name) (pp.par.at name))
    {build : pp.Name → String} (seals : ∀ name, ((Rostered.keys rosters).keys.setup name).SealedAllAs (build name)) (apart : (Rostered.keys rosters).keys.Apart)
    (noCollision : ∀ name other : pp.Name, IndexesApart ((Rostered.keys rosters).keys.setup name) ((Rostered.keys rosters).keys.setup other))
    (weights : Nonempty pp.Weights) (requests : 1 ≤ pp.par.requests ∧ pp.par.requests ≤ min line.serves Lifetime.turns) (links : pp.par.links ≤ min line.links (2 ^ 15)) : Any.Passes pp :=
  have k := Late.Any.notEmpty pp rosters tied (fun name => .inl (seals name)) apart noCollision weights requests links
  ⟨k.toPasses, k.formed, fun name => ⟨(seals name).formed.1, funext fun g => by
    have e := ((Rostered.keys rosters).keys.alike name).programs; cases g; exacts [congrArg Half.indexFrame e.1, congrArg Half.indexFrame e.2.1]⟩⟩
end KL.Keyed.Once
