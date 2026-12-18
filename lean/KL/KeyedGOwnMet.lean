-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnMet.lean: the indexer's check for kits, from the programs' yeses and one premise on collisions. After KL/KeyedKits and KL/KeyedOnceTopKits. -/
import KL.KeyedGOwnScheme
import KL.KeyedOnceTopKits
import KL.OnceSchemeEmpty
import KL.FinalOnceOneIndex
noncomputable section
namespace KL.Keyed.Own
open KL.Klv KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open SeveralKits (PublicParameters)
open OneSetup (Pinned)
open scoped ENNReal Classical
/-- **Masters by frames.** On any lines there are masters, no more than kits, on which kits stand together just if klr beside counts them as sharing one. -/
theorem mastersByFrames {last : ℕ} (head : Fin (last + 1) → Klp.Rooms.Line) : ∃ guards ≤ last + 1, ∃ (guardOf : Fin (last + 1) → Fin guards) (keeper : Fin guards → Fin (last + 1)),
    (∀ master, guardOf (keeper master) = master) ∧ ∀ i j, guardOf i = guardOf j ↔ (head i).shares (head j) true := by
  let frame kit := (head kit).guard.form.1.2.2.2; let e := Fintype.equivFin (Set.range frame)
  refine ⟨_, (Fintype.card_range_le frame).trans_eq (Fintype.card_fin _), fun kit => e ⟨frame kit, kit, rfl⟩, fun master => (e.symm master).2.choose, fun master => ?_, fun i j => ?_⟩
  · exact (congrArg e (Subtype.ext (e.symm master).2.choose_spec)).trans (e.apply_symm_apply _)
  · rw [e.apply_eq_iff_eq, Subtype.mk.injEq, Klp.Rooms.Line.shares, decide_eq_true_iff]; exact ⟨fun k _ => k, fun k => k rfl⟩
/-- **klr copy's yes** gives the premise on fixed parts. -/
theorem fixesAlike_ofCopy {last : ℕ} {head : Fin (last + 1) → Klp.Rooms.Line} {batches links} (yes : Klp.Rooms.oneCopy (List.ofFn head) batches links) (kit) : (head kit).copy.2 = (head 0).copy.2 :=
  congrArg (·.2) (((of_decide_eq_true yes).2 _ (List.mem_ofFn.2 ⟨0, rfl⟩)).2 _ (List.mem_ofFn.2 ⟨kit, rfl⟩)).1.1
namespace Proof
theorem apart {all : Set Bytes} (no : Set.InjOn Bridge.hexDigest all) {a b : ByteArray} (u : L a ∈ all) (v : L b ∈ all) (e : L (blake false a) = L (blake false b)) : a = b :=
  Quick.Run.L_inj (no u v (by rw [Bridge.hexDigest, Bridge.hexDigest, Quick.Run.toByteArray_L, Quick.Run.toByteArray_L, e]))
open Klp.Rooms in
theorem said {last : ℕ} {size : Fin (last + 1) → ℕ} {lines : ∀ kit, Fin (size kit + 1) → Klp.Rooms.Line} {own links} (yes : besideSaysYes own (List.ofFn fun kit => List.ofFn (lines kit)) links) :
    (∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) ∧ beside (List.ofFn fun kit => (lines kit 0, links)) ∧ (own ∨ common (List.ofFn (lines · 0))) ∧ indexedAlike (List.ofFn (lines · 0)) := by
  have heads : (List.ofFn fun kit => List.ofFn (lines kit)).filterMap (·.head?) = List.ofFn (lines · 0) := by
    rw [List.ofFn_eq_map, List.filterMap_map, show _ ∘ _ = some ∘ (lines · 0) from funext fun kit => by simp [List.ofFn_succ], List.filterMap_eq_map, ← List.ofFn_eq_map]
  simp only [besideSaysYes, heads, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.forall_mem_ofFn_iff, List.map_ofFn, Function.comp_def] at yes
  exact ⟨yes.1.1.1, yes.1.1.2, yes.1.2, yes.2⟩
open Klp.Rooms in
/-- One frame, from klr beside, if no statement fixes a part or all fix the same. -/
theorem oneFrame {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Final.Rooms (kinds kit)} (kept : Sets.Kept sets) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}
    (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
    {links} (yes : beside (List.ofFn fun kit => (lines kit 0, links))) (fixes : (∀ kit, (lines kit 0).copy.2.2.idle) ∨ ∀ kit, (lines kit 0).copy.2 = (lines 0 0).copy.2) :
    Sets.OneFrame sets ∧ ∀ i j, (lines i 0).shares (lines j 0) true → ((sets i).files 0).schedules.guard.frame = ((sets j).files 0).schedules.guard.frame := by
  choose X _ side copy _ using Sets.Proof.line lined fit
  have each := ((of_decide_eq_true yes).2 _ (List.mem_ofFn.2 ⟨0, rfl⟩)).2 false
  have frame kit : ((sets kit).files 0).schedules.model.frame = ((sets 0).files 0).schedules.model.frame :=
    have z : (lines kit 0).model.form = (lines 0 0).model.form := each.2.2 _ (List.mem_ofFn.2 ⟨kit, rfl⟩) (decide_eq_true nofun)
    congrArg (·.1.2.2.2) ((congrArg (·.form) ((side kit).1 false)).symm.trans (z.trans (congrArg (·.form) ((side 0).1 false))))
  refine ⟨fixes.elim (fun idle => Sets.oneFrame_ofKept kept frame fun kit branch further m => ?_) fun same => ?_, fun i j e =>
    (congrArg (·.form.1.2.2.2) ((side i).1 true)).symm.trans ((of_decide_eq_true e rfl).trans (congrArg (·.form.1.2.2.2) ((side j).1 true)))⟩
  · have k := idle kit; rw [copy kit, show (sets kit).further 0 = some further from m] at k
    unfold Says.Further.fixesAt; split; exacts [k, rfl]
  have apart : let text kit := let files := (sets kit).files 0; Bridge.reading files.schedules files.layout false; ∀ kit, Bridge.hexDigest (text 0) = Bridge.hexDigest (text kit) → text 0 = text kit :=
    let ⟨_, _, apart⟩ := kept; fun i => apart ⟨0, 0, List.mem_append_right _ (.head _)⟩ ⟨i, 0, List.mem_append_right _ (.head _)⟩
  exact ⟨frame, apart, fun i j => carriedAlike ((sets i).setup 0) ((sets j).setup 0) (Sets.Proof.reading frame apart i j) ((congrArg (·.2) (copy i)).symm.trans (((same i).trans (same j).symm).trans (congrArg (·.2) (copy j))))⟩
variable [Lifetime] {copies : ℕ}
open Klp.Rooms in
/-- SeveralKits.checkers_givePasses, from one frame and weights. -/
theorem givePasses {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String)
    (read : ∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome)
    {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line} (runs : ∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i))
    (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) {links : ℕ} (yes : beside (List.ofFn fun kit => (lines kit 0, links)))
    (one : Sets.OneFrame sets) (w : Sets.Weights sets) (kept : Sets.Kept sets) (masters : Final.Beside.Masters sets (lines · 0)) (fewMasters : masters.count ≤ 16) :
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ (∀ kit, 2 ^ 13 ≤ (lines kit 0).serves ∧ 1 ≤ (lines kit 0).links) ∧
      ∀ requests turns, 1 ≤ requests → (∀ kit, requests ≤ min (lines kit 0).serves (2 ^ 15)) → requests ≤ turns → turns * (last + 1) ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, masters.count, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩, masters.of, masters.keeper⟩,
          List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
        pp.Passes ((last + 1) * (links + 1)) ∧ (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬first kit 0) ∧ ∀ kit i, ∃ places,
          (¬first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request := by
  have lined kit i : ((sets kit).setup i).Lined (plans kit i) (first kit i) (lines kit i) := ⟨_, _, _, _, (read kit i).1, runs kit i⟩
  choose checked planned sized _ each using fun kit => Keyed.Rooms.checker_givesPasses (sets kit) (pinned kit) (spec kit) (parameters kit) (read kit) (runs kit) (fit kit) ⟨w.1 kit⟩
  refine ⟨checked, planned, sized, fun requests turns some few le all => ?_⟩; intro pp
  have linked kit : links ≤ min (lines kit 0).links (2 ^ 15) := ((of_decide_eq_true yes).2 _ (List.mem_ofFn.2 ⟨kit, rfl⟩)).1
  replace each kit := each kit requests links some (le_min (le_min_iff.1 (few kit)).1 ((le_min_iff.1 (few kit)).2.trans (by have := Lifetime.least; omega))) (linked kit)
  have e kit : pp.kit kit = ⟨⟨_, kinds kit, pinned kit, (sets kit).files, (sets kit).further, checked kit, first kit⟩, spec kit, parameters kit, requests, links⟩ := by
    have at' {α : Type} {d : α} (f : Fin (last + 1) → α) : (List.ofFn f).getD kit d = f kit := by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos kit.2]; rfl
    exact congrArg₂ (fun a b => (⟨_, a, b, requests, links⟩ : Keyed.Rooms.PublicParameters)) (at' spec) (at' parameters)
  have passes kit : (pp.kit kit).Passes := e kit ▸ (each kit).1
  have staffed : pp.Staffed := ⟨passes, ⟨w⟩⟩
  have frames i j (e : masters.of i = masters.of j) : ((sets i).files 0).schedules.guard.frame = ((sets j).files 0).schedules.guard.frame := masters.alike.elim (fun own => own e ▸ rfl) fun y => y.1 i j e
  obtain ⟨alike, room⟩ := Final.Beside.checked staffed.site masters.of masters.keeper masters.keeps frames (first := (first · 0)) (fun kit => ⟨lined kit 0, planned kit 0⟩) few yes
  have are : pp.AreKits := ⟨staffed, masters.keeps, alike⟩
  have common : are.beside.Common := masters.alike.elim (Final.Beside.common_ofOwn (J := are.beside)) fun y =>
    Final.Beside.common_ofLines (J := are.beside) frames (first := (first · 0)) (fun kit => ⟨lined kit 0, planned kit 0⟩) y.2.1 y.2.2
  refine ⟨⟨are, ⟨List.length_ofFn, List.length_ofFn⟩, one, kept, common, room, ⟨le, all⟩, fewMasters, le_rfl⟩, ⟨⟨w⟩, ⟨(Keyed.Beside.spread common fun _ => (are.beside.site _).provider.tables.blank).choose⟩, fun kit => (Final.Rooms.Proof.sizes (passes kit).planned).1⟩, fun kit i => ?_⟩
  obtain ⟨places, takes, right⟩ := ((each kit).2 i).2
  refine ⟨places, takes, fun w s => ?_⟩
  obtain ⟨yes, request, a, b, wrong⟩ := right (w.1 kit) (s.1 kit)
  have is := (passes kit).toAreRooms; have is' := (each kit).1.toAreRooms
  exact ⟨fun c => let ⟨request, a, ⟨⟨_, valid⟩, verdict⟩, b⟩ := yes c; ⟨request, a, ⟨⟨is, valid⟩, fun bits m => ⟨is, (verdict bits m).2⟩⟩, b⟩, request, a, b, fun ⟨⟨_, valid⟩, verdict⟩ => wrong ⟨⟨is', valid⟩, fun bits m => ⟨is', (verdict bits m).2⟩⟩⟩
theorem passes_ofPrograms : Nonempty (SeveralKits.Rule copies) ∧ ∀ {last : ℕ} {size : Fin (last + 1) → ℕ} (given : ∀ kit, Fin (size kit + 1) → Given) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String),
    (∀ kit room, (given kit room).Yes (spec kit) (parameters kit)) → ∀ {own links}, besideSaysYes own (List.ofFn fun kit => List.ofFn fun room => (given kit room).line) links →
    ∃ setup : ∀ kit, Fin (size kit + 1) → Setup, (∀ kit room, let x := given kit room
      (setup kit room).Read x.pin x.texts (some x.statement) x.tokens ∧ (setup kit room).Beside x.certificates x.oneTimeNames x.batchNames ∧ (setup kit room).KeptAs x.build x.kept) ∧ let head kit := (given kit 0).line
    (Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ (given kit room).hashed (setup kit room)} →
    ((∀ kit, (head kit).copy.2.2.idle) ∨ ∀ kit, (head kit).copy.2 = (head 0).copy.2) → ∑ kit, (size kit + 1) ≤ 32 →
    ∀ guards ≤ 16, ∀ (guardOf : Fin (last + 1) → Fin guards) keeper, (∀ master, guardOf (keeper master) = master) → (own → guardOf.Injective) → (∀ i j, guardOf i = guardOf j → (head i).shares (head j) true) →
    ∃ (kinds : Fin (last + 1) → ℕ → Bool) (checked : ∀ kit, Fin (size kit + 1) → Scrolls), (∀ kit room, (given kit room).plans.map Klp.Rooms.wide = some (checked kit room)) ∧ (∀ kit, 2 ^ 13 ≤ (head kit).serves ∧ 1 ≤ (head kit).links) ∧
      ∀ requests turns, 1 ≤ requests → (∀ kit, requests ≤ min (head kit).serves (2 ^ 15)) → requests ≤ turns → turns * (last + 1) ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, guards, fun kit => ⟨size kit, kinds kit, (given kit · |>.toPinned), (setup kit · |>.toFiles), (setup kit · |>.further), checked kit, (given kit · |>.first)⟩, guardOf, keeper⟩,
          List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
        (∃ passes : Once.Kits.Passes ((last + 1) * (links + 1)) pp, ∀ kit room, (passes.each kit).rooms.setup room = setup kit room) ∧ (Nonempty pp.Model ∧ Nonempty pp.Safeguards ∧ ∀ kit, ¬(given kit 0).first) ∧ ∀ kit i, ∃ places,
          (¬(given kit i).first → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬(given kit i).first → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request) := by
  refine ⟨SeveralKits.rulesExist, fun {last size} given spec parameters yes own links beside => ?_⟩
  choose setup read besides keptAs using fun kit room => keep_givesSetup (yes kit room).keeps
  refine ⟨setup, fun kit room => ⟨read kit room, besides kit room, keptAs kit room⟩, ?_⟩
  intro head no fixes rooms guards few guardOf keeper keeps alone shares
  obtain ⟨fit, yes', common, indexed⟩ := said beside
  have runs kit room : Klp.Rooms.room (setup kit room).certificates (setup kit room).oneTimeNames (setup kit room).batchNames (given kit room).plans (given kit room).first (some (given kit room).statement) (given kit room).tokens (given kit room).pin (given kit room).texts = some (given kit room).line := by
    obtain ⟨a, b, c⟩ := besides kit room; rw [a, b, c]; exact (yes kit room).lined
  obtain ⟨kinds, shared⟩ : ∃ kinds : Fin (last + 1) → ℕ → Bool, ∀ kit room, (setup kit room).shared = kinds kit room :=
    ⟨fun kit n => if h : n < size kit + 1 then (setup kit ⟨n, h⟩).shared else false, fun kit room => by dsimp only; rw [dif_pos room.2]⟩
  choose sets sized same using fun kit => keptAndLined_giveRooms (setup kit) (read kit) (shared kit) (runs kit) (fit kit).1 fun room =>
    apart no ⟨kit, room, List.mem_append_right _ (.head _)⟩ ⟨kit, 0, List.mem_append_right _ (.head _)⟩
  obtain rfl : (fun kit => (sets kit).last) = size := funext sized
  obtain rfl : (fun kit => (sets kit).setup) = setup := funext fun kit => eq_of_heq (same kit)
  have lined kit i : ((sets kit).setup i).Lined (given kit i).plans (given kit i).first (given kit i).line := ⟨_, _, _, _, read kit i, runs kit i⟩
  have kept : Sets.Kept sets := ⟨fun kit room => (given kit room).texts, fun kit room => ⟨_, _, _, read kit room⟩, no.mono fun _ ⟨kit, room, m⟩ => by exact ⟨kit, room, List.mem_append_left _ (List.mem_append_left _ m)⟩⟩
  obtain ⟨one, frames⟩ := oneFrame kept lined fit yes' fixes
  have weights : Nonempty (sets 0).Weights :=
    let ⟨_, e⟩ := Option.isSome_iff_exists.1 (yes 0 0).tied
    let ⟨staff, _⟩ := (roomsChecker_givesStaff (sets 0) (lined 0) (fit 0)).1 (tiedFiles_haveWeights _ (read 0 0) _ (tiedKey_ties _ (read 0 0) e).1).1 fun _ => []; ⟨staff.tables.model.blank⟩
  let masters : Final.Beside.Masters sets head := ⟨guards, guardOf, keeper, keeps, common.imp alone fun common => ⟨fun i j e => frames i j (shares i j e), common, fun i j =>
    apart no ⟨i, 0, List.mem_append_right _ (.tail _ (.head _))⟩ ⟨j, 0, List.mem_append_right _ (.tail _ (.head _))⟩⟩⟩
  obtain ⟨checked, planned, sizes, k⟩ := givePasses sets (given · · |>.toPinned) spec parameters (fun kit i => ⟨read kit i, (yes kit i).tied⟩) runs fit yes' one (Sets.spread one 0 weights.some).choose kept masters few
  refine ⟨kinds, checked, planned, sizes, fun requests turns a b c d => ?_⟩
  obtain ⟨passes, rest⟩ := k requests turns a b c d
  have named : Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((sets kit).setup room).onceDigested} := fun _ ⟨kit, room, m⟩ _ ⟨kit', room', m'⟩ =>
    no ⟨kit, room, List.mem_append_left _ (List.mem_append_right _ m)⟩ ⟨kit', room', List.mem_append_left _ (List.mem_append_right _ m')⟩
  have formed := kept.formedOnce (Sets.indexedAlike_ofLines (lined · 0) indexed) named fun kit room => ⟨_, _, _, _, keptAs kit room, (yes kit room).seals⟩
  exact ⟨⟨⟨passes, formed, rooms⟩, fun _ _ => rfl⟩, rest⟩
end Proof
end KL.Keyed.Own
