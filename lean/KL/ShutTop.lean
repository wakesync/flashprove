-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShutTop.lean: what doors and given contents add to statements falls away for files. -/
import KL.Shut
import KL.FinalMore
import KL.FinalShapes
import KL.FinalSpecAlone
import KL.FinalVariant
import KL.FinalOnceSetsRun
import KL.ArchKeyTrees
import KL.FinalOnceHallsFormed
namespace KL.Shut
open KL.Final KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open Dsl (Inputs readFiles)

/-! ## Shut doors -/
/-- A check behind the shut door is the check. -/
theorem doors (P) (test : Bool) (faults) (ms : List Move) : Door.shut.or P test = test ∧ Door.shut.spares P faults = faults ∧ Door.shut.weigh ms = ms.length := ⟨rfl, rfl, rfl⟩
theorem closed {T : Papers} (shut : T.Shut) : ¬T.part.door.lets True := by rw [shut.2.2]; nofun
theorem read_iff {files : PublicFiles} {pin src statement tokens} : files.Read pin src statement tokens ↔ L (pinOf src) = L pin ∧ (papers src = .ok (files.schedules, true) ∧ laidBy (laidOf src) = files.layout) ∧
    (Entry.listed files.certificates files.schedules files.layout ∧ Entry.hashed src files.schedules) ∧
    (if Entry.stated statement files.schedules files.layout then files.further = none else files.further ≠ none ∧ files.further = Entry.further statement tokens files.schedules files.layout) ∧
    files.shared = !files.schedules.lists.isEmpty :=
  ⟨fun r => ⟨r.pinned, r.read, r.listed, r.stated, r.kind⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, parse_iff.2 b, .inr c, d, e⟩⟩
theorem listed_iff {files : PublicFiles} (shut : files.schedules.Shut) : files.Listed ↔ files.Listed (indexTied files.schedules) :=
  and_congr_right' (and_congr_left' ⟨fun k => k.2.resolve_left (closed shut), fun k => ⟨tied_few k, .inr k⟩⟩)
/-- **The frames name the indexes.** -/
theorem named {setup : Final.Setup} (shut : setup.schedules.Shut) : indexTied setup.schedules := ((listed_iff shut).1 setup.listed).2.1
theorem namedOnce {T} (k : indexTied T) (guard) : onceTied (bif guard then T.guard else T.model) := by have := tied_once k guard; cases guard <;> exact this
section
variable {setup other : Final.Setup} (a : setup.schedules.Shut) (b : other.schedules.Shut)
include a b
theorem frameFixesTheIndex : type_of% (@Final.frameFixesTheIndex setup other ⟨named a, named b⟩) := @Final.frameFixesTheIndex setup other ⟨named a, named b⟩
theorem frameFixesTheRows : type_of% (@Once.frameFixesTheRows setup other ⟨named a, named b⟩) := @Once.frameFixesTheRows setup other ⟨named a, named b⟩
theorem frameNamesOneIndex : type_of% (@Once.frameNamesOneIndex setup other ⟨named a, named b⟩) := @Once.frameNamesOneIndex setup other ⟨named a, named b⟩
end
theorem formed_of {kinds} (rooms : Rooms kinds) (shut : ∀ room, (rooms.setup room).schedules.Shut) : type_of% (rooms.formed_of fun room => named (shut room)) := rooms.formed_of fun room => named (shut room)
theorem formedUnderRoots : (∀ J : Joint, (∀ i, (J.setup i).schedules.Shut) → (∀ i, (J.setup i).FormedOnce) → Set.InjOn hexDigest {x | ∃ i, x ∈ (J.setup i).onceDigested} → J.FormedOnce) ∧
    ∀ J : Ring, (∀ i, ((J.site i).rooms.setup 0).schedules.Shut) → (∀ i, (J.site i).rooms.FormedOnce) → Set.InjOn hexDigest {x | ∃ i, x ∈ ((J.site i).rooms.setup 0).onceDigested} → J.FormedOnce :=
  ⟨fun J k => Once.formedUnderRoots.1 J fun i => named (k i), fun J k => Once.formedUnderRoots.2 J fun i => named (k i)⟩
theorem courtFormedOnce {J : Court} (shut : ∀ i, ((J.ring.site i).rooms.setup 0).schedules.Shut) (kits : ∀ i, (J.ring.site i).rooms.FormedOnce) (judges : ∀ j, (J.judge j).FormedOnce)
    (noCollision : Set.InjOn hexDigest {x | ∃ y, x ∈ onceNaming (J.half y)}) : J.FormedOnce :=
  Court.formedOnce (fun | .inl y => namedOnce (named (shut y.1)) y.2 | .inr y => namedOnce (J.judge y.1).listed.2.1 y.2) kits judges noCollision
theorem hallsFormedOnce {G : Floor} {J : Halls G} (shut : ∀ ids i s, (J.hall ids).seat i = .kit s → (s.rooms.setup 0).schedules.Shut)
    (seats : ∀ ids i, let seat := (J.hall ids).seat i; seat.FormedOnce ∧ (seat matches .sealed .. → ∀ guard, onceTied (seat.onceHalf guard)))
    (noCollision : ∀ ids, Set.InjOn hexDigest {x | ∃ y, x ∈ onceNaming ((J.hall ids).half y)}) : J.FormedOnce := by
  refine Halls.formedOnce (fun ids i => ⟨(seats ids i).1, ?_⟩) noCollision
  have a := shut ids i; have b := (seats ids i).2
  generalize (J.hall ids).seat i = seat at a b ⊢
  obtain s | ⟨s, x⟩ | ⟨j, _⟩ := seat
  exacts [namedOnce (named (a s rfl)), b rfl, namedOnce j.listed.2.1]
theorem enoughTrees [Lifetime] (pp : Keyed.OneSetup.PublicParameters) (shut : pp.files.schedules.Shut) (short : let T := pp.files.schedules.model.ties; Arch.Proof.sentWords (T.at true).moves ≤ (T.at false).moves.length + 2) :
    pp.files.modelKey.trees ≤ pp.trees := Arch.enoughTrees pp (by rw [shut.1]; exact short)
/-- What left Lineup.served is tested beside it. -/
theorem provider_served {setup : Final.Setup} (shut : setup.schedules.Shut) (provider : Provider setup) : type_of% (Final.provider_served provider) ∧ plainClass setup.layout := by
  refine ⟨Final.provider_served provider, ?_⟩
  have c := (Final.Proof.formed provider.accepted).2
  simp only [pairBlank, shut.2.2, (doors _ true _ []).2.1, List.flatten_eq_nil_iff, List.append_eq_nil_iff] at c
  have fst : (plainest setup.schedules setup.layout).map (·.1) = pair setup.schedules setup.layout := by rw [plainest, List.map_append, List.map_map, List.map_map]; exact honesty_fst ..
  have some : 0 < (plainest setup.schedules setup.layout).length := by rw [← List.length_map (·.1), fst]; exact Lineup.length_members.1
  have := c.2.2 _ (List.mem_mapIdx.2 ⟨0, some, rfl⟩)
  simp only [List.append_eq_nil_iff, Even.need_nil] at this; exact this.1.1.1
theorem shapes_iff {setup : Final.Setup} (shut : setup.schedules.Shut) (depth dial list) : ShapesAreCommitted setup depth dial list ↔
    ∀ shape ∈ Menu.Shape.chosen depth list, ∃ blank : setup.Weights, @Menu.Shape.Has depth shape (@Menu.families depth dial) blank.tensors ∧
      (depth.spec = "" → ∀ entry ∈ Cards.matrices setup.layout, blank.tensors entry.n.layer entry.n.key = 0) ∧
      ∀ function ∈ setup.functions[0]?, ∀ tensors, Cards.Like setup.layout function blank.tensors tensors → OnTheLayout setup tensors →
        @Menu.Shape.Has depth shape (@Menu.families depth dial) tensors ∧
        ∃ weights : setup.Weights, weights.function = some function ∧ Spec.Twins weights.tensors tensors ∧ @Menu.Shape.Has depth shape (@Menu.families depth dial) weights.tensors ∧
          (∀ tokens : List Token, tokens.length ≤ depth.rows → function.logits weights.tensors tokens = function.logits tensors tokens) ∧
          (∀ words : List Token, words.length ≤ depth.rows + 9 → setup.nextToken weights words = some (function.sampled tensors words)) ∧
          (∀ prompt output, setup.ValidOutput weights prompt output ↔ setup.WellFormed prompt output ∧ (request prompt output).ScoredBy ((request prompt output).gaps (function.sampler tensors))) ∧
          (setup.schedules.terms.clamps = false → ∀ safeguard prompt output verdict, setup.WellFormed prompt output →
            (setup.IsWholeVerdict weights safeguard prompt output verdict ↔ function.branch.IsRight tensors (safeguard.tensors weights) prompt output verdict)) := by
  simp only [ShapesAreCommitted, eq_true (closed shut), true_imp_iff]

/-! ## Contents from files -/
variable {x y : Inputs} (a : x.given = none) (b : y.given = none)
theorem prepared {spec parameters} (h : x.Prepared spec parameters) : x.given = none := let ⟨_, _, _, _, _, k⟩ := h; k
include a
theorem inputs : x.contents = readFiles x.data ∧ x.read = x.own.resolved (readFiles x.data) ∧ (x.filed ↔ ∀ digits ∈ x.own.files, ((readFiles x.data).lookup digits).isSome) ∧
    (x.checked ↔ (x.spec.check (readFiles x.data) x.parameters).toOption.isSome ∧ x.spec.outerFaults = [] ∧ x.read.turnsClear ∧ (x.own.filled (readFiles x.data)).turnsFound ∧ x.spec.paired.toOption.isSome) := by
  rw [← Inputs.contents_eq a]; exact ⟨rfl, rfl, .rfl, by simp only [Inputs.checked, a, Option.isNone_none, true_imp_iff]⟩
include b
theorem filesCollide_iff : FilesCollide x y ↔ ∃ s ∈ x.data, ∃ t ∈ y.data, Dsl.FilesCollide s t := ⟨(· a b), fun h _ _ => h⟩
theorem oneVariant_oneEnding {files other : PublicFiles} {text text'} (tie : x.Ties files.schedules files.layout text) (tie' : y.Ties other.schedules other.layout text')
    (same : x.spec.families = y.spec.families ∧ x.spec.proves = y.spec.proves ∧ x.data = y.data) : files.ending = other.ending :=
  Final.oneVariant_oneEnding tie tie' ⟨same.1, same.2.1, by rw [Inputs.contents_eq a, Inputs.contents_eq b, same.2.2]⟩
omit a b
/-- Inputs without given contents are the four fields. -/
theorem plain (P : Inputs → Prop) : ((∀ y, y.given = none → P y) ↔ ∀ s p k d, P ⟨s, p, k, d, none⟩) ∧ ((∃ y, y.given = none ∧ P y) ↔ ∃ s p k d, P ⟨s, p, k, d, none⟩) :=
  ⟨⟨fun h _ _ _ _ => h _ rfl, fun h ⟨_, _, _, _, _⟩ e => by cases e; exact h ..⟩, fun ⟨⟨_, _, _, _, _⟩, e, h⟩ => by cases e; exact ⟨_, _, _, _, h⟩, fun ⟨_, _, _, _, h⟩ => ⟨_, rfl, h⟩⟩
end KL.Shut
