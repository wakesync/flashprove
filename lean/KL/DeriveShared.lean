-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DeriveShared.lean: Derive for several specs on one model block and one commitment to it. Limits: those of KL/ArchTop; that all members can be committed isn't stated here. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DeriveRun
import KL.ResealTop
import KL.ArchTop
import KL.ArchPickedMore
namespace KL.Derive
open KL.Klv KL.Main KL.Final KL.Klp.Rooms
open KL.Bridge hiding Setup Files
open Keyed.OneSetup (Spec Par)
open Keyed.OwnCounts (PublicParameters)
open Keyed.InOrder (itsFirst)
open Quick.Run (L)
/-- What Derive gives for one spec, with the lines of its programs. -/
structure Kit extends Description where
  spec : Spec
  par : Par
  files : Fin (last + 1) → PublicFiles
  lines : Fin (last + 1) → Klp.Rooms.Line
abbrev Kit.planned (x : Kit) : Keyed.Rooms.Planned := x.toDescription.planned x.files
abbrev Kit.block (x : Kit) : Part → Block := Derive.block x.spec x.par
/-- All that the programs name by a digest. -/
def Kit.hashed (x : Kit) : List (List UInt8) := (List.finRange _).flatMap fun i => let T := (x.files i).schedules
  Tie.digested (x.programs i).texts T (x.files i).layout ++ indexBytes T :: [T.model, T.guard].flatMap fun h => onceBytes h :: (onceData h).map L
def Distinct (l : List (List UInt8)) : Prop := ∀ x ∈ l, ∀ y ∈ l, hexDigest x = hexDigest y → x = y
instance {l} : Decidable (Distinct l) := by unfold Distinct; infer_instance
def Kit.second (x : Kit) : ByteArray := let files := x.files 0; write (Klp.Rooms.second files.schedules files.layout (files.further.map (·.1)))
def Unlike {n} (kits : Fin n → Kit) : Prop := Distinct ((List.finRange _).flatMap (kits · |>.hashed)) ∧ ∀ i j, L (Hash.blake false (kits i).second) = L (Hash.blake false (kits j).second) → (kits i).second = (kits j).second
instance {n kits} : Decidable (@Unlike n kits) := by unfold Unlike; infer_instance
def Generator.kit (G : Generator) (spec : Spec) (par : Par) : Except String Kit := do
  let _ ← G.derive spec par
  let d ← some? (G.programs spec par) ""
  let all ← each fun i => (d.programs i).check spec par
  return ⟨d, spec, par, (all · |>.1), (all · |>.2)⟩
/-- The number of the last spec. -/
abbrev lastOf (specs : List Spec) : ℕ := specs.length - 1
variable [Lifetime]
/-- Each spec is derived; all have one model block; the counts are small; no two files have one digest. -/
def Generator.kits (G : Generator) (copies : ℕ) (specs : List Spec) (par : Keyed.OwnCounts.Par) : Except String (Fin (lastOf specs + 1) → Kit) := do
  need (specs.length = lastOf specs + 1 ∧ par.kits.length = lastOf specs + 1) "each spec wants its parameters"
  let kits ← each fun i => do G.kit (← some? specs[i.1]? "") (← some? par.kits[i.1]? "")
  need (∀ i, (kits i).block none = (kits 0).block none) "the specs have different model blocks"
  need (indexedAlike (List.ofFn fun i => (kits i).lines 0)) "some commit programs have an index, and others have none"
  need (∑ i, ((kits i).last + 1) ≤ 32 ∧ ∑ i, ((kits i).par.links + 1) ≤ copies ∧ (∀ i, (kits i).par.requests ≤ 2 ^ 15) ∧ 1 ≤ par.turns ∧ par.turns ≤ Lifetime.turns) "too many programs, links, requests or turns"
  need (Unlike kits) "two files have one digest"
  return kits
/-- Which specs share a commitment to their constraints. -/
structure Guards (last : ℕ) where
  count : ℕ
  of : Fin (last + 1) → Fin count
  keeper : Fin count → Fin (last + 1)
def Guards.planned {last} (g : Guards last) (kits : Fin (last + 1) → Kit) : Keyed.SeveralKits.Planned := ⟨last, g.count, (kits · |>.planned), g.of, g.keeper⟩
/-- Only equal blocks share one. -/
def Guards.Fit {last} (g : Guards last) (kits : Fin (last + 1) → Kit) : Prop := (∀ j, g.of (g.keeper j) = j) ∧ ∀ i, (kits i).block (some 0) = (kits (g.keeper (g.of i))).block (some 0)
instance {last g kits} : Decidable (@Guards.Fit last g kits) := by unfold Guards.Fit; infer_instance
/-- **Any function** says who shares. -/
abbrev Sharing : Type := ∀ specs : List Spec, Keyed.OwnCounts.Par → Guards (lastOf specs)
/-- **Derive for several specs**, with the tests of klr beside. -/
def Generator.deriveAll (G : Generator) (sharing : Sharing) (copies : ℕ) (specs : List Spec) (par : Keyed.OwnCounts.Par) : Except String PublicParameters := do
  let kits ← G.kits copies specs par
  let g := sharing specs par
  need (g.count ≤ 16 ∧ g.Fit kits) "different blocks share a commitment, or there are over 16"
  need (beside (List.ofFn fun i => ((kits i).lines 0, (kits i).par.links))) "a commitment's masks don't cover all that is opened"
  need (g.of.Injective ∨ Klp.Rooms.common (List.ofFn fun i => (kits i).lines 0)) "programs on a shared commitment load different rows"
  return ⟨g.planned kits, specs, par⟩
def Generator.AcceptsAll (G : Generator) (sharing : Sharing) (copies : ℕ) (specs : List Spec) (par : Keyed.OwnCounts.Par) : Prop := ∃ pp, G.deriveAll sharing copies specs par = .ok pp
noncomputable section
def noKits : Keyed.SeveralKits.Planned := ⟨0, 1, fun _ => nothing, id, id⟩
def Generator.plannerAll (G : Generator) (sharing : Sharing) (copies : ℕ) : Keyed.OwnCounts.Planner := fun specs par => match G.deriveAll sharing copies specs par with | .ok pp => pp.toPlanned | .error _ => noKits
/-- First programs are tried first. -/
abbrev inOrder : Keyed.InOrder.OwnCounts.Order := fun pp kit => itsFirst (pp.kit kit)

/-! ## Proofs -/

variable {G : Generator} {copies : ℕ} {specs : List Spec} {par : Keyed.OwnCounts.Par} {kits : Fin (lastOf specs + 1) → Kit}
omit [Lifetime] in
theorem Generator.kit_iff {spec par} {x : Kit} : G.kit spec par = .ok x ↔ (x.spec = spec ∧ x.par = par) ∧ G.programs spec par = some x.toDescription ∧ x.Passes spec par x.files x.lines ∧ ∀ part, x.part x.files 0 part = G.commit (block spec par part) := by
  simp only [kit, then_ok, some?_ok, each_ok, derive_iff, pure, Except.pure, Except.ok.injEq]
  refine ⟨?_, fun ⟨⟨u, v⟩, a, b, c⟩ => ⟨_, ⟨_, a, _, _, b, c, rfl⟩, _, a, fun i => (x.files i, x.lines i), fun i => Program.check_iff.2 (b.each i), by rw [← u, ← v]⟩⟩
  rintro ⟨_, ⟨d, a, files, lines, b, c, -⟩, _, a', all, e, rfl⟩; cases a.symm.trans a'
  obtain rfl : all = fun i => (files i, lines i) := funext fun i => Except.ok.inj ((e i).symm.trans (Program.check_iff.2 (b.each i)))
  exact ⟨⟨rfl, rfl⟩, a, b, c⟩
/-- What the first part of the check says. -/
structure Derived (G : Generator) (copies : ℕ) (specs : List Spec) (par : Keyed.OwnCounts.Par) (kits : Fin (lastOf specs + 1) → Kit) : Prop where
  count : specs.length = lastOf specs + 1 ∧ par.kits.length = lastOf specs + 1
  each : ∀ i, let x := kits i; (specs[i.1]? = some x.spec ∧ par.kits[i.1]? = some x.par) ∧ G.kit x.spec x.par = .ok x
  model : ∀ i, (kits i).block none = (kits 0).block none
  indexed : indexedAlike (List.ofFn fun i => (kits i).lines 0)
  few : ∑ i, ((kits i).last + 1) ≤ 32 ∧ ∑ i, ((kits i).par.links + 1) ≤ copies ∧ (∀ i, (kits i).par.requests ≤ 2 ^ 15) ∧ 1 ≤ par.turns ∧ par.turns ≤ Lifetime.turns
  apart : Unlike kits
theorem Generator.kits_iff : G.kits copies specs par = .ok kits ↔ Derived G copies specs par kits := by
  simp only [Generator.kits, then_ok, need_ok, some?_ok, each_ok, pure, Except.pure, Except.ok.injEq, exists_const]
  refine ⟨?_, fun k => ⟨k.count, _, fun i => ⟨_, (k.each i).1.1, _, (k.each i).1.2, (k.each i).2⟩, k.model, k.indexed, k.few, k.apart, rfl⟩⟩
  rintro ⟨a, _, b, c, d, e, f, rfl⟩
  exact ⟨a, fun i => by obtain ⟨_, u, _, v, w⟩ := b i; obtain ⟨rfl, rfl⟩ := (kit_iff.1 w).1; exact ⟨⟨u, v⟩, w⟩, c, d, e, f⟩
namespace Derived
variable (k : Derived G copies specs par kits)
include k
theorem passes (i) : (kits i).Passes (kits i).spec (kits i).par (kits i).files (kits i).lines := (Generator.kit_iff.1 (k.each i).2).2.2.1
abbrev sets (i) := (k.passes i).areRooms.rooms
theorem onePart {i j part} (same : (kits i).block part = (kits j).block part) : (kits i).part (kits i).files 0 part = (kits j).part (kits j).files 0 part :=
  ((Generator.kit_iff.1 (k.each i).2).2.2.2 part).trans ((congrArg _ same).trans ((Generator.kit_iff.1 (k.each j).2).2.2.2 part).symm)
theorem read (i room) : let p := (kits i).programs room; ((k.sets i).setup room).Read p.pinned.pin p.texts (some p.statement) p.tokens := (k.passes i).setup_eq room ▸ ((k.passes i).each room).reads.1
theorem lined (i room) : let p := (kits i).programs room; ((k.sets i).setup room).Lined p.plans p.first ((kits i).lines room) := ⟨_, _, _, _, k.read i room, ((k.passes i).each room).run⟩
theorem mem {i room x} (m : let T := ((kits i).files room).schedules; x ∈ Tie.digested ((kits i).programs room).texts T ((kits i).files room).layout ∨ x ∈ ((k.sets i).setup room).onceDigested) : x ∈ (List.finRange _).flatMap (kits · |>.hashed) :=
  List.mem_flatMap.2 ⟨i, List.mem_finRange _, List.mem_flatMap.2 ⟨room, List.mem_finRange _, List.mem_append.2 m⟩⟩
theorem kept : Sets.Kept k.sets := ⟨_, fun i room => ⟨_, _, _, k.read i room⟩, fun _ ⟨_, _, a⟩ _ ⟨_, _, b⟩ => k.apart.1 _ (k.mem (.inl a)) _ (k.mem (.inl b))⟩
theorem formed : Sets.AllFormedOnce k.sets := .ofKept k.kept (Sets.indexedAlike_ofLines (k.lined · 0) k.indexed) (fun _ ⟨_, _, a⟩ _ ⟨_, _, b⟩ => k.apart.1 _ (k.mem (.inr a)) _ (k.mem (.inr b)))
  fun i room => (k.passes i).setup_eq room ▸ ((k.passes i).each room).formed
theorem oneFrame : Sets.OneFrame k.sets := by
  have part i j := k.onePart ((k.model i).trans (k.model j).symm)
  refine ⟨fun i => congrArg (·.half.frame) (part i 0), fun i _ => congrArg (·.layout) (part 0 i), fun i j w => ⟨⟨w.1, ?_, ?_⟩, rfl⟩⟩
  · exact (congrArg (clip ·.half.shape w.1) (part j i)).trans w.2.1
  · have e := congrArg (·.Format) (key_ofPart (a := ((k.passes i).each 0).setup) (b := ((k.passes j).each 0).setup) (part i j))
    rw [← (k.passes i).setup_eq, ← (k.passes j).setup_eq] at e; exact (congrFun e _).mp w.2.2
variable (g : Guards (lastOf specs))
theorem kit_eq (i) : PublicParameters.kit ⟨g.planned kits, specs, par⟩ i = ⟨(kits i).planned, (kits i).spec, (kits i).par⟩ :=
  congrArg₂ (Keyed.Rooms.PublicParameters.mk _) ((List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · _) (k.each i).1.1)) ((List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · _) (k.each i).1.2))
theorem oneText (fit : g.Fit kits) : KL.Picked.Shared.OneText ⟨g.planned kits, specs, par⟩ := fun i =>
  ⟨(k.passes i).oneText, congrArg (·.states) (k.onePart (k.model i)), congrArg (·.states) (k.onePart (fit.2 i))⟩
theorem requests (i) : 1 ≤ (kits i).par.requests ∧ (kits i).par.requests ≤ min ((kits i).lines 0).serves (2 ^ 15) := by
  obtain ⟨_, -, covers, n⟩ := (k.passes i).covers
  have n' := (of_decide_eq_true covers).1; rw [← n] at n'
  exact ⟨n'.1, le_min ((n'.2 _ (by simp [List.ofFn_succ])).1.trans (min_le_left ..)) (k.few.2.2.1 i)⟩
theorem met (i room) : let pp : PublicParameters := ⟨g.planned kits, specs, par⟩; Arch.Met (Arch.Shared.relation pp) ⟨i, room⟩ (¬(pp.kit i).first room) ((pp.kit i).room room) := by
  intro pp
  have m : ∀ room, Arch.Met (Arch.Rooms.relation Arch.Rooms.among (pp.kit i)) room (¬(pp.kit i).first room) ((pp.kit i).room room) := by rw [k.kit_eq]; exact fun room => ((k.passes i).gives.2.2 room).2
  have takes x : (Arch.Rooms.relation Arch.Rooms.among (pp.kit i)).takes room x → (Arch.Shared.relation pp).takes ⟨i, room⟩ x := fun ⟨a, y, b, c⟩ => ⟨a, ⟨i, y⟩, congrArg (Sigma.mk i) b, c⟩
  exact ⟨fun t x a b => takes x ((m room).1 t x a b), fun w s score t a b => ((m room).2 (w.1 i) (s.1 i) score t a b).imp_left (.imp fun x => .imp_right (.imp_right (.imp_left fun y z => takes x (y z))))⟩
end Derived
namespace Generator
variable {sharing : Sharing} {pp : PublicParameters}
/-- **The check is klr beside's**, with equal blocks, counts and no collision. -/
theorem deriveAll_iff : G.deriveAll sharing copies specs par = .ok pp ↔ ∃ kits, Derived G copies specs par kits ∧ let g := sharing specs par; (g.count ≤ 16 ∧ g.Fit kits) ∧ beside (List.ofFn fun i => ((kits i).lines 0, (kits i).par.links)) ∧
    (g.of.Injective ∨ Klp.Rooms.common (List.ofFn fun i => (kits i).lines 0)) ∧ ⟨g.planned kits, specs, par⟩ = pp := by
  simp only [deriveAll, then_ok, need_ok, kits_iff, pure, Except.pure, Except.ok.injEq, exists_const]
theorem plannedAll_eq (ok : G.deriveAll sharing copies specs par = .ok pp) : (G.plannerAll sharing copies).derive specs par = pp := by
  obtain ⟨_, -, -, -, -, rfl⟩ := deriveAll_iff.1 ok; simp only [Keyed.OwnCounts.Planner.derive, plannerAll, ok]
/-- **What Derive gives passes the indexer's check**, also under the separators of each hash function; secrets exist, and each program has right and wrong requests. -/
theorem deriveAll_gives (ok : G.deriveAll sharing copies specs par = .ok pp) : (KL.Picked.Shared.Admitted copies inOrder KL.Picked.Shared.resealer pp ∧ (KL.Picked.Shared.digests copies inOrder KL.Picked.Shared.resealer pp).evaluate FlashProve.blake2b = (fun are => are.beside.own, true)) ∧
    (Nonempty pp.Model ∧ Nonempty pp.Safeguards) ∧ ∀ i room, Arch.Met (Arch.Shared.relation pp) ⟨i, room⟩ (¬(pp.kit i).first room) ((pp.kit i).room room) := by
  obtain ⟨kits, k, ⟨few, fit⟩, yes, asked, rfl⟩ := deriveAll_iff.1 ok
  generalize sharing specs par = g at *
  let pp : PublicParameters := ⟨g.planned kits, specs, par⟩
  have c i : KL.Picked.Rooms.Checked (pp.kit i) := k.kit_eq g i ▸ (k.passes i).gives.1
  have own i : (pp.kit i).par = (kits i).par := congrArg (·.par) (k.kit_eq g i)
  obtain ⟨w⟩ := (k.passes 0).gives.2.1.1
  have staffed : pp.Staffed := ⟨(c · |>.toPasses), ⟨(Sets.spread k.oneFrame 0 w).choose⟩⟩
  have part i := k.onePart (fit.2 i)
  have frames i j (e : g.of i = g.of j) := congrArg (·.half.frame) ((part i).trans (e ▸ (part j).symm))
  obtain ⟨alike, room⟩ := Final.Beside.checked staffed.site g.of g.keeper fit.1 frames (fun i => ⟨k.lined i 0, rfl⟩)
    (fun i => (congrArg (·.requests) (own i)).trans_le (k.requests i).2) ((congrArg (fun n : _ → Par => beside (List.ofFn fun i => ((kits i).lines 0, (n i).links)) = true) (funext own)).mpr yes)
  have are : pp.AreKits := ⟨staffed, fit.1, alike⟩
  have common : are.beside.Common := asked.elim (Final.Beside.common_ofOwn (J := are.beside)) fun y => Final.Beside.common_ofLines (J := are.beside) frames (fun i => ⟨k.lined i 0, rfl⟩) y k.apart.2
  have once : pp.Passes copies := ⟨are, k.count, k.oneFrame, k.kept, common, room, k.few.2.2.2, ⟨few, (Finset.sum_congr rfl fun i _ => by rw [own]).trans_le k.few.2.1⟩, k.formed, k.few.1⟩
  exact ⟨KL.Picked.Shared.resealer_serves ⟨⟨once, fun i => (Keyed.InOrder.Rostered.ordered (once.each i) ⟨_, _, k.lined i, (k.passes i).roster⟩).1⟩, fun i => (c i).unlisted⟩ (k.oneText g fit) fun i room => ((k.passes i).each room).plain,
    ⟨staffed.weights, ⟨(Keyed.Beside.spread common fun _ => (are.beside.site _).provider.tables.blank).choose⟩⟩, k.met g⟩
omit [Lifetime] in
theorem notPinned {spec par} (files) : ¬(nothing.pinned 0).States files spec par := fun k => absurd (congrArg ByteArray.size (Quick.Run.L_inj k.read.pinned)) (by simp [nothing])
theorem acceptsAll_of (passes : ((G.plannerAll sharing copies).derive specs par).Staffed) : G.AcceptsAll sharing copies specs par := by
  unfold AcceptsAll; cases e : G.deriveAll sharing copies specs par; swap; · exact ⟨_, rfl⟩
  simp only [Keyed.OwnCounts.Planner.derive, plannerAll, e] at passes
  exact absurd ((passes.each 0).stated 0) (notPinned _)
def _root_.KL.Derive.Yeses.kit (y : Yeses) : Kit := ⟨y.description, y.spec, y.par, (y.setup ·), (y.given · |>.line)⟩
/-- **Behind the programs' yeses** (derived_ofPrograms gives such a generator) and klr beside's, inputs with one model block are accepted, short of a collision. -/
theorem acceptsAll_ofPrograms (yes : Fin (lastOf specs + 1) → Yeses) (count : specs.length = lastOf specs + 1 ∧ par.kits.length = lastOf specs + 1)
    (made : ∀ i, let y := yes i; (specs[i.1]? = some y.spec ∧ par.kits[i.1]? = some y.par) ∧ G.programs y.spec y.par = some y.description ∧ G.Accepts y.spec y.par) (model : ∀ i, (yes i).kit.block none = (yes 0).kit.block none)
    (few : ∑ i, ((yes i).last + 1) ≤ 32 ∧ ∑ i, ((yes i).par.links + 1) ≤ copies ∧ (∀ i, (yes i).par.requests ≤ 2 ^ 15) ∧ 1 ≤ par.turns ∧ par.turns ≤ Lifetime.turns)
    (noCollision : Set.InjOn hexDigest {x | ∃ i room, x ∈ ((yes i).given room).hashed ((yes i).setup room)}) : let head i := ((yes i).given 0).line
    indexedAlike (List.ofFn head) → Derived G copies specs par (yes · |>.kit) ∧ let g := sharing specs par
      (g.count ≤ 16 ∧ g.Fit (yes · |>.kit) → beside (List.ofFn fun i => (head i, (yes i).par.links)) → g.of.Injective ∨ Klp.Rooms.common (List.ofFn head) → G.AcceptsAll sharing copies specs par) := by
  intro head indexed
  have k : Derived G copies specs par (yes · |>.kit) := by
    refine ⟨count, fun i => ⟨(made i).1, ?_⟩, model, indexed, few, fun x a y b => ?_, fun i j e => Quick.Run.L_inj (noCollision ⟨i, 0, List.mem_append_right _ (.tail _ (.head _))⟩ ⟨j, 0, List.mem_append_right _ (.tail _ (.head _))⟩ ?_)⟩
    · obtain ⟨_, ok⟩ := (made i).2.2; obtain ⟨_, a, files, lines, b, c, -⟩ := derive_iff.1 ok; cases a.symm.trans (made i).2.1
      have e room := Prod.mk.inj (Except.ok.inj ((Program.check_iff.2 (b.each room)).symm.trans (Program.check_iff.2 ((yes i).passes room))))
      obtain rfl := funext (e · |>.1); obtain rfl := funext (e · |>.2); exact kit_iff.2 ⟨⟨rfl, rfl⟩, a, b, c⟩
    · have mem {x} (m : x ∈ (List.finRange _).flatMap (yes · |>.kit.hashed)) : ∃ i room, x ∈ ((yes i).given room).hashed ((yes i).setup room) :=
        let ⟨i, _, m⟩ := List.mem_flatMap.1 m; let ⟨room, _, m⟩ := List.mem_flatMap.1 m; ⟨i, room, List.mem_append_left _ m⟩
      exact noCollision (mem a) (mem b)
    · simp only [hexDigest, Hash.blake_eq, Quick.Run.L_toByteArray] at e ⊢; exact congrArg _ e
  exact ⟨k, fun a b c => ⟨_, deriveAll_iff.2 ⟨_, k, a, b, c, rfl⟩⟩⟩
variable (G sharing copies)
/-- **There are keys just if Derive gives no error**, with files fixed ahead and under the separators. -/
theorem acceptsAll_eq : let derived := (G.plannerAll sharing copies).derive
    (G.AcceptsAll sharing copies = fun specs par => Keyed.InOrder.OwnCounts.Passes copies inOrder (derived specs par)) ∧ G.AcceptsAll sharing copies = fun specs par => KL.Picked.Shared.Admitted copies inOrder KL.Picked.Shared.resealer (derived specs par) :=
  ⟨funext₂ fun _ _ => propext ⟨fun ⟨_, ok⟩ => plannedAll_eq ok ▸ ((deriveAll_gives ok).1.1 FlashProve.blake2b).toPasses, fun k => acceptsAll_of k.once.toStaffed⟩,
    funext₂ fun _ _ => propext ⟨fun ⟨_, ok⟩ => plannedAll_eq ok ▸ (deriveAll_gives ok).1.1, fun k => acceptsAll_of (k FlashProve.blake2b).once.toStaffed⟩⟩
open scoped ENNReal
open Arch CommitAndProve.Architecture CommitAndProve.Architecture.FromKeyed
variable {copies}
/-- **Several specs on one commitment to the model**, for every generator and sharing: as Arch.Steps.isArgument_forSharedCommitments, with its limits (only the games on digests extract the key's own safeguard). -/
theorem isArgument_forSharedCommitments {seatings kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings inOrder kept) (placings bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Shared.relation pp).showing (bit pp)) (kept pp)) :
    let X := forSharedCommitments provider (G.plannerAll sharing copies) placings bit; let Admits := G.AcceptsAll sharing copies; let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1
    X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp room => stated ((pp.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kit room.1).par.text told) ∧
      ∀ spec par, Admits spec par → Shared.HoldsAsTheSpec bit (X.derive spec par) := by
  rw [(acceptsAll_eq G copies sharing).1]; exact Steps.isArgument_forSharedCommitments provider _ placings bit even
/-- **Security alone, at larger errors, with specs, parameters and secrets picked after queries**, where the indexer makes the separators. The tie to the spec isn't restated. -/
theorem isArgument_pickedForSharedCommitments {seatings kept} (tries : KL.Picked.Shared.Tries copies inOrder seatings kept) (placings bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Shared.relation pp).showing (bit pp)) (kept pp)) : let ε a b := KL.Picked.Kits.kitsError (5472 + 4608) (a + b); let named := Arch.Picked.Shared.named tries placings
    (hashedByKey (Arch.Picked.Shared.scheme tries (G.plannerAll sharing copies) KL.Picked.Shared.resealer placings bit) (·.par.turns) (fun pp d => (named pp d).extractor) fun pp d => (named pp d).simulator).IsSecure (G.AcceptsAll sharing copies) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 := by
  rw [(acceptsAll_eq G copies sharing).2]; exact Arch.Picked.Shared.isArgument tries _ (by decide) _ placings bit even
end Generator
end
end KL.Derive
