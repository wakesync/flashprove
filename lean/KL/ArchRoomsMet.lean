-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRoomsMet.lean: split planners and families of inputs for rooms and for any keys, and what the programs' yeses give of them. After KL/ArchKeyMet.
Limits. klr copy and klr beside compare the lines that they are given; klr keys: KL/DeriveRun. No run on real files was made. -/
import KL.ArchKeyMet
import KL.OnceSchemeKeys
import KL.OnceSchemeEmpty
noncomputable section
namespace KL.Arch
open KL.Klv KL.Main KL.Hash KL.Final KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
open KL.Bridge hiding Setup
open Quick.Run (L)
open Keyed.OneSetup (Pinned)
/-- What is asked of the files of all keys of all runs together. -/
structure FilesApart {J : Type} (setup : J → Setup) (pinned : J → Pinned) : Prop where
  unlisted : ∀ j, (setup j).Unlisted
  /-- On each side all commit programs have an index, or none has. -/
  indexed : ∀ i j guard, (setup i).kernel.hasIndex guard = (setup j).kernel.hasIndex guard
  noCollision : Set.InjOn hexDigest {x | ∃ j, x ∈ Tie.digested (pinned j).texts (setup j).schedules (setup j).layout ∨ x ∈ (setup j).onceDigested}
namespace FilesApart
variable {J : Type} {setup : J → Setup} {pinned : J → Pinned} (apart : FilesApart setup pinned) (read : ∀ j, let own := pinned j; (setup j).Read own.pin own.texts (some own.statement) own.tokens)
include apart read
theorem kin (formed : ∀ j, (setup j).FormedOnce) : Final.Once.Proof.Kin setup := Proof.kin read (fun j => ⟨formed j, apart.unlisted j⟩) apart.indexed apart.noCollision
variable (i j : J)
/-- Equal first bytes and frame give equal commit files of the model, if both statements fix no part of the weights, or with one ending and the same fixed parts. -/
theorem modelFiles_ofBytes (bound : (setup i).schedules.model.bound = (setup j).schedules.model.bound) (frame : (setup i).schedules.model.frame = (setup j).schedules.model.frame)
    (marks : let rest i := let files := setup i; (copyOf files.schedules files.layout (files.further.map (·.1))).2
      (∀ branch, (setup i).Unfixed branch ∧ (setup j).Unfixed branch) ∨ rest i = rest j) : commitFiles (setup i) none = commitFiles (setup j) none := by
  have half := Proof.oneHalf (read i) (read j) apart.noCollision (fun _ u => ⟨i, .inl u⟩) (fun _ u => ⟨j, .inl u⟩) false bound frame
  have same := Proof.oneReading (a := setup i) (b := setup j) apart.noCollision (fun _ u => ⟨i, .inl u⟩) (fun _ u => ⟨j, .inl u⟩) frame
  exact Proof.key_ext false half nofun ⟨fun _ => funext fun w => propext ⟨Proof.format same (marks.imp_left fun k b => (k b).2) w, Proof.format same.symm (marks.imp (fun k b => (k b).1) .symm) w⟩, nofun⟩
variable {plans first line plans' first' line'} (lined : (setup i).Lined plans first line) (lined' : (setup j).Lined plans' first' line')
include lined lined'
/-- Lines with the marks that klr copy compares. -/
theorem modelFiles (same : line.copy = line'.copy ∧ line.model.form = line'.model.form) : commitFiles (setup i) none = commitFiles (setup j) none := by
  have u := (Proof.line lined).1; have v := (Proof.line lined').1
  have copy := u.1.symm.trans (same.1.trans v.1)
  exact apart.modelFiles_ofBytes read i j (congrArg (·.1) copy) (u.2.symm.trans ((congrArg (·.1.2.2.2) same.2).trans v.2)) (.inr (congrArg (·.2) copy))
/-- Lines with the same digest of the block's side, which klr beside compares on a shared commitment. -/
theorem blockFiles (same : line.second.isSome ∧ line.second = line'.second)
    (noCollision : let bytes i := let files := setup i; write (second files.schedules files.layout (files.further.map (·.1))); L (blake false (bytes i)) = L (blake false (bytes j)) → bytes i = bytes j) (b b') :
    commitFiles (setup i) (some b) = commitFiles (setup j) (some b') := by
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 same.1; have e' := same.2.symm.trans e
  have u := ((Proof.line lined).2.2.1.resolve_left (by simp [e])).symm.trans e; have v := ((Proof.line lined').2.2.1.resolve_left (by simp [e'])).symm.trans e'
  obtain ⟨g, x, s⟩ := Final.Proof.shaped_eq (a := setup i) (b := setup j) (Proof.oneGround u v noCollision)
  exact Proof.key_ext true (Proof.oneHalf (read i) (read j) apart.noCollision (fun _ u => ⟨i, .inl u⟩) (fun _ u => ⟨j, .inl u⟩) true (congrArg Half.bound g) (congrArg Half.frame g)) (fun _ => (congrArg Index.spare x :)) ⟨nofun, fun _ => s⟩
end FilesApart
namespace Proof
theorem hasIndex_alike {a b : PublicFiles} (k : a.toFiles.Alike b.toFiles) (g) : a.kernel.hasIndex g = b.kernel.hasIndex g := by
  have one (s : PublicFiles) : s.kernel.hasIndex g = (bif g then s.schedules.guard else s.schedules.model).part.near.isSome := by obtain ⟨_, _, _ | _⟩ := s <;> cases g <;> rfl
  rw [one, one]; cases g; exacts [congrArg (·.part.near.isSome) k.programs.1, congrArg (·.part.near.isSome) k.programs.2.1]
theorem hasIndex_lined {a b : PublicFiles} {plans first x plans' first' y} (u : a.Lined plans first x) (v : b.Lined plans' first' y) (yes : indexedAlike [x, y]) (g) : a.kernel.hasIndex g = b.kernel.hasIndex g := by
  have k := of_decide_eq_true yes _ (.head _) _ (.tail _ (.head _)); have u := (line u).2.2.2; have v := (line v).2.2.2
  cases g; exacts [u.1.symm.trans (k.1.trans v.1), u.2.symm.trans (k.2.trans v.2)]
/-- A planner for listed inputs, which refuses all others. -/
theorem split_of {I Spec Par Planned B : Type} [Nonempty I] {Passes : Planned → Spec → Par → Prop} (files : Planned → Part → CommitKey) {block : Spec → Par → Part → B} {spec : I → Spec} {par : I → Par} (planned : I → Planned)
    (own : Function.Injective fun i => (spec i, par i)) (same : ∀ i j part part', block (spec i) (par i) part = block (spec j) (par j) part' → files (planned i) part = files (planned j) part') (bad : Planned) (refused : ∀ s p, ¬Passes bad s p) :
    ∃ planner : Spec → Par → Planned, (∃ own : B → CommitKey, ∀ s p, Passes (planner s p) s p → ∀ part, files (planner s p) part = own (block s p part)) ∧ ∀ i, planner (spec i) (par i) = planned i := by
  classical
  let planner s p := if listed : ∃ i, (spec i, par i) = (s, p) then planned listed.choose else bad
  have at' i : planner (spec i) (par i) = planned i := have e : ∃ j, (spec j, par j) = (spec i, par i) := ⟨i, rfl⟩; (dif_pos e).trans (congrArg planned (own e.choose_spec))
  refine ⟨planner, ⟨fun b => if some : ∃ x : I × Part, block (spec x.1) (par x.1) x.2 = b then files (planned some.choose.1) some.choose.2 else files bad none, fun s p passes part => ?_⟩, at'⟩
  by_cases listed : ∃ i, (spec i, par i) = (s, p)
  · obtain ⟨i, ⟨⟩⟩ := listed
    have e : ∃ x : I × Part, block (spec x.1) (par x.1) x.2 = block (spec i) (par i) part := ⟨(i, part), rfl⟩
    rw [at' i]; dsimp only; rw [dif_pos e]; exact (same _ _ _ _ e.choose_spec).symm
  exact absurd ((dif_neg listed : planner s p = bad) ▸ passes) (refused s p)
end Proof
variable [Lifetime] {I B : Type}

/-! ## Rooms -/

namespace OfRooms
open Keyed.Rooms (PublicParameters Planner)
open Keyed.OneSetup (Spec Par)
abbrev Passes (pp : PublicParameters) : Prop := Keyed.Once.Rooms.Passes pp
/-- **A split planner**: where its files pass, those of each commit program follow from what block names. All rooms have those of room 0 (Rooms.oneKey). -/
def Split (planner : Planner) (block : Spec → Par → Part → B) : Prop := ∃ own : B → CommitKey, ∀ spec par, Passes (planner.derive spec par) → ∀ part, commitFiles ((planner.derive spec par).room 0) part = own (block spec par part)
theorem Split.files {planner : Planner} {block : Spec → Par → Part → B} (split : Split planner block) {spec par spec' par'} (passes : Passes (planner.derive spec par)) (passes' : Passes (planner.derive spec' par')) {part part'}
    (same : block spec par part = block spec' par' part') : commitFiles ((planner.derive spec par).room 0) part = commitFiles ((planner.derive spec' par').room 0) part' :=
  let ⟨_, k⟩ := split; (k _ _ passes part).trans ((congrArg _ same).trans (k _ _ passes' part').symm)
variable {pp : I → PublicParameters}
/-- All rooms of all runs. -/
abbrev Apart (passes : ∀ i, Passes (pp i)) : Prop := FilesApart (fun j : Σ i, (pp i).Room => (passes j.1).rooms.setup j.2) fun j => (pp j.1).pinned j.2
theorem Apart.kin {passes : ∀ i, Passes (pp i)} (apart : Apart passes) : Final.Once.Proof.Kin fun j : Σ i, (pp i).Room => (passes j.1).rooms.setup j.2 :=
  FilesApart.kin apart (fun j => ((passes j.1).stated j.2).read) fun j => ((passes j.1).formed.2 j.2).1
/-- **A split planner serves these inputs** if each has a spec and parameters of its own and equal blocks have equal commit files. It refuses all other inputs. -/
theorem split_ofFiles [Nonempty I] {block : Spec → Par → Part → B} (own : Function.Injective fun i => ((pp i).spec, (pp i).par))
    (same : ∀ i j part part', block (pp i).spec (pp i).par part = block (pp j).spec (pp j).par part' → commitFiles ((pp i).room 0) part = commitFiles ((pp j).room 0) part') :
    ∃ planner : Planner, Split planner block ∧ ∀ i, planner.derive (pp i).spec (pp i).par = pp i := by
  let any := (pp (Classical.arbitrary I)).toPlanned
  obtain ⟨planner, a, b⟩ := Proof.split_of (Passes := fun x s p => Passes ⟨x, s, p⟩) (fun x => commitFiles ⟨x.files 0, x.further 0, x.kinds (0 : Fin (x.last + 1))⟩) (fun i => (pp i).toPlanned) own same
    { any with pinned room := { any.pinned room with pin := (pinOf (any.pinned room).texts).push 0 } } fun s p passes =>
      absurd (congrArg ByteArray.size (Quick.Run.L_inj (passes.stated 0).read.pinned)) (by rw [ByteArray.size_push]; dsimp only; omega)
  exact ⟨planner, a, fun i => congrArg (⟨·, _, _⟩ : _ → PublicParameters) (b i)⟩
/-- The yeses to one input: klv keep with a spec and klv seal on each room, klr room on each and klr roster on all. -/
structure Yeses where
  kinds : ℕ → Bool
  rooms : Final.Rooms kinds
  pinned : rooms.Room → Pinned
  spec : Dsl.Files
  parameters : String
  tied : ∀ i, let own := pinned i; (rooms.setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement spec parameters).isSome
  build : rooms.Room → String
  sealed : ∀ i, (rooms.setup i).SealedAllAs (build i)
  plans : rooms.Room → Option Scrolls
  first : rooms.Room → Bool
  lines : rooms.Room → Klp.Rooms.Line
  lined : ∀ i, let files := rooms.files i; let own := pinned i; Klp.Rooms.room files.certificates files.oneTimeNames files.batchNames (plans i) (first i) (some own.statement) own.tokens own.pin own.texts = some (lines i)
  roster : Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines)
/-- **Not empty.** Behind these yeses to any number of inputs, with klr's comparison of their first lines and short of a collision, all pass and are apart, for all numbers within the printed ones.
First lines with the marks of klr copy give runs that share the model's commitment. Right and wrong requests: notEmpty_forRooms. -/
theorem notEmpty (yes : I → Yeses) (indexed : ∀ i j, indexedAlike [(yes i).lines 0, (yes j).lines 0])
    (noCollision : Set.InjOn hexDigest {x | ∃ j : Σ i, (yes i).rooms.Room, let s := (yes j.1).rooms.setup j.2; x ∈ Tie.digested ((yes j.1).pinned j.2).texts s.schedules s.layout ∨ x ∈ s.onceDigested}) :
    ∃ checked : ∀ i, (yes i).rooms.Room → Scrolls, (∀ i, let y := yes i; (∀ room, (y.plans room).map Klp.Rooms.wide = some (checked i room)) ∧ (2 ^ 13 ≤ (y.lines 0).serves ∧ 1 ≤ (y.lines 0).links) ∧ Nonempty y.rooms.Weights ∧ Nonempty y.rooms.Safeguard) ∧
      ∀ requests links : I → ℕ, (∀ i, 1 ≤ requests i ∧ requests i ≤ min ((yes i).lines 0).serves Lifetime.turns ∧ links i ≤ min ((yes i).lines 0).links (2 ^ 15)) →
        let pp i : PublicParameters := let y := yes i; ⟨⟨y.rooms.last, y.kinds, y.pinned, y.rooms.files, y.rooms.further, checked i, y.first⟩, y.spec, y.parameters, requests i, links i⟩
        ∃ passes : ∀ i, Passes (pp i), Apart passes ∧ ∀ i j, ((yes i).lines 0).copy = ((yes j).lines 0).copy ∧ ((yes i).lines 0).model.form = ((yes j).lines 0).model.form → commitFiles ((pp i).room 0) none = commitFiles ((pp j).room 0) none := by
  have lined i room : ((yes i).rooms.setup room).Lined ((yes i).plans room) ((yes i).first room) ((yes i).lines room) := ⟨_, _, _, _, ((yes i).tied room).1, (yes i).lined room⟩
  have apart : FilesApart (fun j : Σ i, (yes i).rooms.Room => (yes j.1).rooms.setup j.2) fun j => (yes j.1).pinned j.2 := ⟨fun j => ((yes j.1).sealed j.2).formed.2.1, fun a b g =>
    (Proof.hasIndex_alike ((yes a.1).rooms.alike a.2) g).trans ((Proof.hasIndex_lined (lined a.1 0) (lined b.1 0) (indexed ..) g).trans (Proof.hasIndex_alike ((yes b.1).rooms.alike b.2) g).symm), noCollision⟩
  choose checked a b c d using fun i => Keyed.Once.Rooms.notEmpty.2 (yes i).rooms (yes i).pinned (yes i).spec (yes i).parameters (yes i).tied (yes i).sealed
    (fun r r' => Tie.index_apart noCollision (fun _ u => ⟨⟨i, r⟩, .inl u⟩) fun _ u => ⟨⟨i, r'⟩, .inl u⟩) (yes i).lined (yes i).roster
  exact ⟨checked, fun i => ⟨a i, b i, c i⟩, fun requests links few => ⟨fun i => (d i _ _ (few i).1 (few i).2.1 (few i).2.2).1, apart,
    fun i j same => apart.modelFiles (fun j => ((yes j.1).tied j.2).1) ⟨i, 0⟩ ⟨j, 0⟩ (lined i 0) (lined j 0) same⟩⟩
end OfRooms

/-! ## Any keys -/

namespace OfKeys
open Keyed.Any (PublicParameters Planner Spec Par)
abbrev Passes (pp : PublicParameters) : Prop := Keyed.Once.Any.Passes pp
/-- **A split planner.** All keys have the commit files of number 0. -/
def Split (planner : Planner) (block : Spec → Par → Part → B) : Prop :=
  ∃ own : B → CommitKey, ∀ spec par, let pp := planner.derive spec par; Passes pp → ∀ part, commitFiles (pp.publicFiles pp.base) part = own (block spec par part)
theorem Split.files {planner : Planner} {block : Spec → Par → Part → B} (split : Split planner block) {spec par spec' par'} (passes : Passes (planner.derive spec par)) (passes' : Passes (planner.derive spec' par')) {part part'}
    (same : block spec par part = block spec' par' part') : let files (pp : PublicParameters) := commitFiles (pp.publicFiles pp.base); files (planner.derive spec par) part = files (planner.derive spec' par') part' :=
  let ⟨_, k⟩ := split; (k _ _ passes part).trans ((congrArg _ same).trans (k _ _ passes' part').symm)
variable {pp : I → PublicParameters}
abbrev Apart (passes : ∀ i, Passes (pp i)) : Prop := FilesApart (fun j : Σ i, (pp i).Name => (passes j.1).keys.setup j.2) fun j => (pp j.1).pinned j.2
theorem Apart.kin {passes : ∀ i, Passes (pp i)} (apart : Apart passes) : Final.Once.Proof.Kin fun j : Σ i, (pp i).Name => (passes j.1).keys.setup j.2 :=
  FilesApart.kin apart (fun j => ((passes j.1).stated j.2).read) fun j => ((passes j.1).formed.2 j.2).1
/-- **Apart**, behind klv's seal on each key, klr's comparison of the lines of number 0, and short of a collision. That inputs pass: Keyed.Once.Any.notEmpty. -/
theorem Apart.ofYeses (passes : ∀ i, Passes (pp i)) (sealed : ∀ i name, ∃ build, ((passes i).keys.setup name).SealedAllAs build) {plans first line : I → _} (lined : ∀ i, ((pp i).publicFiles (pp i).base).Lined (plans i) (first i) (line i))
    (indexed : ∀ i j, indexedAlike [line i, line j]) (noCollision : Set.InjOn hexDigest {x | ∃ j : Σ i, (pp i).Name, let s := (passes j.1).keys.setup j.2; x ∈ Tie.digested ((pp j.1).pinned j.2).texts s.schedules s.layout ∨ x ∈ s.onceDigested}) : Apart passes :=
  ⟨fun j => (sealed j.1 j.2).choose_spec.formed.2.1, fun a b g => (Proof.hasIndex_alike (b := (pp a.1).publicFiles (pp a.1).base) ((passes a.1).alike a.2) g).trans ((Proof.hasIndex_lined (lined a.1) (lined b.1) (indexed ..) g).trans
    (Proof.hasIndex_alike (b := (pp b.1).publicFiles (pp b.1).base) ((passes b.1).alike b.2) g).symm), noCollision⟩
theorem split_ofFiles [Nonempty I] {block : Spec → Par → Part → B} (own : Function.Injective fun i => ((pp i).spec, (pp i).par))
    (same : ∀ i j part part', block (pp i).spec (pp i).par part = block (pp j).spec (pp j).par part' → commitFiles ((pp i).publicFiles (pp i).base) part = commitFiles ((pp j).publicFiles (pp j).base) part') :
    ∃ planner : Planner, Split planner block ∧ ∀ i, planner.derive (pp i).spec (pp i).par = pp i := by
  let any := (pp (Classical.arbitrary I)).toPlanned
  obtain ⟨planner, a, b⟩ := Proof.split_of (Passes := fun x s p => Passes ⟨x, s, p⟩) (fun x => commitFiles ⟨x.files 0, x.further 0, x.kinds 0⟩) (fun i => (pp i).toPlanned) own same
    { any with pinned n := { any.pinned n with pin := (pinOf (any.pinned n).texts).push 0 } } fun s p passes =>
      absurd (congrArg ByteArray.size (Quick.Run.L_inj (passes.stated ⟨0, .inl rfl⟩).read.pinned)) (by rw [ByteArray.size_push]; dsimp only; omega)
  exact ⟨planner, a, fun i => congrArg (⟨·, _, _⟩ : _ → PublicParameters) (b i)⟩
end OfKeys
end KL.Arch
