-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRoomsRuns.lean: the rule on commit keys and the games over runs, for the schemes with a key for each room and for any keys.
Limits. Those of KL/ArchRunsScheme: the files are apart, and that a planner is split is a premise. Parts share only with the same part of another run. All runs of a game are of one scheme. -/
import KL.ArchRunsScheme
import KL.ArchRoomsKey
import KL.ArchRoomsMet
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open CommitAndProve.Architecture (Budget)
open CommitAndProve.Preprocessing (RoomKeys Relation)
open Keyed.Once (Base Plays)
namespace Proof
/-- The commit keys of an argument that plays a base. -/
theorem keys_of {B : Base} {Key Asked Shown : Type} {A : CommitAndProve.Preprocessing.Argument 256 Key B.Weights B.Safeguard Asked} {L E} {R : Relation Key B.Weights B.Safeguard Asked Shown} (P : Plays B A L E R) (count : Budget Unit (Option Unit)) (part : Part) (f) :
    let X := CommitAndProve.Architecture.FromKeyed.argument A (fun _ => ()) count; let made := (P.keys (B.make.evaluate (endRule.on f))).1
    {ck | ∃ keys, some keys ∈ (X.index.run f).support ∧ keys.1 part = ck} = {CommitAndProve.Architecture.FromKeyed.both made.1 made.2 part} := by
  intro X made
  have a : A.index.run f = .pure (some (P.keys (B.make.evaluate (endRule.on f)))) := by rw [P.index, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl
  exact keys_eq ⟨CommitAndProve.Architecture.FromKeyed.keys A (fun _ => ()) _, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) a).trans (PMF.pure_bind ..)), rfl⟩
theorem same_of {S S' : CommitAndProve.Architecture.Side 256} {key key' part} (a : S = sideBy key part) (b : S' = sideBy key' part) (e : key = key') : S.Same S' := by subst a b e; exact ⟨rfl, one _ _⟩
end Proof
variable [Lifetime]
namespace OfRooms.Proof
open Keyed.Rooms (PublicParameters)
open Keyed.Indexed.Rooms (Tagged place modes)
open Arch.Proof
section
variable {pp : PublicParameters} (passes : Passes pp)
abbrev outer : Paths.Outer (Indexed.paired (modes passes.rooms) (place _)) := passes.rooms.outer
abbrev index := Indexed.Rooms.index passes.rooms fun name : pp.Key => name.1.1
def base : Base := let R := passes.rooms; let first := R.setup 0
  .ahead (outer passes) (pp.room 0).safeguardPart rfl (fun m => (pp.room m.1).WellFormed) pp.key (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) R.extractor R.safeguardExtractor
    (fun m w => (R.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (R.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (Keyed.Once.Rooms.Proof.honest passes.formed) (index passes)
abbrev Provider : Type 1 := Stamps → Keyed.Provider (Tagged passes.rooms) pp.Weights pp.Safeguard (modes passes.rooms).model.Randomness (pp.room 0).safeguardPart.Randomness
variable {passes} (provider : Provider passes) {Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop} (placing : Placing (fun mode : pp.Mode => mode.1) (Takes pp))
abbrev below := Keyed.Once.ahead (outer passes) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) provider pp.key (index passes)
abbrev roomKeys : RoomKeys (below provider).argument (·.1.1) := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (Rooms.home passes.toPasses ·, 0) pp.key (.refl _) (.refl _)
abbrev moves := placing.moves fun ρ => (pp.room ρ).allows
abbrev argument := (moves placing).argument (roomKeys provider)
abbrev linking := (moves placing).linking (roomKeys provider) (below provider).linking
abbrev extractor := (moves placing).extractor (roomKeys provider) ((below provider).extractor (Indexed.extractor (outer passes).inner (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) _ pp.key (index passes) passes.rooms.extractor passes.rooms.safeguardExtractor))
def plays : Plays (base passes) (argument provider placing) (linking provider placing) (extractor provider placing) (Rooms.relation Takes pp) :=
  (Plays.ahead (R := pp.relation) (outer passes) _ rfl _ pp.key _ _ _ _ _ (Keyed.Once.Rooms.Proof.honest passes.formed) provider (fun _ _ _ _ k => ⟨⟨passes.toAreRooms, k.1⟩, fun b m => ⟨passes.toAreRooms, k.2 b m⟩⟩) (index passes)
    fun h name => (Indexed.Rooms.Proof.honest passes.formed.1 (fun name : pp.Key => name.1.1) h name name.1.2).taken).moved (moves placing) (roomKeys provider)
    (aheadOfFiles fun _ _ => inRooms passes.rooms _ _ (by rfl)) fun _ _ _ _ a b => holds_iff.2 ⟨a, b⟩
abbrev named (S : (linking provider placing).Simulator Unit) : CommitAndProve.Preprocessing.Named 256 pp.Room pp.Weights pp.Safeguard Request Unit := ⟨argument provider placing, linking provider placing, extractor provider placing, S⟩
theorem side (S count) (part : Part) : Glue.sideOfNamed (named provider placing S) count part = sideBy (commitFiles (pp.room 0) part) part := by
  have k f := keys_of (plays provider placing) count part f
  have e (h) : ((base passes).make.evaluate h).2 = (passes.rooms.setup 0).outer.make.evaluate h := congrArg Prod.snd (Keyed.Once.Proof.both_eq ..)
  cases part
  · exact sideAt_eq (passes.rooms.setup 0) none fun f => (k f).trans (congrArg (fun x => {((), ((outer passes).keys x).1)}) (e _))
  · exact sideAt_eq (passes.rooms.setup 0) (some _) fun f => (k f).trans (congrArg (fun x => {((), ((outer passes).keys x).2)}) (e _))
end
variable {I : Type} {pp : I → PublicParameters} {passes : ∀ i, Passes (pp i)} (apart : Apart passes) (provider : ∀ i, Provider (passes i)) {Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop}
  (placing : ∀ i, Placing (fun mode : (pp i).Mode => mode.1) (Takes (pp i))) (count : I → Budget Unit (Option Unit)) {Shares : (Σ _ : I, Part) → (Σ _ : I, Part) → Prop}
  (equiv : Equivalence Shares) (shares : ∀ a b, Shares a b → a.2 = b.2 ∧ commitFiles ((pp a.1).room 0) a.2 = commitFiles ((pp b.1).room 0) b.2)
include apart equiv shares
theorem isSound {N : ∀ i, CommitAndProve.Preprocessing.Named 256 _ (pp i).Weights (pp i).Safeguard Request Unit} {S : ∀ i, (linking (provider i) (placing i)).Simulator Unit} (same : ∀ i, N i = named (provider i) (placing i) (S i)) : let R i := Rooms.relation Takes (pp i)
    (∃ name : ∀ i, (N i).argument.Commitment → Commitment, ∀ i, name i ≍ Glue.digest) ∧ ∀ name : ∀ i, (N i).argument.Commitment → Commitment, (∀ i, name i ≍ Glue.digest) →
      (plainFamily (N · |>.argument) (N · |>.extractor) R count name Shares).IsSound roomsError roomsError ∧ (linkedFamily (N · |>.argument) (N · |>.linking) (N · |>.extractor) R count name Shares).IsSound roomsError roomsError := by
  have formed i : (passes i).rooms.FormedOnce := (passes i).formed
  have few i := makingRooms_few (rooms := fun i => (passes i).rooms) (fun i (name : (pp i).Key) => name.1.1) formed i
  refine Glue.named_isSound (B := fun i => base (passes i)) (N := fun i => named (provider i) (placing i) (S i)) (fun i => plays (provider i) (placing i)) (fun _ => HEq.refl Glue.digest)
    (acrossRooms (rooms := fun i => (passes i).rooms) (fun i (name : (pp i).Key) => name.1.1) formed apart.kin) (opensAcrossBy (f := fun i => (passes i).rooms.setup 0) (a := 34) (few · |>.1) (few · |>.2)) count equiv ?_ same
  rintro ⟨i, part⟩ ⟨j, _⟩ k; obtain ⟨⟨⟩, e⟩ := shares _ _ k
  exact same_of (side (provider i) (placing i) (S i) _ part) (side (provider j) (placing j) (S j) _ part) e
end OfRooms.Proof
namespace OfRooms
open Keyed.Rooms (PublicParameters Planner)
open Keyed.OneSetup (Spec Par)
open CommitAndProve.Architecture
variable (planner : Planner)
section
variable (rule : Keyed.Rooms.Rule) (placings : Rooms.Placings Rooms.alone)
/-- **A key for each length.** Under a split planner the rule holds, and runs on admitted inputs whose files are apart bind and are sound over one commitment. Under any planner they are so where the commit files are equal. -/
theorem overRuns : let X := forRooms planner rule placings; let Admits spec par := Passes (X.derive spec par); let files (pp : PublicParameters) := commitFiles (pp.room 0)
    (∀ {B : Type} {block : Spec → Par → Part → B}, Split planner block → (∀ spec par part spec' par' part', block spec par part = block spec' par' part' → part = part') →
      OneCommitKey X.derive X.argument X.extractor Admits block ∧ ∀ {I : Type} (inputs : I → Spec × Par) (passes : ∀ i, Passes (X.derived inputs i)), Apart passes → SoundOverRuns X inputs (X.SameBlock inputs block) roomsError) ∧
    ∀ {I : Type} (inputs : I → Spec × Par) (passes : ∀ i, Passes (X.derived inputs i)), Apart passes →
      SoundOverRuns X inputs (fun a b => a.2 = b.2 ∧ files (X.derived inputs a.1) a.2 = files (X.derived inputs b.1) b.2) roomsError := by
  intro X Admits files
  have same pp (passes : Passes pp) : Rooms.named rule placings pp = Proof.named (passes := passes) (Keyed.Once.Rooms.serving passes.toPasses (rule pp passes.toPasses)) (placings pp passes.toPasses) _ := dif_pos passes
  have games {I : Type} (inputs : I → Spec × Par) (passes : ∀ i, Passes (X.derived inputs i)) (apart : Apart passes) {Shares} (equiv) (shares) :=
    Proof.isSound (Shares := Shares) apart _ _ (fun i => let pp := X.derived inputs i; FromKeyed.counts (fun _ => pp.par.requests) (fun _ => pp.par.links) Lifetime.turns) equiv shares fun i => same _ (passes i)
  refine ⟨fun {B block} split told => ⟨fun spec par spec' par' a b part part' e => ?_, fun inputs passes apart => games inputs passes apart (Shares := X.SameBlock inputs block) ⟨fun _ => rfl, .symm, .trans⟩ fun a b e => ⟨told _ _ _ _ _ _ e, split.files (passes _) (passes _) e⟩⟩,
    fun inputs passes apart => games inputs passes apart ⟨fun _ => ⟨rfl, rfl⟩, fun k => ⟨k.1.symm, k.2.symm⟩, fun a b => ⟨a.1.trans b.1, a.2.trans b.2⟩⟩ fun _ _ => id⟩
  obtain rfl := told _ _ _ _ _ _ e
  exact Arch.Proof.same_of ((congrArg (Glue.sideOfNamed · _ part) (same _ a)).trans (Proof.side ..)) ((congrArg (Glue.sideOfNamed · _ part) (same _ b)).trans (Proof.side ..)) (split.files a b e)
end
end OfRooms
namespace OfKeys.Proof
open Keyed.Any (PublicParameters)
open Keyed.Late.Any (Tagged place modes)
open Arch.Proof
section
variable {pp : PublicParameters} (passes : Passes pp)
abbrev outer : Paths.Outer (Indexed.paired (modes passes.keys) (place _)) := passes.keys.outer
def base : Base := let R := passes.keys; let first := R.setup R.base
  .late (outer passes) (pp.publicFiles pp.base).safeguardPart rfl (fun m => (pp.publicFiles m.1).WellFormed) pp.key (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) R.extractor R.safeguardExtractor
    (fun m w => (R.setup m.1).ValidOutput (w.at m.1)) (fun m w s => (R.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (Keyed.Once.Any.Proof.honest passes.formed)
abbrev Provider : Type 1 := Stamps → Keyed.Provider (Tagged passes.keys) pp.Weights pp.Safeguard (modes passes.keys).model.Randomness (pp.publicFiles pp.base).safeguardPart.Randomness
variable {passes} (provider : Provider passes) {Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop} (placing : Placing (fun mode : pp.Mode => mode.1) (Takes pp))
abbrev below := Keyed.Once.late (outer passes) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) provider pp.key
abbrev roomKeys : RoomKeys (below provider).argument (·.1.1) := ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => pp.key name, fun name _ => pp.key name⟩
abbrev moves := placing.moves fun ρ => (pp.publicFiles ρ).allows
abbrev argument := (moves placing).argument (roomKeys provider)
abbrev linking := (moves placing).linking (roomKeys provider) (below provider).linking
abbrev extractor := (moves placing).extractor (roomKeys provider) ((below provider).extractor (Late.extractor (outer passes).inner (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) _ pp.key passes.keys.extractor passes.keys.safeguardExtractor))
def plays : Plays (base passes) (argument provider placing) (linking provider placing) (extractor provider placing) (Any.relation Takes pp) :=
  (Plays.late (R := pp.relation) (outer passes) _ rfl _ pp.key _ _ _ _ _ (Keyed.Once.Any.Proof.honest passes.formed) provider fun _ _ _ _ k => ⟨⟨passes.toAreKeys, k.1⟩, fun b m => ⟨passes.toAreKeys, k.2 b m⟩⟩).moved
    (moves placing) (roomKeys provider) late fun _ _ _ _ a b => holds_iff.2 ⟨a, b⟩
abbrev named (S : (linking provider placing).Simulator Unit) : CommitAndProve.Preprocessing.Named 256 pp.Name pp.Weights pp.Safeguard Request Unit := ⟨argument provider placing, linking provider placing, extractor provider placing, S⟩
theorem side (S count) (part : Part) : Glue.sideOfNamed (named provider placing S) count part = sideBy (commitFiles (pp.publicFiles pp.base) part) part := by
  have k f := keys_of (plays provider placing) count part f
  cases part; exacts [sideAt_eq (passes.keys.setup pp.base) none k, sideAt_eq (passes.keys.setup pp.base) (some _) k]
end
variable {I : Type} {pp : I → PublicParameters} {passes : ∀ i, Passes (pp i)} (apart : Apart passes) (provider : ∀ i, Provider (passes i)) {Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop}
  (placing : ∀ i, Placing (fun mode : (pp i).Mode => mode.1) (Takes (pp i))) (count : I → Budget Unit (Option Unit)) {Shares : (Σ _ : I, Part) → (Σ _ : I, Part) → Prop}
  (equiv : Equivalence Shares) (shares : ∀ a b, Shares a b → a.2 = b.2 ∧ commitFiles ((pp a.1).publicFiles (pp a.1).base) a.2 = commitFiles ((pp b.1).publicFiles (pp b.1).base) b.2)
include apart equiv shares
theorem isSound {N : ∀ i, CommitAndProve.Preprocessing.Named 256 _ (pp i).Weights (pp i).Safeguard Request Unit} {S : ∀ i, (linking (provider i) (placing i)).Simulator Unit} (same : ∀ i, N i = named (provider i) (placing i) (S i)) : let R i := Any.relation Takes (pp i)
    (∃ name : ∀ i, (N i).argument.Commitment → Commitment, ∀ i, name i ≍ Glue.digest) ∧ ∀ name : ∀ i, (N i).argument.Commitment → Commitment, (∀ i, name i ≍ Glue.digest) →
      (plainFamily (N · |>.argument) (N · |>.extractor) R count name Shares).IsSound keysError keysError ∧ (linkedFamily (N · |>.argument) (N · |>.linking) (N · |>.extractor) R count name Shares).IsSound keysError keysError := by
  have formed i : (passes i).keys.FormedOnce := (passes i).formed
  have few i := makingKeys_few (keys := fun i => (passes i).keys) formed i
  refine Glue.named_isSound (B := fun i => base (passes i)) (N := fun i => named (provider i) (placing i) (S i)) (fun i => plays (provider i) (placing i)) (fun _ => HEq.refl Glue.digest)
    (acrossKeys (keys := fun i => (passes i).keys) formed apart.kin) (opensAcrossBy (f := fun i => (passes i).keys.setup (pp i).base) (a := 2) (few · |>.1) (few · |>.2)) count equiv ?_ same
  rintro ⟨i, part⟩ ⟨j, _⟩ k; obtain ⟨⟨⟩, e⟩ := shares _ _ k
  exact same_of (side (provider i) (placing i) (S i) _ part) (side (provider j) (placing j) (S j) _ part) e
end OfKeys.Proof
namespace OfKeys
open Keyed.Any (PublicParameters Planner Spec Par)
open CommitAndProve.Architecture
omit [Lifetime] in
/-- What a commit key may read: the block of number 0. All keys of a run have its commit files. -/
def block (fields : List String) (spec : Spec) (par : Par) := Arch.block fields (spec 0) (par.at 0)
omit [Lifetime] in
theorem block_part {fields spec par part spec' par' part'} (same : block fields spec par part = block fields spec' par' part') : part = part' := Arch.block_part same
variable (planner : Planner)
section
variable (rule : Keyed.Any.Rule) (placings : Any.Placings Any.alone)
/-- **Any number of keys in each run**, whose seals come with the proofs. -/
theorem overRuns : let X := forAnyKeys planner rule placings; let Admits spec par := Passes (X.derive spec par); let files (pp : PublicParameters) := commitFiles (pp.publicFiles pp.base)
    (∀ {B : Type} {block : Spec → Par → Part → B}, Split planner block → (∀ spec par part spec' par' part', block spec par part = block spec' par' part' → part = part') →
      OneCommitKey X.derive X.argument X.extractor Admits block ∧ ∀ {I : Type} (inputs : I → Spec × Par) (passes : ∀ i, Passes (X.derived inputs i)), Apart passes → SoundOverRuns X inputs (X.SameBlock inputs block) keysError) ∧
    ∀ {I : Type} (inputs : I → Spec × Par) (passes : ∀ i, Passes (X.derived inputs i)), Apart passes →
      SoundOverRuns X inputs (fun a b => a.2 = b.2 ∧ files (X.derived inputs a.1) a.2 = files (X.derived inputs b.1) b.2) keysError := by
  intro X Admits files
  have same pp (passes : Passes pp) : Any.named rule placings pp = Proof.named (passes := passes) (Keyed.Once.Any.serving passes.toPasses (rule pp passes.toPasses)) (placings pp passes.toPasses) _ := dif_pos passes
  have games {I : Type} (inputs : I → Spec × Par) (passes : ∀ i, Passes (X.derived inputs i)) (apart : Apart passes) {Shares} (equiv) (shares) :=
    Proof.isSound (Shares := Shares) apart _ _ (fun i => let pp := X.derived inputs i; FromKeyed.counts (fun _ => pp.par.requests) (fun _ => pp.par.links) Lifetime.turns) equiv shares fun i => same _ (passes i)
  refine ⟨fun {B block} split told => ⟨fun spec par spec' par' a b part part' e => ?_, fun inputs passes apart => games inputs passes apart (Shares := X.SameBlock inputs block) ⟨fun _ => rfl, .symm, .trans⟩ fun a b e => ⟨told _ _ _ _ _ _ e, split.files (passes _) (passes _) e⟩⟩,
    fun inputs passes apart => games inputs passes apart ⟨fun _ => ⟨rfl, rfl⟩, fun k => ⟨k.1.symm, k.2.symm⟩, fun a b => ⟨a.1.trans b.1, a.2.trans b.2⟩⟩ fun _ _ => id⟩
  obtain rfl := told _ _ _ _ _ _ e
  exact Arch.Proof.same_of ((congrArg (Glue.sideOfNamed · _ part) (same _ a)).trans (Proof.side ..)) ((congrArg (Glue.sideOfNamed · _ part) (same _ b)).trans (Proof.side ..)) (split.files a b e)
end
end OfKeys
end KL.Arch
