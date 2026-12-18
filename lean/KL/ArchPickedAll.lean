-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPickedAll.lean: the single theorem with all picks after queries, where step 2 hashes by the oracle, with one key for each room and score and bits in the request. For one setup, rooms and kits, in the notions of KL/PickedHides and KL/ArchPicked.
The errors and limits are those of KL/PickedSetupTop, PickedRoomsTop and PickedKitsTop; those of KL/ArchRequestTop hold too. -/
import KL.ArchPickedTop
import KL.PickedRoomsTop
import KL.PickedKitsTop
import KL.PickedRootTop
import KL.PickedByKeySound
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {Key M G Rq Sh Room Asked : Type}
def NamedAfter.moved (N : NamedAfter 256 Key M G Rq Sh) (X : Moves Key Rq Room Asked) (P : RoomKeys N.argument X.room) : NamedAfter 256 Room M G Asked Sh :=
  ⟨X.argument P, X.linking P N.linking, X.extractor P N.extractor, fun l => ⟨X.simulator P (N.simulator l).toSimulator, (N.simulator l).renew⟩⟩
theorem Overlay.Through.completeness {K' Rq' Sh' T : Type} {B : Argument 256 Key M G Rq} {O : Overlay B K' Rq'} {X : O.Through} {R : Relation Key M G Rq Sh} {R' : Relation K' M G Rq' Sh'} {budget budget'} {tag : _ → T} {tag'} (C : X.Carries R R' budget budget' tag tag') {α}
    (h : Completeness R B budget α) : Completeness R' O.argument budget' α :=
  ⟨fun m g => (congrArg (Pr · _) (X.withKeys_eq _)).trans_le (h.opens m g), fun m g V Z fair f => (unserved C fair f).trans (h.serves m g (X.watcher V Z) _ (fair_asker (V := V) C fair) f)⟩
variable [Nonempty Asked] {N : NamedAfter 256 Key M G Rq Sh} {X : Moves Key Rq Room Asked} {P : RoomKeys N.argument X.room} {R : Relation Key M G Rq Sh} {R' : Relation Room M G Asked Sh} (faithful : P.Faithful) (C : X.Carries R R')
include faithful C
theorem NamedAfter.Hides.moved {requests links turns n most ε c} (k : N.Hides R requests links turns n most ε c) : (N.moved X P).Hides R' requests links turns n most ε c :=
  let ⟨any⟩ := ‹Nonempty Asked›; have a := Moves.carries faithful C (fun _ => ()) (Moves.tagged_upTo (N := requests)); have b := Moves.linkingCarries (L := N.linking) any faithful C (Moves.tagged_renewing (links := links) (N := requests) (turns := turns))
  ⟨k.1.map _, ⟨Overlay.Through.completeness a k.2.1.1, Overlay.Through.completeness b k.2.1.2⟩, fun l le =>
    ⟨Overlay.Through.hidesAt a (Moves.simulates faithful C _) (k.2.2 l le).1, Overlay.Through.hidesAt b (Moves.linkingSimulates any faithful C _) (k.2.2 l le).2⟩⟩
theorem _root_.KL.Picked.Falls.moved {U V W : Type} {most loud all Ok Bad Other Other'} (k : KL.Picked.Falls (X := U) (Y := V) (Z := W) N R most loud all Ok Bad Other Other') : KL.Picked.Falls (N.moved X P) R' most loud all Ok Bad Other Other' := by
  obtain ⟨any⟩ := ‹Nonempty Asked›
  obtain ⟨Held, step, keysOf, index, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, e, ke⟩, f, kf⟩ := k
  let T := Moves.linkingThrough (X := X) (L := N.linking) any faithful
  refine ⟨Held, step, fun made => (keysOf made).map (X.keys P), (congrArg (OracleAlgorithm.bind · _) index).trans (Proof.bind_assoc ..), pays, name, few, ⟨⟨a, ?_⟩, b, ?_⟩, ⟨⟨c, ?_⟩, e, ?_⟩, fun made cm cm' log x => (T.below x).bind (f made cm cm' log), ?_⟩ <;>
    intro hash ok made m keys n <;> obtain ⟨own, u, rfl⟩ := Option.map_eq_some_iff.1 n
  exacts [ka hash ok made m own u, kb hash ok made m own u, kc hash ok made m own u, ke hash ok made m own u, fun cm cm' log x yes no => by
    have made' : T.Made own.withCommitKeys := ⟨own, faithful hash own (by rw [index, run_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨made, m, (PMF.mem_support_pure_iff ..).2 u.symm⟩), rfl⟩
    have yes := (congrArg (true ∈ PMF.support ·) (T.accepts hash made' cm cm' x)).mp yes
    cases z : T.below x with
    | none => erw [z] at yes; cases (PMF.mem_support_pure_iff ..).1 yes
    | some y =>
      erw [z] at yes; show ∃ w ∈ (T.below x).bind _, _; erw [z]
      refine kf hash ok made m own u cm cm' log y yes fun ⟨w, i, s, j, right⟩ => no ⟨w, i, s, j, ?_⟩
      obtain ⟨v, t, rfl⟩ := Option.map_eq_some_iff.1 z
      exact (Moves.linkingCarries (budget := fun _ _ => True) (budget' := fun _ _ => True) any faithful C fun _ _ _ _ _ _ => id).sound _ _ _ _ v t right]
omit faithful C
/-- The same steps with links by key. -/
def ByKeyAfter.moved {Group} (N : ByKeyAfter 256 Key M G Rq Sh Group) (X : Moves Key Rq Room Asked) (P : RoomKeys N.argument X.room) : ByKeyAfter 256 Room M G Asked Sh Group :=
  ⟨X.argument P, X.byKey P N.linking, X.extractor P N.extractor, fun l => ⟨X.simulator P (N.simulator l).toSimulator, (N.simulator l).renew⟩⟩
theorem _root_.KL.Picked.FallsByKey.moved {Group U V W Y : Type} {N : ByKeyAfter 256 Key M G Rq Sh Group} {P : RoomKeys N.argument X.room} (faithful : P.Faithful) (C : X.Carries R R') {group : Room → Group} {most loud all Ok Alone Other Other' Bad}
    (k : KL.Picked.FallsByKey (U := U) (V := V) (W := W) (X := Y) N R (group <| X.room ·) most loud all Ok Alone Other Other' Bad) : KL.Picked.FallsByKey (N.moved X P) R' group most loud all Ok Alone Other Other' Bad := by
  obtain ⟨any⟩ := ‹Nonempty Asked›
  obtain ⟨Held, step, keysOf, index, pays, name, few, ⟨⟨a, ka⟩, b, kb⟩, ⟨⟨c, kc⟩, e, ke⟩, f, kf⟩ := k
  let T := Moves.linkedThrough (X := X) (L := N.linking) (group := group) any faithful
  refine ⟨Held, step, fun made => (keysOf made).map (X.keys P), (congrArg (OracleAlgorithm.bind · _) index).trans (Proof.bind_assoc ..), pays, name, few, ⟨⟨a, ?_⟩, b, ?_⟩, ⟨⟨c, ?_⟩, e, ?_⟩, fun made cm cm' log x => (T.below x).bind (f made cm cm' log), ?_⟩ <;>
    intro hash ok made m keys n <;> obtain ⟨own, u, rfl⟩ := Option.map_eq_some_iff.1 n
  exacts [ka hash ok made m own u, kb hash ok made m own u, kc hash ok made m own u, ke hash ok made m own u, fun cm cm' log x yes no => by
    have made' : T.Made (own.withGroups _) := ⟨own, faithful hash own (by rw [index, run_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨made, m, (PMF.mem_support_pure_iff ..).2 u.symm⟩), rfl⟩
    have yes := (congrArg (true ∈ PMF.support ·) (T.accepts hash made' cm cm' x)).mp yes
    cases z : T.below x with
    | none => erw [z] at yes; cases (PMF.mem_support_pure_iff ..).1 yes
    | some y =>
      erw [z] at yes; show ∃ w ∈ (T.below x).bind _, _; erw [z]
      refine kf hash ok made m own u cm cm' log y yes fun ⟨w, i, s, j, right⟩ => no ⟨w, i, s, j, ?_⟩
      obtain ⟨v, t, rfl⟩ := Option.map_eq_some_iff.1 z
      exact (Moves.linkedCarries (budget := fun _ _ => True) (budget' := fun _ _ => True) any faithful C fun _ _ _ _ _ _ => id).sound _ _ _ _ v t right]
end CommitAndProve.Preprocessing
namespace KL.Arch.Picked
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Given CommitAndProve CommitAndProve.Preprocessing
open KL.Picked (sound broughtGame openGame pickedError Falls)
open CommitAndProve.Architecture.FromKeyed (hashed hashed_isSecure)
open KL.Arch.Proof
open Lifetime (turns)
variable [Lifetime]

/-! ## One setup -/

namespace OneSetup
open Keyed.OneSetup (Planner PublicParameters Rules Par)
open KL.Picked.OneSetup (Sealer digests inner Admitted)
variable {pp : PublicParameters} {passes : pp.Passes}
def roomKeys (bytes) (rule : Keyed.OneSetup.Rule passes) : RoomKeys (KL.Picked.OneSetup.keyed bytes inner rule).argument fun _ => () := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun _ => (passes.first, 0)) pp.key (.refl _) (.refl _)
def named (rules : Rules) (placings : Arch.OneSetup.Placings Arch.OneSetup.alone) (pp : PublicParameters) (d : Seal × Bool) : NamedAfter 256 Unit pp.files.Weights pp.files.Safeguard Request Unit :=
  .ifPasses (KL.Picked.OneSetup.Takes pp d) fun takes => let rule := rules pp takes.1.toPasses; (KL.Picked.OneSetup.keyed d.1 inner rule).moved ((placings pp takes.1.toPasses).moves fun _ => pp.files.allows) (roomKeys d.1 rule)
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rules : Rules) (placings : Arch.OneSetup.Placings Arch.OneSetup.alone) : HashedScheme 256 (Arch.OneSetup.claims Arch.OneSetup.alone) :=
  NamedAfter.scheme (C := Arch.OneSetup.claims _) (fun spec par => ⟨planner spec par, spec, par⟩) (fun pp => (digests sealer pp).asExperimentStep.toCommitAndProve) (named rules placings) Par.requests Par.links fun _ => turns
theorem faithful (bytes) (rule : Keyed.OneSetup.Rule passes) : (roomKeys bytes rule).Faithful := aheadOfFiles fun _ _ => by rw [KL.Picked.OneSetup.index, through_evaluate_bind]; rfl
/-- **One setup, one key.** -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rules : Rules) (placings) : let X := scheme planner sealer rules placings; let ε a b := pickedError (asks + 144) (a + b)
    X.IsSecure (fun pp d => (named rules placings pp d).simulator) (fun spec par => Admitted sealer (X.derive spec par)) (fun pp d => (named rules placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  have C pp (passes : PublicParameters.Passes pp) := carriesAlike (allows := fun _ => pp.files.allows) (R := pp.relation) (R' := Arch.OneSetup.relation Arch.OneSetup.alone pp) (placings pp passes) (fun _ _ _ _ => holds_iff) fun _ _ => And.right
  obtain ⟨a, b, c⟩ := sound (made := fun i : _ × _ => named rules placings ⟨planner i.1 i.2, i.1, i.2⟩) (R := fun i => Arch.OneSetup.relation Arch.OneSetup.alone ⟨planner i.1 i.2, i.1, i.2⟩) (ε := pickedError (asks + 144))
    (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (fun i => .step (.of (KL.Picked.OneSetup.Proof.tested sealer _).queryBound))
    (fun _ _ => .ifPasses fun takes => (KL.Picked.OneSetup.Proof.falls inner takes _ fun _ => KL.Picked.OneSetup.Proof.tied takes).moved (faithful _ _) (C _ _)) (fun _ => (KL.Picked.Proof.within (by omega) (by omega)).1) fun _ => (KL.Picked.Proof.within (a := 0) (Nat.zero_le _) (by omega)).2
  exact ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : NamedAfter .. => PrCoins f X.argument.index {none} = 0) (NamedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 (KL.Picked.keysAhead _) f), ⟨()⟩, takes.1.requests.1⟩⟩, ⟨a, b, c⟩,
    NamedAfter.servesAndHides (C := Arch.OneSetup.claims _) (KL.Picked.OneSetup.Proof.few few sealer) Keyed.Once.plainError_le fun _ _ _ => .ifPasses fun takes => (KL.Picked.OneSetup.Proof.hides _ takes.1 _).moved (faithful _ _) (C _ _)⟩
/-- **The same in the seven steps**, with a provider that counts. -/
theorem isArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rules : Rules) (placings) : let X := scheme planner sealer rules placings; let ε a b := pickedError (asks + 144) (a + b)
    (hashed X (·.par.requests) (·.par.links) (fun _ => turns) (fun pp d => (named rules placings pp d).extractor) fun pp d => (named rules placings pp d).simulator).IsSecure (fun spec par => Admitted sealer (X.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  hashed_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => Nat.pos_of_ne_zero fun z => by simpa [show turns = 0 from z] using Lifetime.least) (isPreprocessingArgument planner few sealer rules placings)
end OneSetup

/-! ## Rooms -/

namespace Rooms
open Keyed.Rooms (Planner PublicParameters)
open Keyed.OneSetup (Par)
open KL.Picked.Rooms (Sealer Digests digests inner Admitted)
variable {pp : PublicParameters} {passes : pp.Passes}
def roomKeys (bytes) (rule : passes.Rule) : RoomKeys (KL.Picked.Rooms.keyed passes bytes inner rule).argument (·.1.1) := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (Arch.Rooms.home passes ·, 0) pp.key (.refl _) (.refl _)
def named (rule : Keyed.Rooms.Rule) (placings : Arch.Rooms.Placings Arch.Rooms.alone) (pp : PublicParameters) (d : Digests pp) : NamedAfter 256 pp.Room pp.Weights pp.Safeguard Request Unit :=
  .ifPasses (KL.Picked.Rooms.Takes pp d) fun takes => let bytes := d.1 takes.toAreRooms; let own := rule pp takes.toPasses
    (KL.Picked.Rooms.keyed takes.toPasses bytes inner own).moved ((placings pp takes.toPasses).moves fun ρ => (pp.room ρ).allows) (roomKeys bytes own)
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) (placings : Arch.Rooms.Placings Arch.Rooms.alone) : HashedScheme 256 (Arch.Rooms.claims Arch.Rooms.alone) :=
  NamedAfter.scheme (C := Arch.Rooms.claims _) planner.derive (fun pp => (digests sealer pp).asExperimentStep.toCommitAndProve) (named rule placings) Par.requests Par.links fun _ => turns
theorem faithful (bytes) (rule : passes.Rule) : (roomKeys bytes rule).Faithful := aheadOfFiles fun _ _ => by rw [KL.Picked.Rooms.index, through_evaluate_bind]; rfl
/-- **Rooms**: one key for each room. -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) (placings) : let ε a b := pickedError (asks + 4484) (a + b)
    (scheme planner sealer rule placings).IsSecure (fun pp d => (named rule placings pp d).simulator) (fun spec par => Admitted sealer (planner.derive spec par)) (fun pp d => (named rule placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  have C pp (passes : PublicParameters.Passes pp) := carriesAlike (allows := fun ρ => (pp.room ρ).allows) (R := pp.relation) (R' := Arch.Rooms.relation Arch.Rooms.alone pp) (placings pp passes) (fun _ _ _ _ => holds_iff) fun _ _ => And.right
  obtain ⟨a, b, c⟩ := sound (made := fun i : _ × _ => named rule placings (planner.derive i.1 i.2)) (R := fun i => Arch.Rooms.relation Arch.Rooms.alone (planner.derive i.1 i.2)) (ε := pickedError (asks + 4484))
    (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (fun i => .step (.of (KL.Picked.Rooms.Proof.tested sealer _).queryBound))
    (fun _ _ => .ifPasses fun takes => (KL.Picked.Rooms.Proof.falls inner takes _ fun _ => KL.Picked.Rooms.Proof.tied takes).moved (faithful _ _) (C _ _)) (fun _ => (KL.Picked.Proof.within (by omega) (by omega)).1) fun _ => (KL.Picked.Proof.within (a := 0) (Nat.zero_le _) (by omega)).2
  exact ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : NamedAfter .. => PrCoins f X.argument.index {none} = 0) (NamedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 (KL.Picked.keysAhead _) f), ⟨(0 : Fin _)⟩, takes.requests.1⟩⟩, ⟨a, b, c⟩,
    NamedAfter.servesAndHides (C := Arch.Rooms.claims _) (KL.Picked.Rooms.Proof.few few sealer) Keyed.Once.plainError_le fun _ _ _ => .ifPasses fun takes => (KL.Picked.Rooms.Proof.hides takes.toChecked _ _).moved (faithful _ _) (C _ _)⟩
theorem isArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) (placings) : let ε a b := pickedError (asks + 4484) (a + b)
    (hashed (scheme planner sealer rule placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp d => (named rule placings pp d).extractor) fun pp d => (named rule placings pp d).simulator).IsSecure
      (fun spec par => Admitted sealer (planner.derive spec par)) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  hashed_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => Nat.pos_of_ne_zero fun z => by simpa [show turns = 0 from z] using Lifetime.least) (isPreprocessingArgument planner few sealer rule placings)
end Rooms

/-! ## Kits -/

namespace Kits
open Keyed.SeveralKits (Planner PublicParameters Par)
open KL.Picked.Kits (Sealer Digests digests inner Admitted kitsError)
variable {copies : ℕ} {pp : PublicParameters}
abbrev below (passes : pp.Passes copies) (bytes : passes.beside.Seal) (rule : Keyed.Beside.Rule passes.beside) := KL.Picked.Kits.keyed bytes rule pp.key (inner passes.standIn bytes)
def roomKeys (passes : pp.Passes copies) (bytes rule) : RoomKeys (below passes bytes rule).argument (Arch.Kits.room ·.1) :=
  .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun ρ => (⟨ρ.1, Arch.Rooms.home (passes.each ρ.1) ρ.2⟩, 0)) pp.key (.refl _) (.refl _)
def named (rule : Keyed.SeveralKits.Rule copies) (placings : Arch.Kits.Placings copies) (pp : PublicParameters) (d : Digests pp) : NamedAfter 256 (Arch.Kits.Room pp) pp.Model pp.Safeguards Request Unit :=
  .ifPasses (KL.Picked.Kits.Takes copies pp d) fun takes => let bytes := d.1 takes.toAreKits; let own := rule pp takes.toPasses
    (below takes.toPasses bytes own).moved ((placings pp takes.toPasses).moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (roomKeys takes.toPasses bytes own)
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rule : Keyed.SeveralKits.Rule copies) (placings : Arch.Kits.Placings copies) : HashedScheme 256 Arch.Kits.claims :=
  NamedAfter.scheme (C := Arch.Kits.claims) planner.derive (fun pp => (digests copies sealer pp).asExperimentStep.toCommitAndProve) (named rule placings) Par.requests Par.links Par.turns
theorem faithful (passes : pp.Passes copies) (bytes rule) : (roomKeys passes bytes rule).Faithful := aheadOfKits fun _ _ => by unfold KL.Picked.Kits.index; erw [evaluate_bind]; rfl
/-- **Kits**: one key for each room of each kit. -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : Keyed.SeveralKits.Rule copies) (placings) : let ε a b := kitsError (asks + 4608) (a + b)
    (scheme planner sealer rule placings).IsSecure (fun pp d => (named rule placings pp d).simulator) (fun spec par => Admitted copies sealer (planner.derive spec par)) (fun pp d => (named rule placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 else 1 := by
  have C pp (passes : PublicParameters.Passes pp copies) := carriesAlike (allows := fun ρ : Arch.Kits.Room pp => ((pp.kit ρ.1).room ρ.2).allows) (R := pp.relation) (R' := Arch.Kits.relation pp) (placings pp passes) (fun _ _ _ _ => holds_iff) fun _ _ => And.right
  have at' {pp d} (takes : KL.Picked.Kits.Takes copies pp d) : KL.Picked.Kits.named rule pp d = below takes.toPasses (d.1 takes.toAreKits) (rule pp takes.toPasses) := NamedAfter.ifPasses_pos takes
  obtain ⟨a, b, c⟩ := sound (made := fun i : _ × _ => named rule placings (planner.derive i.1 i.2)) (R := fun i => Arch.Kits.relation (planner.derive i.1 i.2)) (ε := kitsError (asks + 4608))
    (broughtGame 9) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (fun i => .step (.of (KL.Picked.Kits.Proof.tested sealer _).queryBound))
    (fun _ d => .ifPasses fun takes => Falls.moved (faithful _ _ _) (C _ _) (at' takes ▸ KL.Picked.Kits.Proof.fallsAt rule sealer d)) (fun _ => (KL.Picked.Kits.Proof.within (by omega) (by omega)).1) fun _ => (KL.Picked.Kits.Proof.within (a := 0) (Nat.zero_le _) (by omega)).2
  exact ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : NamedAfter .. => PrCoins f X.argument.index {none} = 0) (NamedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 Keyed.Kits.Outers.Proof.givesKeys f), ⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, (takes.each 0).requests.1⟩⟩, ⟨a, b, c⟩,
    NamedAfter.servesAndHides (C := Arch.Kits.claims) (KL.Picked.Kits.Proof.few few sealer) Keyed.Beside.plainError_le fun _ _ d => .ifPasses fun takes => NamedAfter.Hides.moved (faithful _ _ _) (C _ _) (at' takes ▸ KL.Picked.Kits.Proof.hidesAt rule d)⟩
theorem isArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : Keyed.SeveralKits.Rule copies) (placings) : let ε a b := kitsError (asks + 4608) (a + b)
    (hashed (scheme planner sealer rule placings) (·.par.requests) (·.par.links) (·.par.turns) (fun pp d => (named rule placings pp d).extractor) fun pp d => (named rule placings pp d).simulator).IsSecure
      (fun spec par => Admitted copies sealer (planner.derive spec par)) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 else 1 :=
  hashed_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ yes => have takes := yes fun _ => default; (takes.each 0).requests.1.trans takes.turns.1) (isPreprocessingArgument planner few sealer rule placings)
end Kits
end KL.Arch.Picked

/-! ## Under a pinned root: completeness and zero knowledge, as in KL/ArchPickedTop -/

namespace KL.Arch
open KL.Final VerifiableInference Given CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked KL.Arch.Proof
open CommitAndProve.Architecture.FromKeyed (hashedByKey hashedByKey_servesAndHides)
variable [Lifetime] {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept)
def Rooted.keyedFrom {pp : Keyed.OwnRoot.PublicParameters} (passes : pp.Passes copies) (placing) (l : Trace 256) : (Rooted.keyed provider passes placing).linking.Simulator Bool :=
  NamedByKey.movedFrom (N := Keyed.Joined.UnderRoot.WithKeys.keyed provider passes) (placing.moves fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) ((Rooted.roomKeys provider passes).tried (provider.attempt pp passes) order.key) (Keyed.Joined.UnderRoot.WithKeys.simulatorFrom provider passes l)
def Rooted.from (placings) (pp) (_ : Unit) (l : Trace 256) : (Rooted.named provider placings pp).linking.Simulator Bool :=
  NamedByKey.simulatorIf fun passes : Keyed.Joined.UnderRoot.Passes copies order pp => Rooted.keyedFrom provider passes.once (placings pp passes.once) l
theorem Proof.rootedPlain {pp : Keyed.OwnRoot.PublicParameters} (passes : pp.Passes copies) (placing) : Coinless (2 ^ 56) (Rooted.keyed provider passes placing).argument.index := (Keyed.Joined.UnderRoot.WithKeys.plain provider passes).map _
attribute [local irreducible] HidesAt Keyed.Joined.UnderRoot.WithKeys.simulatorFrom in
theorem Proof.rootedAt {pp} (passes : Keyed.Joined.UnderRoot.Passes copies order pp) {placing bit} (even : Placing.Even placing ((Rooted.relation pp).showing bit) (kept pp)) {l} (le : l.length ≤ 2 ^ 66) :
    HidesAt l ((Rooted.relation pp).showing bit).withLinks ((Rooted.keyed provider passes.once placing).linking.argument (·.1)) (byGroup (·.1) pp.par.turns fun kit => renewing (pp.kits.kit kit).par.links (pp.kits.kit kit).par.requests pp.par.turns)
      ((Rooted.keyedFrom provider passes.once placing l).linked (·.1)) fun t => if t ≤ 2 ^ 64 then Keyed.Ring.plainError passes.once.tree.ring.copies + Lifetime.square / 2 ^ 195 + 7 * stuckAt l else 1 :=
  have k := Keyed.Joined.UnderRoot.WithKeys.hidesAt provider passes le
  NamedByKey.moved_hidesAt (N := Keyed.Joined.UnderRoot.WithKeys.keyed provider passes.once) (group := fun ρ : Shared.Room pp.kits => ρ.1) (tried (rootedKeys provider passes.once) _ _) (carries (R := (Keyed.Joined.UnderRoot.relation pp).showing (kept pp)) placing rootedHolds (fun _ _ => And.right) even) k
variable (planner : Keyed.OwnRoot.Planner) (placings : Rooted.Placings copies) (bit : Rooted.Bit) (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Rooted.relation pp).showing (bit pp)) (kept pp))
include even
theorem Top.servesAndHides_underAPinnedRoot : (Rooted.scheme provider planner placings bit).hashed.ServesAndHides (Rooted.from provider placings) 0
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 := by
  refine HashedByKey.servesAndHides (n := 2 ^ 56) (c := 7) (fun _ => trivial) (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Ring.plainError_le le_rfl)) fun spec par _ => ⟨?_, ?_, fun l le => ?_⟩
  · exact NamedByKey.ifPasses_cases (keyed := fun p => Rooted.keyed provider p.once (placings _ p.once)) (S := fun p => (Rooted.keyed provider p.once (placings _ p.once)).simulator) (fun X _ => Coinless (2 ^ 56) X.argument.index) (fun p => Proof.rootedPlain provider p.once _) ⟨trivial, fun _ => ⟨_, rfl⟩⟩
  · exact have k := ((Top.isPreprocessingArgument_underAPinnedRoot provider planner placings bit even).1 spec par).1; ⟨k.core.completeness, k.linked.completeness⟩
  refine NamedByKey.ifPasses_cases (fun X S => HidesAt l _ (X.linking.argument _) _ (S.linked _) _) (fun p => Keyed.Picked.HidesAt.within (Proof.rootedAt provider p (even _ p.once) (l := l) (by omega)) ?_) (HidesAt.refused rfl (PMF.pure_map ..))
  have fewer : p.once.tree.ring.copies ≤ copies := p.once.few.2
  unfold Keyed.Ring.plainError; gcongr
theorem Steps.servesAndHides_underAPinnedRoot : let Y := hashedByKey (Rooted.scheme provider planner placings bit).hashed (·.par.turns) (fun pp _ => (Rooted.named provider placings pp).extractor) (Rooted.from provider placings)
    Steps.Same Y (underAPinnedRoot provider planner placings bit) ∧ Y.ServesAndHides 0 fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 :=
  ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, hashedByKey_servesAndHides (fun _ _ => rfl) (Top.servesAndHides_underAPinnedRoot provider planner placings bit even)⟩
end KL.Arch
