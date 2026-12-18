-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DeriveTop.lean: the single theorem over Derive, for one spec and its parameters, with a key for each length. It holds for every generator. Built, not claimed. That the shipped generator is such a pair of functions, and that provers follow its plans, isn't proved; it is left to tests.
Limits: those of KL/ArchTop for rooms. The check hashes with BLAKE2b; in the picked form the indexer writes all digests that proofs hash first by the oracle. Several specs on one commitment, tries of first programs and roots: KL/DeriveShared, DeriveRooted. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DeriveSound
import KL.ArchTop
import KL.ArchPickedAll
import KL.ArchBatchPickedRooms
import KL.ArchBatchSizes
import KL.ArchSpecMet
import KL.FinalMemberServed
import KL.ResealTop
import KL.FinalRequest
import KL.FinalSpecShut
noncomputable section
open scoped ENNReal Classical
namespace KL.Derive
open KL.Klv hiding turns
open KL.Arch KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Architecture CommitAndProve.Architecture.FromKeyed
open Keyed.OneSetup (Spec Par)
/-- **Soundness asks the verifier's part of the check alone**, and no generator: after a yes the request is in the relation of the spec without its judges at the extracted tensors, and both commitments bind, up to keyedError. -/
theorem soundBehindKeep {p : Program} {spec par files} (ok : p.kept spec par = .ok files) : ∃ setup : Setup, setup.toPublicFiles = files ∧ ∃ inputs : Dsl.Inputs, inputs.Prepared spec par.text ∧
    setup.requestVerifier.Sound setup.extractor setup.safeguardExtractor (fun _ weights safeguard request => (setup.RunsAs weights inputs ∧ setup.Holds weights safeguard request) ∧
      inputs.Holds weights.tensors (safeguard.tensors weights) request.prompt request.reply request.bits) keyedError ∧ Binds setup.commit setup.extractor keyedError ∧ Binds setup.commitSafeguard setup.safeguardExtractor keyedError :=
  have k := Program.kept_iff.1 ok; let ⟨x, tie, made⟩ := k.ties
  ⟨k.setup, rfl, x, made, (OnRequests.soundnessOverTheSpec k.setup k.formed.1 k.reads.1 x tie).1, (OnRequests.soundness k.setup k.formed.1).2⟩
variable [Lifetime] (G : Generator)
/-- **The seven steps.** There are keys where Derive gives no error; the files under a key tell the spec, and on requests that fit a key's files the relation is that of the spec without its judges. -/
theorem isArgument (rule placings) : let X := forRooms G.planner rule placings; let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1
    (X.withoutLinks (·.par.requests)).IsSecure G.Accepts X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure G.Accepts 0 ε ε ζ ∧ TellsTheSpec X.derive G.Accepts (fun pp room => stated (pp.room room)) (fun pp _ spec => NamesDigests spec pp.par.text) ∧
      ∀ spec par, G.Accepts spec par → Rooms.HoldsAsTheSpec Rooms.alone (X.derive spec par) := G.accepts_eq ▸ Steps.isArgument_forRooms G.planner rule placings
/-- The same for the provider that draws tables and slot, fills its batch and hashes its draws from keys. -/
theorem asRun {seatings} (runs : Keyed.AsRun.Rooms.Runs seatings) (placings) : let X := forRoomsAsRun G.planner runs placings; let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1
    (X.withoutLinks (·.par.requests)).IsSecure G.Accepts X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure G.Accepts 0 ε ε ζ ∧ TellsTheSpec X.derive G.Accepts (fun pp room => stated (pp.room room)) (fun pp _ spec => NamesDigests spec pp.par.text) ∧
      ∀ spec par, G.Accepts spec par → Rooms.HoldsAsTheSpec Rooms.among (X.derive spec par) := G.accepts_eq ▸ Steps.asRun_forRooms G.planner runs placings
open InBatches in
/-- **Batches of several clients**, with fresh draws or draws from keys. The law's table of places shows, and may follow all requests; under a law that reads sizes alone: inBatches_bySizes. Security alone; the tie to the spec isn't restated. Limits: KL/ArchBatchTop. -/
theorem inBatches (rule runs placings) : let ε a b := indexedError (a + b)
    (InBatches.Rooms.scheme (InBatches.Rooms.byRule rule) placings G.planner).IsSecure G.Accepts 0 ε ε (fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    (InBatches.Rooms.scheme (InBatches.Rooms.fromKeys runs) placings G.planner).IsSecure G.Accepts 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  G.accepts_eq ▸ ⟨isSecure_forRooms G.planner rule placings, isSecure_forRooms_fromKeys G.planner runs placings⟩
open InBatches in
/-- Under a law of places that reads sizes alone, only sizes show. -/
theorem inBatches_bySizes (placings : InBatches.Rooms.Placings) (law : placings.BySizes) : let ε a b := indexedError (a + b)
    (∀ rule, (InBatches.Rooms.bySizes (InBatches.Rooms.byRule rule) placings G.planner).IsSecure G.Accepts 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    ∀ runs, (InBatches.Rooms.bySizes (InBatches.Rooms.fromKeys runs) placings G.planner).IsSecure G.Accepts 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  have k := bySizes_forRooms G.planner placings law; G.accepts_eq ▸ ⟨k.1, k.2.1⟩
variable {G} in
theorem Generator.resealed {spec par} (yes : G.Accepts spec par) : let pp := G.planner.derive spec par
    KL.Picked.Rooms.Checked pp ∧ KL.Picked.Rooms.OneText pp ∧ ∀ room, Bridge.plainIndexes (pp.files room).schedules := by
  obtain ⟨pp, ok⟩ := yes; rw [planned_eq ok]; obtain ⟨_, -, _, _, k, -, rfl⟩ := derive_iff.1 ok
  exact ⟨k.gives.1, k.oneText, fun i => (k.each i).plain⟩
theorem Generator.accepts_eq_admitted : G.Accepts = fun spec par => KL.Picked.Rooms.Admitted KL.Picked.Rooms.resealer (G.planner.derive spec par) :=
  funext₂ fun _ _ => propext ⟨fun yes => have k := resealed yes; (KL.Picked.Rooms.resealer_serves k.1 k.2.1 k.2.2).1, fun yes => accepts_of (yes blake2b).toPasses⟩
/-- **With inputs and secrets picked after queries**, at larger errors; the tie to the spec isn't restated. The indexer writes the digests by one algorithm; under BLAKE2b they are the files' own, and the steps below are those of the first form. -/
theorem isArgument_picked (rule : Keyed.Rooms.Rule) (placings) : let sealer := KL.Picked.Rooms.resealer; let named := Arch.Picked.Rooms.named rule placings; let ε a b := KL.Picked.pickedError 6670 (a + b)
    (hashed (Arch.Picked.Rooms.scheme G.planner sealer rule placings) (·.par.requests) (·.par.links) (fun _ => Lifetime.turns) (fun pp d => (named pp d).extractor) fun pp d => (named pp d).simulator).IsSecure
      G.Accepts 0 ε ε (fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1) ∧
    ∀ spec par, G.Accepts spec par → let pp := G.planner.derive spec par; let d := (KL.Picked.Rooms.digests sealer pp).evaluate blake2b
      d = (fun are => are.rooms.own, true) ∧ (KL.Picked.Rooms.named KL.Picked.Rooms.inner rule pp d).argument = (Keyed.Once.Rooms.named rule pp).argument :=
  ⟨G.accepts_eq_admitted ▸ Arch.Picked.Rooms.isArgument G.planner (asks := 2186) (by norm_num) _ rule placings, fun _ _ yes => have k := Generator.resealed yes
    ⟨(KL.Picked.Rooms.resealer_serves k.1 k.2.1 k.2.2).2, (KL.Picked.Rooms.resealer_atTheProgram rule k.1 k.2.1 k.2.2).1⟩⟩
/-- In batches: security alone, at larger errors; the tie to the spec isn't restated. -/
theorem inBatches_picked (rule : Keyed.Rooms.Rule) (placings) : let ε a b := KL.Picked.pickedError 6670 (a + b)
    (InBatches.Picked.Rooms.scheme G.planner KL.Picked.Rooms.resealer rule placings).IsSecure G.Accepts 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  G.accepts_eq_admitted ▸ InBatches.Picked.Rooms.isSecure G.planner (asks := 2186) (by norm_num) _ rule placings
/-- **The rule on commit keys.** Commit key, openings, step 5 and extractor follow the block and the commitment's parameters, whatever the other block, the variant and the keys.
So runs of the indexer on inputs whose files are apart bind and are sound over one commitment, and the N of each is at most the number that the block names. -/
theorem oneCommitKey (rule placings) : let X := forRooms G.planner rule placings
    OneCommitKey X.derive X.argument X.extractor G.Accepts block ∧
    (∀ {I : Type} (inputs : I → Spec × Par) (yes : ∀ i, G.Accepts (inputs i).1 (inputs i).2), OfRooms.Apart (fun i => Generator.accepts_iff.1 (yes i)) → SoundOverRuns X inputs (X.SameBlock inputs block) roomsError) ∧
    ∀ spec par, G.Accepts spec par → ∀ part, par.requests ≤ (block spec par part).proofs :=
  have k := (OfRooms.overRuns G.planner rule placings).1 G.split fun _ _ _ _ _ _ => block_part
  ⟨G.accepts_eq ▸ k.1, fun inputs _ apart => k.2 inputs _ apart, fun _ _ => (·.requests)⟩
omit [Lifetime] in
/-- **Under the oracle too**: equal blocks give one algorithm for commit text, first bytes and text of the index. -/
theorem oneSeparator {spec par pp spec' par' pp'} (a : G.derive spec par = .ok pp) (b : G.derive spec' par' = .ok pp') (i j) {part} (same : block spec par part = block spec' par' part) :
    let side (pp : Keyed.Rooms.PublicParameters) (i : pp.Room) := let files := pp.room i; let own := pp.pinned i
      Reseal.side own.texts files.schedules files.layout ((part.elim (files.modelPart own.statement) fun _ => files.part own.statement).getD "") part.isSome
    side pp i = side pp' j := by
  have k := (Generator.part_eq a i part).trans ((congrArg G.commit same).trans (Generator.part_eq b j part).symm)
  cases part <;> simp only [commitPart, CommitPart.mk.injEq] at k <;> simp only [Option.elim, k.2.2.2.2.1] <;> exact Reseal.side_congr _ k.1 k.2.1 k.2.2.1 k.2.2.2.1
/-- **Not empty.** Behind Derive secrets exist, each program has right and wrong requests at each listed score (one is listed: someScoreIsListed), and each length of the parameters has a total program that takes its requests. -/
theorem notEmpty {spec par pp} (ok : G.derive spec par = .ok pp) : G.planner.derive spec par = pp ∧ (Nonempty pp.Weights ∧ Nonempty pp.Safeguard) ∧
    (∀ i, Met (Rooms.relation Rooms.alone pp) i (¬pp.first i) (pp.room i) ∧ Met (Rooms.relation Rooms.among pp) i (¬pp.first i) (pp.room i)) ∧
    ∀ inputs ∈ Dsl.inputsOf spec par.text, ∃ i, ¬pp.first i ∧ (pp.room i).WellFormed = inputs.own.Takes (inputs.key.field "length").number := by
  refine ⟨Generator.planned_eq ok, ?_⟩
  obtain ⟨_, -, _, _, k, -, rfl⟩ := Generator.derive_iff.1 ok; obtain ⟨want, a, b, -⟩ := k.covers
  refine ⟨k.gives.2.1, k.gives.2.2, fun y m => ?_⟩
  obtain ⟨_, -, _, u, v, -⟩ := (k.each 0).ties
  simp only [Dsl.inputsOf, Dsl.readTied, u, v, bind, Except.bind, pure, Except.pure, List.mem_map] at m; obtain ⟨key, m, rfl⟩ := m
  simp only [Klp.Rooms.wanted, v, Except.toOption, Option.map_some, Option.mem_def, Option.some.injEq] at a; subst a
  obtain ⟨_, x, e, total⟩ := (of_decide_eq_true b).2 _ (List.mem_map_of_mem m); obtain ⟨i, rfl⟩ := List.mem_ofFn.1 x
  obtain ⟨x, tie, _, u', -⟩ := (k.each i).ties
  have long := (keyLength (k.each i).setup (k.each i).reads.1 x tie).trans ((k.each i).length.symm.trans e)
  refine ⟨i, (k.each i).total total, funext₂ fun p o => propext ?_⟩
  rw [Description.room_eq]; refine (wellFormed_iff (k.each i).setup x tie p o).trans ?_
  simp only [Dsl.Inputs.guards, Dsl.Inputs.own, ← Except.ok.inj (u.symm.trans u')] at long ⊢
  unfold Dsl.Spec.Takes; rw [← long, show ∀ a b c : ℕ, max a (b + c) - b - c = a - b - c by omega]
/-- Each program lists a score; rules and laws of places exist. -/
theorem someScoreIsListed : (∀ {spec par pp}, G.derive spec par = .ok pp → ∀ i, ListsAScore spec (pp.room i)) ∧ Nonempty Keyed.Rooms.Rule ∧ ∀ Takes, Nonempty (Arch.Rooms.Placings Takes) := by
  refine ⟨fun ok i => ?_, Keyed.Rooms.rulesExist, fun Takes => let ⟨x, _⟩ := (Arch.Top.placingsExist (copies := 0)).2.1 Takes; ⟨x⟩⟩
  obtain ⟨_, -, _, _, k, -, rfl⟩ := Generator.derive_iff.1 ok; exact Arch.Top.aScoreIsListed.2.1 _ k.gives.1.toPasses i
/-- **Each pair of members, model and constraints, is served**: under some weights and safeguard each request at a listed score that is valid for them holds. -/
theorem membersAreServed {spec par pp} (ok : G.derive spec par = .ok pp) : ∃ passes : pp.Passes, ∃ inputs : Dsl.Inputs, inputs.Prepared spec par.text ∧ MembersAreServed (passes.rooms.setup 0) inputs := by
  obtain ⟨_, -, _, _, k, -, rfl⟩ := Generator.derive_iff.1 ok; have passes := k.gives.1.toPasses
  obtain ⟨y, tie, made⟩ := (k.each 0).ties
  exact ⟨passes, y, made, Rooms.membersAreServed (passes.staff k.gives.2.1.1) (passes.stated 0).read y tie⟩
/-- **Each model of the spec can be committed**, up to a member that runs as it does, and each key has valid and invalid requests in the spec's terms. -/
theorem membersAreCommitted {spec par pp} (ok : G.derive spec par = .ok pp) : ∃ passes : pp.Passes, ∀ i, ∃ inputs : Dsl.Inputs, inputs.Prepared spec par.text ∧
    MembersAreCommitted (passes.rooms.setup 0) inputs.read ∧ HasRequests (passes.rooms.setup i) inputs := by
  obtain ⟨_, -, _, _, k, -, rfl⟩ := Generator.derive_iff.1 ok; have passes := k.gives.1.toPasses
  refine ⟨passes, fun i => ?_⟩
  obtain ⟨x, tie, made⟩ := (k.each i).ties; obtain ⟨y, tie', made'⟩ := (k.each 0).ties
  exact ⟨x, made, (made.one made').1.2 ▸ Rooms.everyMemberIsCommitted (passes.staff k.gives.2.1.1) (passes.stated 0).read y tie',
    specHasRequests_inRooms passes.rooms (fun i => (passes.stated i).read) passes.planned i x tie (k.each i).made.2.2⟩
end KL.Derive
