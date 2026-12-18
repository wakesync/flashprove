-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsTop.lean: one commitment to the model under several runs of the indexer, with all four properties.
A run is a kit: rooms of several lengths under constraints of its own, with the indexer, keys and checks of forRooms (KL/ArchScheme). The rule on commit keys, and binding and soundness for any number of runs: KL/ArchRunsScheme, KL/ArchRoomsRuns.
Errors in q queries: binding and soundness q/2^128 + 2^-119 up to 2^62 queries and 2^7 runs, completeness 0, zero knowledge 2^-128 + 2^-144 up to 2^64 queries.
Limits. Those of KL/ArchRunsScheme and KL/ArchRunsHonest. A link is checked again under each run. No rule is shown for forKits, forSharedCommitments and underAPinnedRoot, whose commit keys list all kits. For the honest provider: up to 16 runs with 32 rooms in all, turns + 8 links ≤ 2^18, one function of the weights, which the keeper asks (so not short beside long bf16), constraints whose last rows read no public data of the batch,
one request of the verifier in a batch, in the first slot. Its simulator reads the provider's tables. The provider makes all indexes and commitments at its start; that it may commit to a run's constraints at the run's first batch is shown of the service (KL/FinalKeysOnceLateLinked), not tied here.
For more runs under the same constraints see forAnyKeys, which is one run. Equal commit files are a premise: klr copy tests it, klv doesn't. -/
import KL.ArchRunsServed
import KL.KeyedOnceManyMet
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.OneCopy
open KL.Klv KL.Final KL.Keyed KL.Klp.Rooms FlashProve.Compiler VerifiableInference CommitAndProve.Architecture
open Keyed.ManySafeguards (PublicParameters)
open Keyed.OneSetup (Pinned)
variable [Lifetime] (rule : Keyed.Rooms.Rule) (placings : Rooms.Placings Rooms.alone) {pp : PublicParameters} (passes : Keyed.Once.ManySafeguards.Passes pp)
/-- The same part, with the same commit files. -/
def Shares (pp : PublicParameters) (a b : Σ _ : pp.Kit, Part) : Prop := a.2 = b.2 ∧ commitFiles ((pp.kit a.1).room 0) a.2 = commitFiles ((pp.kit b.1).room 0) b.2
abbrev alone (kit : pp.Kit) : OfRooms.Proof.Provider (each passes kit) := Keyed.Once.Rooms.serving (passes.each kit) (rule _ (passes.each kit))
abbrev counted (pp : PublicParameters) (_ : pp.Kit) := FromKeyed.counts (fun _ : Unit => pp.par.requests) (fun _ => pp.par.links) Lifetime.turns
/-- The steps of each run are those of forRooms at its public parameters. -/
theorem steps_eq (planner kit) : let X := forRooms planner rule placings
    X.argument (pp.kit kit) = (runs passes (alone rule passes) (fun kit => placings _ (passes.each kit)) (counted pp) (Shares pp)).argument kit ∧
      (X.links (pp.kit kit)).argument (X.group _) = (linkedRuns passes (alone rule passes) (fun kit => placings _ (passes.each kit)) (counted pp) (Shares pp)).argument kit := by
  let N := Rooms.named rule placings (pp.kit kit); let N' := OfRooms.Proof.named (alone rule passes kit) (placings _ (passes.each kit)) (Rooms.keyed (rule _ (passes.each kit)) (placings _ (passes.each kit))).simulator
  have e : N = N' := dif_pos (each passes kit)
  let plain (N : CommitAndProve.Preprocessing.Named 256 (pp.kit kit).Room (pp.kit kit).Weights (pp.kit kit).Safeguard Request Unit) := FromKeyed.argument N.argument (fun _ => ()) (counted pp kit)
  let linked (N : CommitAndProve.Preprocessing.Named 256 (pp.kit kit).Room (pp.kit kit).Weights (pp.kit kit).Safeguard Request Unit) := (FromKeyed.links (fun _ => ()) (counted pp kit) N.linking.byKey).argument fun _ => ()
  have a : (forRooms planner rule placings).argument (pp.kit kit) = plain N := rfl
  have b : plain N' = (runs passes (alone rule passes) (fun kit => placings _ (passes.each kit)) (counted pp) (Shares pp)).argument kit := rfl
  have c : ((forRooms planner rule placings).links (pp.kit kit)).argument ((forRooms planner rule placings).group _) = linked N := rfl
  have d : linked N' = (linkedRuns passes (alone rule passes) (fun kit => placings _ (passes.each kit)) (counted pp) (Shares pp)).argument kit := rfl
  exact ⟨a.trans ((congrArg plain e).trans b), c.trans ((congrArg linked e).trans d)⟩
/-- So are extractor and relation. -/
theorem reads_eq (planner kit) : let Y := runs passes (alone rule passes) (fun kit => placings _ (passes.each kit)) (counted pp) (Shares pp)
    (forRooms planner rule placings).extractor (pp.kit kit) ≍ Y.extractor kit ∧ Y.relation kit = FromKeyed.relation (Rooms.relation Rooms.alone (pp.kit kit)) := by
  have k {Key W S Rq Sh} {N N' : CommitAndProve.Preprocessing.Named 256 Key W S Rq Sh} (e : N = N') (count : Budget Unit (Option Unit)) : FromKeyed.extractor (fun _ => ()) count N.extractor ≍ FromKeyed.extractor (fun _ => ()) count N'.extractor := by cases e; rfl
  have u := k (N := Rooms.named rule placings (pp.kit kit)) (N' := Rooms.keyed (rule _ (passes.each kit)) (placings _ (passes.each kit))) (dif_pos (each passes kit)) (counted pp kit)
  have a : (forRooms planner rule placings).extractor (pp.kit kit) = FromKeyed.extractor (fun _ => ()) (counted pp kit) (Rooms.named rule placings (pp.kit kit)).extractor := rfl
  have b : FromKeyed.extractor (fun _ => ()) (counted pp kit) (Rooms.keyed (rule _ (passes.each kit)) (placings _ (passes.each kit))).extractor = (runs passes (alone rule passes) (fun kit => placings _ (passes.each kit)) (counted pp) (Shares pp)).extractor kit := rfl
  exact ⟨(heq_of_eq a).trans (u.trans (heq_of_eq b)), rfl⟩
/-- **All four, over runs.** The model's commitment is checked once, under any run's key. It binds to one vector of weights; a yes under any run's key is right for these weights and that run's constraints; and an honest provider serves and hides N requests under all keys together. -/
theorem overRuns (apart : OfRooms.Apart (each passes)) (same : ∀ kit, ((pp.kit kit).room 0).modelKey = ((pp.kit 0).room 0).modelKey) (keeper : passes.each.Keeper) (placing : Placing room pp.relation.takes) :
    let own kit := placings _ (passes.each kit); let X := runs passes (alone rule passes) own (counted pp) (Shares pp); let X' := linkedRuns passes (alone rule passes) own (counted pp) (Shares pp)
    let N := pp.par.requests; let links := pp.par.links; let turns := pp.par.turns; let S := (whole passes keeper placing).simulator.byKey
    let T := together passes keeper placing (alone rule passes) own (counted pp) (Shares pp) same; let T' := linkedTogether passes keeper placing (alone rule passes) own (counted pp) (Shares pp) same
    (∀ i j, Shares pp ⟨i, none⟩ ⟨j, none⟩) ∧ (X.IsSound roomsError roomsError ∧ X'.IsSound roomsError roomsError) ∧
    Runs.Serves (fun served _ => served.length < N) T.provider (T.simulator (FromKeyed.simulator (fun _ => ()) (fun _ => N) (fun _ => links) turns S)) 0 privacyError ∧
    Runs.Serves (fun served x => served.length < turns ∧ renewing links N (served.map fun y => ((), y.2.2)) ((), x.2.2)) T'.provider (T'.simulator (FromKeyed.linkedSimulator (fun _ => ()) (fun _ => N) (fun _ => links) turns S)) 0 privacyError := by
  intro own X X' N links turns S T T'
  have served := servedOverRuns passes keeper placing (alone rule passes) own (counted pp) (Shares pp) same
  refine ⟨fun i j => ⟨rfl, (same i).trans (same j).symm⟩, ?_, served⟩
  exact (OfRooms.Proof.isSound (Shares := Shares pp) apart (alone rule passes) own (counted pp) ⟨fun _ => ⟨rfl, rfl⟩, fun k => ⟨k.1.symm, k.2.symm⟩, fun a b => ⟨a.1.trans b.1, a.2.trans b.2⟩⟩ (fun _ _ => id)
    (N := fun kit => Rooms.keyed (rule _ (passes.each kit)) (own kit)) (S := fun kit => (Rooms.keyed (rule _ (passes.each kit)) (own kit)).simulator) fun _ => rfl).2 (fun _ c => Prod.fst c) fun _ => HEq.refl Glue.digest
omit passes in
/-- **Not empty.** Behind klv's keep with the tie and klv's seal on each room, klr's yeses on each kit, klr copy at N and the links, and klr's comparison of indexes, the premises hold, and there are secrets, and requests of the relation below; for requests of the runs, in each room, see Top.notEmpty_forRooms. Further premises: no collision among the hashed files, and kit 0's statement fixes no part or it has weights. -/
theorem notEmpty {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String)
    (read : ∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome)
    {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line} (lined : ∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      Klp.Rooms.room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i))
    (roster : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) {requests links : ℕ} (copy : oneCopy (List.ofFn (lines · 0)) requests links) (indexed : indexedAlike (List.ofFn (lines · 0)))
    (sealed : ∀ kit i, ∃ build, ((sets kit).setup i).SealedAllAs build) (few : ∑ kit, ((sets kit).last + 1) ≤ 32) (weights : ((sets 0).setup 0).Unfixed 0 ∨ Nonempty (sets 0).Weights)
    (noCollision : Set.InjOn Bridge.hexDigest {x | ∃ j : Σ kit, (sets kit).Room, let s := (sets j.1).setup j.2; x ∈ Bridge.Tie.digested (pinned j.1 j.2).texts s.schedules s.layout ∨ x ∈ s.onceDigested}) :
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ ∀ turns, 1 ≤ requests → requests ≤ turns → turns + 8 * links ≤ 2 ^ 18 →
      let pp : PublicParameters := ⟨⟨last, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩⟩, List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
      ∃ passes : Keyed.Once.ManySafeguards.Passes pp, OfRooms.Apart (each passes) ∧ (∀ kit, ((pp.kit kit).room 0).modelKey = ((pp.kit 0).room 0).modelKey) ∧ Nonempty passes.each.Keeper ∧ Nonempty (Placing room pp.relation.takes) ∧ pp.HasRequests ∧
        Nonempty (runs passes (alone rule passes) (fun kit => placings _ (passes.each kit)) (counted pp) (Shares pp)).Secrets := by
  have line kit i : ((sets kit).setup i).Lined (plans kit i) (first kit i) (lines kit i) := ⟨_, _, _, _, (read kit i).1, lined kit i⟩
  have kept : Sets.Kept sets := ⟨fun kit i => (pinned kit i).texts, fun kit i => ⟨_, _, _, (read kit i).1⟩, noCollision.mono fun _ ⟨kit, i, m⟩ => by exact ⟨⟨kit, i⟩, .inl m⟩⟩
  have alike := Sets.indexedAlike_ofLines (line · 0) indexed
  have apart : FilesApart (fun j : Σ kit, (sets kit).Room => (sets j.1).setup j.2) fun j => pinned j.1 j.2 :=
    ⟨fun j => (sealed j.1 j.2).choose_spec.formed.2.1, fun a b g => (Arch.Proof.hasIndex_alike ((sets a.1).alike a.2) g).trans (((alike a.1 g).trans (alike b.1 g).symm).trans (Arch.Proof.hasIndex_alike ((sets b.1).alike b.2) g).symm), noCollision⟩
  obtain ⟨checked, planned, k⟩ := Keyed.Once.ManySafeguards.notEmpty.2 sets pinned spec parameters read lined roster copy kept weights
  refine ⟨checked, planned, fun turns a b c => ?_⟩; intro pp
  obtain ⟨⟨-, has⟩, k⟩ := k turns a b c
  have passes := k sealed alike (noCollision.mono fun _ ⟨kit, i, m⟩ => by exact ⟨⟨kit, i⟩, .inr m⟩) few
  have marks := (of_decide_eq_true copy).2; simp only [List.forall_mem_ofFn_iff] at marks
  have same kit : ((pp.kit kit).room 0).modelKey = ((pp.kit 0).room 0).modelKey := apart.modelFiles (fun j => (read j.1 j.2).1) ⟨kit, 0⟩ ⟨0, 0⟩ (line kit 0) (line 0 0) ((marks 0).2 kit).1
  obtain ⟨⟨w⟩, ⟨s⟩, -⟩ := has.1
  have one {K K' : CommitKey} (e : K = K') (w : K.Weights) (w' : K'.Weights) (v : w.1 = w'.1) : w ≍ w' := by subst e; exact heq_of_eq (Subtype.ext v)
  exact ⟨passes, apart, same, passes.keeper, ⟨(Arch.Proof.placed fun ρ => ⟨⟨ρ.1, Rooms.home (passes.each ρ.1) ρ.2⟩, rfl⟩).choose⟩, has,
    ⟨⟨fun kit => FromKeyed.both (w.1 kit) (s kit), fun i j => one ((same i).trans (same j).symm) _ _ ((w.2 i).trans (w.2 j).symm)⟩⟩⟩
end KL.Arch.OneCopy
namespace KL.Arch
open CommitAndProve.Architecture
variable [Lifetime]
/-- **The rule, for the block that is meant**: the canonical text of the model and the parameters of the commitment; for the constraints these and their own text. -/
theorem ruleOnCommitKeys : (∀ planner rules placings, Split planner (block commitFields) → let X := forASetup planner rules placings
      OneCommitKey X.derive X.argument X.extractor (fun spec par => Passes (X.derive spec par)) (block commitFields)) ∧
    (∀ planner rule placings, OfRooms.Split planner (block commitFields) → let X := forRooms planner rule placings
      OneCommitKey X.derive X.argument X.extractor (fun spec par => OfRooms.Passes (X.derive spec par)) (block commitFields)) ∧
    ∀ planner rule placings, OfKeys.Split planner (OfKeys.block commitFields) → let X := forAnyKeys planner rule placings
      OneCommitKey X.derive X.argument X.extractor (fun spec par => OfKeys.Passes (X.derive spec par)) (OfKeys.block commitFields) :=
  ⟨fun _ rules placings split => oneCommitKey split (block_tellsThePart _) rules placings, fun planner rule placings split => ((OfRooms.overRuns planner rule placings).1 split fun _ _ _ _ _ _ => block_part).1,
    fun planner rule placings split => ((OfKeys.overRuns planner rule placings).1 split fun _ _ _ _ _ _ => OfKeys.block_part).1⟩
end KL.Arch
