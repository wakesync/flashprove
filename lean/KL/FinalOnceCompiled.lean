-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceCompiled.lean: statements 4 and 5 under all keys, from the general compiler and from our oracle proof. After KL/FinalIndexed and FinalIndexedOnce. -/
import KL.FinalOnceIndexed
import KL.IopOnceServes
import KL.FinalOnceSlots
import KL.KeyedSetup
noncomputable section
namespace KL
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
theorem Guarded.FormedOnce.counts {p : ℕ} [Big p] {S : Guarded p} (F : S.FormedOnce) (yes : S.passes) (front frame frames) : (S.onces front).Counts (S.indexedLayout front frame) (S.onceLayout frames) (2 ^ 45) := by
  have one g (has : S.hasIndex g) t a s b x y : Spends (((S.stack g).indexOnce (S.stackAt g)).keyed t a s b x y) (2 ^ 45) := by
    let B := (S.stackAt g s).tagged t.1
    obtain ⟨v, e, c, -⟩ := ((F.alike g s has t).1.calm (List.replicate 64 0 ++ a) b (B.seen false B.onceData (samplePoints p x) (readLeaf [1, B.rows - 1] y))).2
    rw [System.onceFrom_eq, List.drop_left' List.length_replicate] at e
    exact (congrArg (Spends · _) ((IndexedIop.Proof.undress_dress ..).symm.trans ((congrArg IndexedIop.Proof.undress e).trans (IndexedIop.Proof.undress_dress ..)))).mpr c.spends
  refine ⟨fun J m => ?_, fun J m => ?_⟩ <;> obtain ⟨has, rfl⟩ := Guarded.onces_is front m <;> have k := (F.1 _ has).positive.2.1
  · exact ⟨⟨⟨Nat.clog_le_of_le_pow k, nofun⟩, k, rfl⟩, ⟨rfl, small_salted (S.model.sizes (Guarded.sides yes).1).1⟩, fun _ _ _ h => (ruleOf_parts (show ruleOf 0 = _ from h)).2, one _ has⟩
  · exact ⟨⟨⟨Nat.clog_le_of_le_pow k, nofun⟩, k, rfl⟩, ⟨rfl, small_salted (S.safe.sizes (Guarded.sides yes).2).1⟩, fun _ _ _ h => (ruleOf_parts (show ruleOf 0 = _ from h)).2, one _ has⟩
namespace Final
namespace PublicFiles
variable (files : PublicFiles) (made : Stamps)
/-- **The oracle proof that holds the one-time words** at the tags of these indexes, and its layout. -/
abbrev heldKernel : Spun HashCore.F128.p128 := let bytes := files.stamped files.own made; files.kernel.named (files.names bytes)
abbrev heldLayout := let bytes := files.stamped files.own made; (files.heldKernel made).indexedLayout bytes.batch.length bytes.indexFrame
end PublicFiles
variable {setup : Setup} (formed : setup.FormedOnce)
namespace Once.Proof
theorem heldBy (U proof made) : setup.onceIop.HeldBy setup.indexedLayout setup.onceLayout U proof made (setup.heldLayout made) := by
  let S := setup.kernel; let n := setup.schedules.describe.length
  have swap {Mode Tag W G V} {modes : Modes (Mode × Tag) W G V} (X : Sealing modes) (D) {a b c d} (e : let H := held modes D; (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (a, b, c, d)) :
      (⟨_, X.over a b c d⟩ : Σ modes : Modes (Mode × Tag) W G V, Sealing modes) = ⟨_, X.held D⟩ := by cases e; rfl
  have k x (e : x = S.ownNames.stamped (S.tagsOf made)) : (⟨_, (S.named x).sealing n setup.indexFrame U proof⟩ : Σ modes : Modes (setup.Places × Tag) setup.Weights setup.Safeguard ℕ, Sealing modes) = ⟨_, (S.sealing n setup.indexFrame U proof).held (S.directOf made)⟩ :=
    e ▸ swap (S.sealing n setup.indexFrame U proof) _ (Spun.heldAt S.ownNames n setup.indexFrame setup.onceFrame made)
  unfold IndexedIop.Onces.HeldBy
  rw [show setup.onceIop.outer setup.indexedLayout setup.onceLayout U proof = S.outer setup.onceFrame n setup.indexFrame U proof from Guarded.onces_eq ..]
  exact (congrArg (Sigma.mk _) (Guarded.indexed_eq ..).2.2).trans (k _ ((PublicFiles.names_stamped ..).trans (congrArg (Names.stamped · _) setup.names_own)))
include formed
theorem direct (made) : let L := setup.heldLayout made; ((setup.heldKernel made).indexed (setup.stamped setup.own made).batch.length).Inlines ∧ L.OneIndex ∧ L.Plain ∧ L.Makes (setup.indexingUnder (setup.stamped setup.own made)) :=
  have F := Spun.formedNamed (setup.names (setup.stamped setup.own made)) formed.1
  ⟨Guarded.Formed.inlines _ F, Guarded.Formed.oneIndex _ _ F, Guarded.Formed.plain F .., fun _ _ => ⟨(Final.Proof.facts setup).2.1.some, rfl, rfl⟩⟩
theorem counted (U proof made) : let L := setup.heldLayout made; let c := setup.kernel.calls
    L.Plain ∧ L.Counts U proof (c / 2) c (2 ^ 47) ∧ L.randomString.length ≤ c / 2 ∧ FewAlg (setup.indexingUnder (setup.stamped setup.own made)).run (c / 2 + 41 * 2 ^ 35 + 4) Any := by
  have F := Spun.formedNamed (setup.names (setup.stamped setup.own made)) formed.1
  obtain ⟨k, short⟩ := Guarded.Formed.counts F (setup.stamped setup.own made).batch.length (setup.stamped setup.own made).indexFrame U proof (Pair.passes_named _ _ (Final.Proof.checked setup.accepted).1.passes)
  replace short := short (Final.Proof.facts setup).2.1
  exact ⟨(direct formed made).2.2.1, k, short, few_le (m := DeterministicOracleAlgorithm) ((IndexedIop.Layout.asks (direct formed made).2.2.1 k).1 _) (Nat.add_le_add_right (Nat.add_le_add_right short _) _)⟩
end Once.Proof
open Final.Proof Keyed.Proof Once.Proof
include formed
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun Sealed.FromTables in
/-- **4 and 5 below classes and the end rule, from the general theorems**, with links, where the searches for work succeed. KL.Final.Once.completeness and zeroKnowledge add these two to the same services. -/
theorem once_servesAsCompiled [Lifetime] (provider standIn : Provider setup) (same : standIn.plans = provider.plans) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) {budget} (renews : provider.Renews budget) (queries bitChecks : ℕ) :
    let adding := Setup.addingBehindLinked setup.stamping fun _ => id; let service := (provider.bareRenewingBehind setup.stamping budget routine).recast adding; let limits := Limits.withLinks ⟨provider.tables.admits, Lifetime.turns, queries, bitChecks⟩
    (HoldsInEveryRun service limits fun h view => SearchesFind h → setup.compiledOnce.Serves (setup.kernel.relation weights) (setup.kernel.IsRight · weights.1 safeguard.1) (fun _ => setup.schedules.slots) h budget
      (setup.taggedKernel.Opens provider.planned (provider.tables.tagged _) (weights, safeguard) h) view) ∧
    ∃ more ≤ queries + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 49, ZeroKnowledgeBy (adding.simulator (ServiceSimulator.after setup.stamping.run fun made table => let bytes := setup.stamped setup.own made
        ((standIn.taggedUnder bytes standIn.tables standIn.trees).linkingSimulator (standIn.renewingUnder bytes standIn.tables standIn.trees) table).within budget)) service (leakWithLinks (setup.kernel.tells provider.tables (weights, safeguard))) limits
      (linkBound budget.links Lifetime.turns more (tier setup.schedules.pair)) := by
  let S := setup.kernel; let B made := setup.stamped setup.own made; let x made := setup.names (B made); let n made := (B made).batch.length
  obtain ⟨c, calls, -⟩ := checked setup.accepted; change S.calls ≤ _ at calls
  obtain ⟨-, ⟨inlines, plain⟩, -⟩ := onceIop_isSound setup formed
  obtain ⟨⟨-, links, -, light, -⟩, -⟩ := links_plain (S := S) (planned provider) renews.1 rfl rfl rfl renews.2.2.2 0 0
  have e : Setup.addingBehindLinked setup.stamping (fun _ => id) = Sealing.behindLinked (.refl _) ℕ (fun made => (setup.heldLayout made).sealing S.bareKinds id) (setup.indexingUnder <| B ·) setup.compiledOnce.stamp fun _ => id := by
    rw [(once_isCompiled setup).1, funext fun made => (Guarded.indexed_eq (setup.heldKernel made) _ _ S.bareKinds id).2.2]; rfl
  have f : setup.stamping.run = setup.compiledOnce.make.asExperimentStep := by rw [(once_isCompiled setup).1]; rfl
  have each made := let ⟨c', p, o⟩ := Spun.readyTagged (x made) (n made) c (plannedAll provider).1 (ownMeets provider routine) formed.1 (plansFree provider)
    (Spun.Own.servesInRuns (S := S.under (x made) (n made)) (provider.somePlaces, someTag) provider.trees c'.passes p.plans (PairLinks.passes_named _ _ links) (Spun.settled c') o p.meets.totals ⟨fun s => (c'.forces s).2.2, c'.blind⟩ p.sizes.2
      (fun b => Pair.toils_named (S := S.atLink.toPair) (x made).bound (x made).guardBound (light b)) budget Lifetime.turns queries bitChecks).both (Keyed.lies Keyed.OneSetup.Proof.onCopies budget _)
  intro adding service limits; simp only [service, adding, Provider.bareRenewingBehind]; rw [e, f]
  refine ⟨(IndexedIop.Onces.completeness (T := Spun.dressedTypes (S.tagged 0) provider.planned) (R := ℕ) (right' := (S.IsRight ·.1 weights.1 safeguard.1)) (a' := (provider.tables.admits ·.1)) (named := .refl _) inlines plain (Once.Proof.heldBy _ _) (direct formed) fun _ _ _ => id).1
      (fun made => provider.taggedUnder (B made) provider.tables provider.trees) (fun made => provider.renewingUnder (B made) provider.tables provider.trees) _ _ (fun _ => Spun.linkedTagged _ _ _ _ _ _ _ _) (fun _ _ => ⟨rfl, rfl, rfl⟩) each, _, ?_,
    (IndexedIop.Onces.zeroKnowledge (R := ℕ) (named := .refl _) (a' := (provider.tables.admits ·.1)) plain (formed.2.1.counts c.passes ..) (counted formed _ _) (fun _ _ _ => id) fun _ _ _ => rfl).1 _ _ fun made => renewedFrom formed provider standIn same routine renews made _ bitChecks⟩
  have := (counted formed S.bareKinds id fun _ => ⟨someTag, [], default, default⟩).2.2.1
  change S.index.pieces.length ≤ S.calls / 2 at this
  rw [show setup.indexedLayout.randomString = S.index.pieces from rfl, Nat.add_assoc, Nat.add_assoc]
  refine le_of_le_of_eq (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ?_) _) (Nat.add_assoc ..).symm <;> simp only [S] at this calls ⊢ <;> omega
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun Sealed.FromTables in
/-- **4 and 5 on one copy, below classes and the end rule**, from the library's completeness and hiding of the oracle proof that holds the words, for the provider's own tables. -/
theorem once_servesFromTheOracleProof (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) (batches queries bitChecks : ℕ) :
    let provers made := provider.taggedUnder (setup.stamped setup.own made) provider.tables setup.kernel.forest; let adding := Setup.addingBehind setup.stamping fun _ => id
    let service := (Service.after setup.stamping.run fun made => (provers made).service (weights, safeguard)).recast adding; let limits : Limits setup.Places := ⟨provider.tables.admits, batches, queries, bitChecks⟩
    (HoldsInEveryRun service limits fun h view => SearchesFind h → setup.compiledOnce.ServesAlone (setup.kernel.relation weights) (setup.kernel.IsRight · weights.1 safeguard.1) (fun _ => setup.schedules.slots) h (setup.indexedLayout.Opens weights safeguard h) view) ∧
    ∃ more ≤ queries + batches * (5 * 2 ^ 47 + 4) + 2 ^ 49, ZeroKnowledgeBy (adding.simulator (provider.bareSimulatorBehind setup.stamping)) service (setup.kernel.tells provider.tables (weights, safeguard)) limits
      (setup.kernel.leakError provider.planned (up provider.plans.tails.count) batches more) := by
  let S := setup.kernel; let B made := setup.stamped setup.own made; let x made := setup.names (B made); let n made := (B made).batch.length; let H := provider.planned; let first := (provider.somePlaces, someTag)
  let A made := S.under (x made) (n made); let W made := (provider.tables.named (x made)).tagged (n made); let U := Guarded.honestKinds (S.tagged 0) H S.bareKinds id
  obtain ⟨c, calls, few⟩ := checked setup.accepted; change S.calls ≤ _ at calls
  obtain ⟨-, ⟨inlines, plain⟩, -⟩ := onceIop_isSound setup formed
  have o : setup.onceIop.outer setup.indexedLayout setup.onceLayout U id = setup.outer := Guarded.onces_eq ..
  have e : Setup.addingBehind setup.stamping (fun _ => id) = Sealing.behind (.refl _) ℕ (fun made => (setup.heldLayout made).sealing U id) (setup.indexingUnder <| B ·) (setup.onceIop.outer setup.indexedLayout setup.onceLayout U id).stamp fun _ => id := by
    rw [o, funext fun made => (Guarded.indexed_eq (setup.heldKernel made) _ _ U id).2.2]; rfl
  have f : setup.stamping.run = (setup.onceIop.outer setup.indexedLayout setup.onceLayout U id).make.asExperimentStep := by rw [o]; rfl
  have ready made : (A made).Vouched _ _ ∧ (A made).Planned H (W made) provider.plans.certs provider.plans.tails := have F := Spun.formedNamed (x made) formed.1
    ⟨Spun.vouched_tagged (c.renamed ..) F.free F.none, ((plannedAll provider).1.named _).tagged F.free (plansFree provider)⟩
  have served made := have c' := (ready made).1; have k := (ready made).2; have yes := c'.passes
    IndexedIop.Layout.served_ofIop (L := setup.heldLayout made) (U := U) (proof := id) (relation := S.relation weights) (right := (S.IsRight · weights.1 safeguard.1)) (a := provider.tables.admits) (provers := (A made).workers H (W made) S.bareKinds id id) (laws := (A made).customs H (W made) S.bareKinds id id first)
      (draws := (A made).even H (W made) S.bareKinds id id first) (trees := S.forest) (leaves := 2 ^ 35) (provider.renewingUnder (B made) provider.tables S.forest) (fun _ => rfl) (fun _ => rfl)
      ((A made).complete H (W made) S.bareKinds id id first yes k.plans (Spun.settled c') k.meets ⟨fun s => (c'.forces s).2.2, c'.blind⟩ (weights, safeguard)) (fun _ _ _ y slot lt => (y slot lt).2)
      (fun m r tape texts => ⟨rfl, fun slot le => ⟨(A made).fitsFound H (W made) S.bareKinds id id yes k.sizes.2 m _ r tape texts slot le, writeLeaf_length _ _⟩⟩) (fun _ => ⟨k.sizes.1, few⟩) rfl ⟨fun _ => trivial, fun _ _ => trivial⟩
      ⟨provider.somePlaces, someTag, (provider.admits ..).2 (@Keyed.OneSetup.Proof.idle Lifetime.shortest _ _), inferInstance⟩
      (fun _ _ _ _ _ a e r => Spun.reportIsRight (S := A made) (H := H) (W := W made) (x := (weights, safeguard)) yes k.plans k.meets ⟨fun s => (c'.forces s).2.2, c'.blind⟩ a e r) batches queries bitChecks
  have hidden made q := have c' := (ready made).1; have k := (ready made).2; have yes := c'.passes
    IndexedIop.Layout.hidden_ofIop (L := setup.heldLayout made) (U := U) (proof := id) (provers := ((A made).customs H (W made) S.bareKinds id id first).honest) (draws := (A made).even H (W made) S.bareKinds id id first) (bounds := ⟨H.opens, H.serves, H.spare, up provider.plans.tails.count, (A made).guess H⟩)
      ((A made).hides H (W made) S.bareKinds id id first yes k.plans k.meets ((A made).seldom H (W made) S.bareKinds id id first yes k.plans (Spun.settled c') k.meets k.hopes k.overflow)) rfl ((A made).noGuess H (W made) S.bareKinds id id first yes k.plans k.meets _)
      ((A made).setApart H (W made) S.bareKinds id id first yes) ((A made).cladSmall H (W made) S.bareKinds id id first yes k.sizes.1 _) ((A made).cladWithin H (W made) S.bareKinds id id first yes) (weights, safeguard) trivial (2 ^ 42) batches q bitChecks
  intro provers adding service limits; simp only [service, adding, Provider.bareSimulatorBehind]; rw [e, f]
  refine ⟨(IndexedIop.Onces.completeness (T := Spun.dressedTypes (S.tagged 0) H) (R := ℕ) (right' := (S.IsRight ·.1 weights.1 safeguard.1)) (a' := (provider.tables.admits ·.1)) (named := .refl _) (Opens := setup.indexedLayout.Opens weights safeguard) (x := (weights, safeguard)) (Good := SearchesFind) inlines plain (Once.Proof.heldBy _ _) (direct formed) fun _ _ _ => id).2
      provers (fun made => provider.renewingUnder (B made) provider.tables S.forest) _ (fun _ => Spun.linkedTagged _ _ _ _ _ _ _ _) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun made => by exact served made), _, ?_,
    (IndexedIop.Onces.zeroKnowledge (R := ℕ) (named := .refl _) (a' := (provider.tables.admits ·.1)) (leak := fun batch => S.tells provider.tables (weights, safeguard) ⟨batch.mode.1, batch.members⟩) plain (formed.2.1.counts c.passes ..) (counted formed _ _) (fun _ _ _ => id) fun _ _ _ => rfl).2 _ _ fun made => by exact hidden made _⟩
  have := (counted formed S.bareKinds id fun _ => ⟨someTag, [], default, default⟩).2.2.1
  change S.index.pieces.length ≤ S.calls / 2 at this
  rw [show setup.indexedLayout.randomString = S.index.pieces from rfl, Nat.add_assoc, Nat.add_assoc]
  refine le_of_le_of_eq (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ?_) _) (Nat.add_assoc ..).symm <;> simp only [S] at this calls ⊢ <;> omega
end Final
end KL
