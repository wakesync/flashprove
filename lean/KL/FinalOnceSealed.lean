-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSealed.lean: statements 4 and 5 for files that are first sealed under the hash function of the game, under keys for batches and for the one-time files; for one setup and for rooms. After KL/FinalKeyedSealed and FinalKeyedSealedRooms. -/
import KL.FinalOnceDrawn
import KL.FinalOnceRooms
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
/-- Of the first step's result the start shows the bytes. -/
abbrev showsBytes {B : Type} (made : B × Stamps) (files : List ProofFiles) : List ProofFiles × B := (files, made.1)
namespace Provider
variable {setup : Setup} (provider : Provider setup) (sealer : RandomizedOracleAlgorithm Seal) (budget : LinkBudget)
section
variable {safeguard : setup.Safeguard} {weights : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
/-- **The services that first seal their files** and make the indexes of the one-time programs, publish the bytes, and run under them and under keys. -/
def sealedOnceAlone : Service ((keyedBatches setup.Places).also Seal) := provider.aloneBehind (setup.stampingAfter sealer) showsBytes routine
def sealedOnceRenewing : Service ((keyedTurns setup.Places).also Seal) := provider.renewingBehind (setup.stampingAfter sealer) showsBytes budget routine
end
/-- **The simulators** seal and index on answers of their own. -/
def sealedOnceSimulator : ServiceSimulator ((keyedBatches setup.Places).also Seal) (List (Option ℕ) × List ℕ) (List ℕ) := provider.simulatorBehind (setup.stampingAfter sealer) showsBytes
def sealedOnceSimulatorForClients : ServiceSimulator ((keyedBatches setup.Places).also Seal) (List (Option ℕ) × List ℕ) Unit := (provider.sealedOnceSimulator sealer).toldThrough (fun _ => id) fun _ => []
def sealedOnceSimulatorWithLinks : ServiceSimulator ((keyedTurns setup.Places).also Seal) (List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) := provider.simulatorWithLinksBehind (setup.stampingAfter sealer) showsBytes budget
variable (bytes : Seal) (safeguard : setup.Safeguard) (weights : setup.Weights) (hash : Hash)
/-- OnceServed and OnceServedWithLinks, under these bytes. -/
def OnceServedUnder := provider.ServedBy safeguard weights hash (setup.outerUnder bytes) ((setup.sealed bytes).Opens safeguard weights hash)
def OnceServedWithLinksUnder := provider.ServedWithLinksBy budget safeguard weights hash (setup.outerUnder bytes) ((setup.sealed bytes).Opens safeguard weights hash)
end Provider
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (sealer : RandomizedOracleAlgorithm rooms.Seal) (budget : LinkBudget)
def Provider.sealedOnceRenewing (provider : rooms.Provider) {safeguard weights} (routine : Routine provider.toStaff safeguard weights) : Service (rooms.keyedInterface.also rooms.Seal) :=
  provider.renewingBehind (rooms.stampingAfter sealer) showsBytes routine budget
def Staff.sealedOnceSimulator (staff : rooms.Staff) : ServiceSimulator (rooms.keyedInterface.also rooms.Seal) (Option rooms.Places × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  staff.simulatorBehind (rooms.stampingAfter sealer) showsBytes budget
/-- OnceServed, under these bytes. -/
def Provider.OnceServedUnder (provider : rooms.Provider) (bytes : rooms.Seal) (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (hash : Hash) (asked : ServiceView rooms.keyedInterface) : Prop :=
  provider.AsRunBy budget safeguard weights hash (rooms.outerUnder bytes) ((rooms.sealed bytes 0).Opens safeguard weights hash) (asRun asked) ∧ ∀ shown ∈ asked.batches, shown.2.1.1.map provider.standsFor = shown.1
end Rooms

/-! ## Proofs -/

namespace Once.Proof
theorem stepped {B : Type} {sealer : RandomizedOracleAlgorithm B} {make : B → DeterministicOracleAlgorithm Stamps} {h z} (u : z ∈ ((sealer.bind fun b => (make b).asExperimentStep.bind fun made => .done (b, made)).run h).support) :
    z.1 ∈ (sealer.run h).support ∧ z.2 = (make z.1).evaluate h := by
  obtain ⟨b, v, u⟩ := Ride.mem_bind u; obtain ⟨_, w, rfl⟩ := Ride.mem_map_run u
  exact ⟨v, (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ w)⟩
theorem stepFew {B : Type} {sealer : RandomizedOracleAlgorithm B} {make : B → DeterministicOracleAlgorithm Stamps} {a b} (u : sealer.QueryBound a) (v : ∀ x, (make x).asExperimentStep.QueryBound b) :
    (sealer.bind fun x => (make x).asExperimentStep.bind fun made => .done (x, made)).QueryBound (a + b) := ManyProofsKit.qb_bind u fun x => qb_done (v x) _
variable {setup : Setup} (formed : setup.FormedOnce) (sealer : RandomizedOracleAlgorithm Seal)
include formed
theorem bridgedAfter (h) : ∀ z ∈ ((setup.stampingAfter sealer).run.run h).support, (setup.outerUnder z.1).Bridges (setup.sealingUnder ((setup.stampingAfter sealer).bytes z)) ((setup.stampingAfter sealer).stamp z) h := by
  rintro ⟨b, m⟩ u; obtain rfl : m = (setup.outerUnder b).make.evaluate h := (stepped u).2; exact PublicFiles.bridgedUnder b formed h
theorem cheapAfter {asks} (few : sealer.QueryBound asks) : (setup.stampingAfter sealer).run.QueryBound (asks + 2 ^ 42) ∧ ∀ z cs files, (((setup.stampingAfter sealer).stamp z).paste cs files).asExperimentStep.QueryBound (2 ^ 49) :=
  ⟨stepFew few fun b => (PublicFiles.cheapUnder b formed setup.accepted).1, fun z => (PublicFiles.cheapUnder z.1 formed setup.accepted).2 z.2⟩
variable (provider : Provider setup) {safeguard : setup.Safeguard} {weights : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
theorem aloneSealed : HoldsInEveryRun (provider.sealedOnceAlone sealer routine) provider.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h →
    UnderTheSeal (sealer.underRule endRule) (provider.OnceServedUnder · safeguard weights) hash view := by
  have k := aloneBehind (step := setup.stampingAfter sealer) (Y := fun z => setup.outerUnder z.1) (modes := fun z => setup.modesUnder z.1) formed.1 provider routine showsBytes (bridgedAfter formed sealer)
  intro run h view seen finds hash e
  obtain ⟨z, u, p, s, first, m, a, b⟩ := k run h view seen finds hash e
  obtain ⟨_, _, _, _, _, _⟩ := view; cases s; subst e
  exact ⟨run_underRule hash _ ▸ (stepped u).1, first, m, (setup.opens_stamped z.1 z.2 ..).1 a, b⟩
theorem renewingSealed [Lifetime] {budget} (renews : provider.Renews budget) : HoldsInEveryRun (provider.sealedOnceRenewing sealer budget routine) provider.limitsWithLinks fun h view => SearchesFind h → ∀ hash, endRule.on hash = h →
    UnderTheSeal (sealer.underRule endRule) (provider.OnceServedWithLinksUnder budget · safeguard weights) hash view := by
  have k := renewingBehind (step := setup.stampingAfter sealer) (Y := fun z => setup.outerUnder z.1) (modes := fun z => setup.modesUnder z.1) formed.1 provider routine showsBytes (bridgedAfter formed sealer) renews
  intro run h view seen finds hash e
  obtain ⟨z, u, p, s, first, m, a, b⟩ := k run h view seen finds hash e
  obtain ⟨_, _, _, _, _, _⟩ := view; cases s; subst e
  exact ⟨run_underRule hash _ ▸ (stepped u).1, first, m, (setup.opens_stamped z.1 z.2 ..).1 a, b⟩
end Once.Proof
namespace Rooms.Once.Proof
open Final.Once.Proof
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (sealer : RandomizedOracleAlgorithm rooms.Seal)
include formed
theorem bridgedAfter (h) : ∀ z ∈ ((rooms.stampingAfter sealer).run.run h).support, (rooms.outerUnder z.1).Bridges (rooms.sealingUnder ((rooms.stampingAfter sealer).bytes z)) ((rooms.stampingAfter sealer).stamp z) h := by
  rintro ⟨b, m⟩ u; obtain rfl : m = (rooms.outerUnder b).make.evaluate h := (stepped u).2; exact Rooms.bridgedUnder formed h b
theorem cheapAfter {asks} (few : sealer.QueryBound asks) : (rooms.stampingAfter sealer).run.QueryBound (asks + 2 ^ 42) ∧ ∀ z cs files, (((rooms.stampingAfter sealer).stamp z).paste cs files).asExperimentStep.QueryBound (2 ^ 49) :=
  ⟨stepFew few fun b => (cheapUnder formed b).1, fun z => (cheapUnder formed z.1).2 z.2⟩
variable (provider : rooms.Provider) {budget : LinkBudget} {s : rooms.Safeguard} {w : rooms.Weights} (routine : Routine provider.toStaff s w)
omit formed routine in
theorem asRunUnder {bytes made hash view} (k : provider.AsRunBy budget s w hash (rooms.outerUnder bytes) ((rooms.sealed (rooms.stamped bytes made) 0).Opens s w hash) view) : provider.AsRunBy budget s w hash (rooms.outerUnder bytes) ((rooms.sealed bytes 0).Opens s w hash) view :=
  let ⟨first, m, a, b⟩ := k; ⟨first, m, (opens_stamped hash bytes made ..).1 a, b⟩
theorem servesSealed [Lifetime] (picks : provider.PicksBy routine) : HoldsInEveryRun (provider.sealedOnceRenewing sealer budget routine) provider.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h →
    UnderTheSeal (I := rooms.keyedInterface) (sealer.underRule endRule) (provider.OnceServedUnder · budget s w) hash view := by
  have k := servesBehind (step := rooms.stampingAfter sealer) (Y := fun z => rooms.outerUnder z.1) (budget := budget) formed.1 showsBytes (bridgedAfter formed sealer) provider routine picks
  intro run h view seen finds hash e
  obtain ⟨⟨z, u, p, t, a⟩, c⟩ := k run h view seen finds hash e
  obtain ⟨_, _, _, _, _, _⟩ := view; cases t; subst e
  exact ⟨run_underRule hash _ ▸ (stepped u).1, asRunUnder provider a, c⟩
end Rooms.Once.Proof
theorem Once.Proof.sealedAll [Lifetime] {setup : Setup} (formed : setup.FormedOnce) (provider standIn : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights} (sealer : RandomizedOracleAlgorithm Seal) (few : sealer.QueryBound (2 ^ 32)) :
    (let Serves service error := HoldsInEveryRun service provider.limits (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedUnder · safeguard weights)) ∧
        ZeroKnowledgeBy (standIn.sealedOnceSimulator sealer) service (provider.leakWithBits safeguard weights) provider.limits error;
      (∀ routine : Routine setup provider.plans safeguard weights, Serves ((provider.sealedOnceAlone sealer routine).underRule endRule) (keyedHidingError setup)) ∧
      ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys,
        Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceAlone sealer (routines i)) (keyedHidingError setup + if keys.isSome then 1 / 2 ^ 165 else 0)) ∧
    ∀ budget, provider.Renews budget →
      let Serves service error := HoldsInEveryRun service provider.limitsWithLinks (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedWithLinksUnder budget · safeguard weights)) ∧
        ZeroKnowledgeBy (standIn.sealedOnceSimulatorWithLinks sealer budget) service (provider.leakWithLinks safeguard weights) provider.limitsWithLinks error
      (∀ routine : Routine setup provider.plans safeguard weights, Serves ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) (keyedHidingErrorWithLinks setup)) ∧
      ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) keys,
        Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)) (keyedHidingErrorWithLinks setup + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  obtain ⟨a, b⟩ := cheapAfter formed sealer few
  have one (routine : Routine setup provider.plans safeguard weights) := hidesAloneBehind formed.1 provider standIn samePlans routine showsBytes a b
  have more (routine : Routine setup provider.plans safeguard weights) budget := hidesRenewingBehind (budget := budget) formed.1 provider standIn samePlans routine showsBytes a b
  refine ⟨⟨fun routine => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (aloneSealed formed sealer provider routine) (fun _ _ _ => id) run h view seen h rfl,
      ((one routine).underRule endRule_rare).mono' (aloneSmall provider le_rfl le_rfl (by norm_num))⟩,
    fun _ routines keys => drawnClosed provider (more := 2 ^ 32 + 2 ^ 42) (by norm_num) keys (fun _ _ _ => id) fun i => ⟨aloneSealed formed sealer provider _, aloneAsksBehind provider _ formed.1 _ a b (by norm_num), one _⟩⟩, fun budget renews => ?_⟩
  have small := renewingSmall (setup := setup) (more := 2 ^ 32 + 2 ^ 42) renews.2.2.1 (by norm_num)
  exact ⟨fun routine => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (renewingSealed formed sealer provider routine renews) (fun _ _ _ => id) run h view seen h rfl, ((more routine _ renews).underRule endRule_rare).mono' small⟩,
    fun _ routines keys => ⟨keyed_holds keys (fun _ _ _ => id) fun i => renewingSealed formed sealer provider _ renews,
      undrawn (keyed_hides keys (fun i => ⟨renewingAsksBehind provider _ formed.1 _ a b (by norm_num) renews, more (routines i) _ renews⟩) small (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 51) (b := 2 ^ 54) (by omega) (by omega)))⟩⟩

/-! ## The statements -/

namespace Once
variable [Lifetime] {setup : Setup} (formed : setup.FormedOnce) (provider standIn : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard : setup.Safeguard} {weights : setup.Weights} (sealer : RandomizedOracleAlgorithm Seal)
include formed
/-- **Statement 4 for sealed files under keys.** Whatever makes the bytes, clients are served and bit checks answered under them in every run. -/
theorem completenessForSealedFiles (routine : Routine setup provider.plans safeguard weights) :
    HoldsInEveryRun ((provider.sealedOnceAlone sealer routine).underRule endRule) provider.limits (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedUnder · safeguard weights)) ∧ ∀ budget, provider.Renews budget →
    HoldsInEveryRun ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) provider.limitsWithLinks (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedWithLinksUnder budget · safeguard weights)) :=
  ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.aloneSealed formed sealer provider routine) (fun _ _ _ => id) run h view seen h rfl,
    fun _ renews run h view seen => Compiler.Proof.underRule_of_found (Proof.renewingSealed formed sealer provider routine renews) (fun _ _ _ => id) run h view seen h rfl⟩
variable (few : sealer.QueryBound (2 ^ 32))
include samePlans few
/-- **Statement 5 for sealed files under keys**, by the simulators of any stand-in on the same plans. Whatever makes the bytes within 2^32 queries, corrupted clients and the verifier learn these bytes, the places and their leak alone. -/
theorem zeroKnowledgeForSealedFiles (routine : Routine setup provider.plans safeguard weights) : let service := (provider.sealedOnceAlone sealer routine).underRule endRule
    (ZeroKnowledgeBy (standIn.sealedOnceSimulatorForClients sealer) service (provider.clientLeak weights) { provider.limits with parts := 0 } (keyedHidingError setup) ∧
      ZeroKnowledgeBy (standIn.sealedOnceSimulator sealer) service (provider.leakWithBits safeguard weights) provider.limits (keyedHidingError setup)) ∧
    ∀ budget, provider.Renews budget → ZeroKnowledgeBy (standIn.sealedOnceSimulatorWithLinks sealer budget) ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) (provider.leakWithLinks safeguard weights) provider.limitsWithLinks (keyedHidingErrorWithLinks setup) :=
  have all := Proof.sealedAll formed provider standIn samePlans (safeguard := safeguard) (weights := weights) sealer few; have k := (all.1.1 routine).2
  have e : (fun batch => (provider.leakWithBits safeguard weights batch).map fun told => (told.1, ())) = provider.clientLeak weights := funext fun _ => PMF.pure_map ..
  ⟨⟨e ▸ withoutParts (I := (keyedBatches setup.Places).also Seal) (limits := { provider.limits with parts := 0 }) rfl [] fun run =>
    k ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩, k⟩, fun budget renews => ((all.2 budget renews).1 routine).2⟩
variable {count : ℕ} (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights)
/-- **Statements 4 and 5 with a drawn routine and draws from keys**, on first and renewed copies, and on one copy. -/
theorem sealed_drawnRoutine_serves (budget) (renews : provider.Renews budget) (keys) : let service := Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)
    HoldsInEveryRun service provider.limitsWithLinks (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedWithLinksUnder budget · safeguard weights)) ∧
    ZeroKnowledgeBy (standIn.sealedOnceSimulatorWithLinks sealer budget) service (provider.leakWithLinks safeguard weights) provider.limitsWithLinks (keyedHidingErrorWithLinks setup + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ((Proof.sealedAll formed provider standIn samePlans sealer few).2 budget renews).2 _ routines keys
theorem sealed_drawnRoutine_servesOnce (keys) : let service := Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceAlone sealer (routines i)
    HoldsInEveryRun service provider.limits (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedUnder · safeguard weights)) ∧
    ZeroKnowledgeBy (standIn.sealedOnceSimulator sealer) service (provider.leakWithBits safeguard weights) provider.limits (keyedHidingError setup + if keys.isSome then 1 / 2 ^ 165 else 0) :=
  (Proof.sealedAll formed provider standIn samePlans sealer few).1.2 _ routines keys
end Once
/-- **Statements 4 and 5 for sealed rooms under keys**, with a routine that is fixed or drawn, by the simulator of any staff on the same plans. -/
theorem Rooms.Once.sealed_routinesServe [Lifetime] {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) (budget) (renews : provider.Renews budget) {safeguard weights}
    (sealer : RandomizedOracleAlgorithm rooms.Seal) (few : sealer.QueryBound (2 ^ 32)) :
    let Serves service error := HoldsInEveryRun service provider.limits (UnderTheSeal (I := rooms.keyedInterface) (sealer.underRule endRule) (provider.OnceServedUnder · budget safeguard weights)) ∧
      ZeroKnowledgeBy (other.sealedOnceSimulator sealer budget) service (provider.leak safeguard weights) provider.limits error
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine → Serves ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) error) ∧
    ∀ count (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) →
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  obtain ⟨a, b⟩ := Proof.cheapAfter formed sealer few
  have small := Final.Keyed.Proof.smallLinked (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + (2 ^ 32 + 2 ^ 42)) renews.2.1 le_rfl (by omega) (.inr rfl)
  have hides (routine : Routine provider.toStaff safeguard weights) picks := Proof.hidesBehind formed.1 showsBytes a b provider routine picks renews other same
  exact ⟨fun routine picks => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.servesSealed formed sealer provider routine picks) (fun _ _ _ => id) run h view seen h rfl, ((hides routine picks).underRule endRule_rare).mono' small⟩,
    fun _ routines keys picks => ⟨keyed_holds keys (fun _ _ _ => id) fun i => Proof.servesSealed formed sealer provider _ (picks i),
      undrawn (keyed_hides keys (fun i => ⟨Proof.asksBehind formed.1 _ a b provider _ (by norm_num), hides _ (picks i)⟩) small (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 54) (b := 2 ^ 55) (by omega) (by omega)))⟩⟩
end KL.Final
