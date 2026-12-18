-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSixSealed.lean: statement 6 on requests with bits, for files that are first sealed under the hash function of the game: one setup, rooms and kits. -/
import KL.FinalSixKits
import KL.FinalRequestAny
import KL.FinalOnceSetsSealed
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Bits
open OnRequest (Request Verifier)
open scoped ENNReal Classical
/-- The verifier makes the bytes itself, and checks under them. -/
def sealingFirst {A B Key Proof : Type} (sealer : DeterministicOracleAlgorithm B) (key : Proof → Key) (under : B → Commitment × A → Request → Proof → DeterministicOracleAlgorithm Bool) : Verifier A :=
  ⟨Key, Proof, key, fun told request proof => do under (← sealer) told request proof⟩
/-- The service makes them as they are, and goes on under the rule that ends a search for work. -/
def sealedFirst {I : Interface} {B Y M P F : Type} (sealer : DeterministicOracleAlgorithm B) (next : B → RandomizedOracleAlgorithm Y) (adding : Recast (I.also Y) M P F) (provers : Y → Service I) : Service ((I.also Y).as M P F) :=
  let service first := ((Service.after first provers).recast adding).underRule endRule
  (service (sealer.asExperimentStep.bind next)).restart (sealer.asExperimentStep.bind fun bytes => (service (next bytes)).start)
section
variable {setup : Setup} (provider : Provider setup) (sealer : DeterministicOracleAlgorithm Picked) {X Z : Type} (P : Placing setup.Places X Z) (routines : provider.RoutinesForAll)
def Setup.sealedRequestVerifier (setup : Setup) : Verifier := sealingFirst sealer (fun proof : setup.KeyedProof × Bytes => proof.1.1.1)
  fun picked => (((setup.outerUnder picked.seal).verifier fun _ => setup.allows).underRule endRule).verify
def Setup.sealedSafeguardExtractor (setup : Setup) (commitment : Commitment) (log : QueryLog) : Option setup.Safeguard :=
  if found : ∃ safeguard : setup.Safeguard, ∃ picked : Picked, safeguard.1 ∈ (picked.safeguard commitment log).map (·.1) then some found.choose else none
/-- **The argument.** -/
def Provider.sealedArgumentOn := setup.sealing.withBits someTag P (testing (setup.sealedRequestVerifier sealer) P.request fun _ _ => True) (Proof.facts setup).2.1.some fun secrets =>
  let step := setup.stampingAfter (bytesOf sealer)
  (sealedFirst sealer (fun picked => (setup.stampingAfter (.done picked.seal)).run) (Setup.addingBehind step fun _ => id) fun made => (provider.taggedUnder (step.bytes made) (routines secrets).tables setup.kernel.forest).service secrets :)
end
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff} (sealer : DeterministicOracleAlgorithm rooms.Seal) {X Z : Type} (P : Placing rooms.Places X Z) (budget : LinkBudget) (routines : staff.RoutinesForAll)
def requestVerifierUnder (bytes : rooms.Seal) : Verifier := ((rooms.outerUnder bytes).verifier fun places => (rooms.setup places.1).allows).underRule endRule
def sealedRequestVerifier : Verifier := sealingFirst sealer (fun proof : rooms.KeyedProof × Bytes => proof.1.1.1) (requestVerifierUnder · |>.verify)
abbrev sealedSafeguardExtractor (rooms : Rooms kinds) : Commitment → QueryLog → Option rooms.Safeguard := (rooms.setup 0).sealedSafeguardExtractor
def sealedArgumentOn := rooms.sealing.withBitsOnCopies someTag P .plain (testing (sealedRequestVerifier sealer) P.request fun x places => places.1 = (P.key x).1) budget.links fun secrets =>
  let step := rooms.stampingAfter sealer.asExperimentStep
  (sealedFirst sealer (fun bytes => (rooms.stampingAfter (.done bytes)).run) (addingBehindLinked step fun _ => id) fun made => (routines secrets).bareUnder (step.bytes made) budget :)
end Rooms
namespace Beside
variable {J : Beside} (sealer : DeterministicOracleAlgorithm J.Seal) {X : Type} (P : Placing (Sets.Places J.sets) X Unit)
def sealedRequestVerifier : Verifier (Fin (J.last + 1) → Commitment) := sealingFirst sealer (fun proof : Σ kit, (J.sets kit).KeyedProof × Bytes => (⟨proof.1, proof.2.1.1.1⟩ : Sets.Places J.sets))
  fun bytes => (Verifier.among fun kit => Rooms.requestVerifierUnder (bytes.1 kit)).verify
def sealedSafeguards (J : Beside) (told : Fin (J.last + 1) → Commitment) (log : QueryLog) : Option (∀ kit, Option (J.sets kit).Safeguard) := some fun kit => (J.sets kit).sealedSafeguardExtractor (told kit) log
def Teams.sealedArgumentOn (teams : J.Teams) := Kits.withBits someTag (J.sets · |>.sealing) P allCommitments (J.site · |>.budget.links) (testing (sealedRequestVerifier sealer) P.request (InItsRoom P)) fun secrets =>
  (sealedFirst sealer (fun bytes => makingAfter (.done bytes)) (behind (fun y => stamped y.1 y.2) stampsUnder fun _ => id) fun y => Routines.besideTagged (J := J.runBy (teams secrets).2.others) (teams secrets).2.routines (stamped y.1 y.2) :)
end Beside

/-! ## Proofs -/

namespace Six
theorem soundSealing {A B W S W' S' : Type} {U V : Verifier A} {e : Commitment → QueryLog → Option W'} {e' : A → QueryLog → Option S'} {H' ε} (k : V.Sound e e' H' ε) {sealer : DeterministicOracleAlgorithm B} {n} (few : sealer.asExperimentStep.QueryBound n)
    (move : B → U.Proof → V.Proof) {d : Commitment → QueryLog → Option W} {d' : A → QueryLog → Option S} {H} (gives : ∀ h c r π, (U.verify c r π).evaluate h = true → let π' := move (sealer.evaluate h) π
      (V.verify c r π').evaluate h = true ∧ ∀ log, ∀ w ∈ e c.1 log, ∀ s ∈ e' c.2 log, H' (V.key π') w s r → ∃ w ∈ d c.1 log, ∃ s ∈ d' c.2 log, H (U.key π) w s r) : U.Sound d d' H fun q => ε (q + n) := fun a b St c bc p bp => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((k a (b + n) St c bc (fun s => (p s).bind fun y => sealer.asExperimentStep.bind fun x => .done (y.1, move x y.2))
    fun s => ManyProofsKit.qb_bind (bp s) fun _ => queryBound_map _ _ _ few).trans_eq (by rw [← Nat.add_assoc]))
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  exact Bond.ep_bind_le fun x => Bond.ep_bind_le fun y => ManyProofsKit.ep_pure_le fun ⟨yes, no⟩ => let ⟨u, v⟩ := gives h _ _ _ yes; ⟨u, fun ⟨w, a, s, b, c⟩ => no (v _ w a s b c)⟩
theorem sameGuard {setup : Setup} {x : Picked} {c log s} (m : s ∈ x.safeguard c log) (t : setup.Safeguard) (e : t.1 = s.1) : t ∈ setup.sealedSafeguardExtractor c log := by
  have found : ∃ safeguard : setup.Safeguard, ∃ y : Picked, safeguard.1 ∈ (y.safeguard c log).map (·.1) := ⟨t, x, e ▸ congrArg _ m⟩
  obtain ⟨y, u⟩ := found.choose_spec; obtain ⟨s', u, z⟩ := Option.map_eq_some_iff.1 u
  obtain ⟨p, a⟩ := Option.ite_none_right_eq_some.1 m; obtain ⟨q, b⟩ := Option.ite_none_right_eq_some.1 u; have n := p.one q
  exact (dif_pos found).trans (congrArg some (Subtype.ext (z.symm.trans ((Proof.sameVector n.2.1 n.1 a b).symm.trans e.symm))))
section
variable {I : Interface} {B Y M P F : Type} {sealer : DeterministicOracleAlgorithm B} {next : B → RandomizedOracleAlgorithm Y} {adding : Recast (I.also Y) M P F} {provers : Y → Service I}
theorem evenSealed {n ask who renews} {budget : Fin n → LinkBudget} (k : ∀ b, (((Service.after (next b) provers).recast adding).underRule endRule).Even ask who renews budget) : (sealedFirst sealer next adding provers).Even ask who renews budget :=
  Service.EvenFrom.restart sealer k
theorem holdsSealed {limits} {Q : B → Hash → _ → Prop} (k : ∀ b, HoldsInEveryRun (((Service.after (next b) provers).recast adding).underRule endRule) limits (Q b)) : HoldsInEveryRun (sealedFirst sealer next adding provers) limits fun h => Q (sealer.evaluate h) h :=
  holds_restart (G := fun _ => True) sealer (fun _ => trivial) fun b _ => k b
theorem hidesSealed {A C} {sim : ServiceSimulator _ A C} {leak limits ε first} (same : ∀ h, RandomizedOracleAlgorithm.run h first = (next (sealer.evaluate h)).run h) (zk : ZeroKnowledgeBy sim ((Service.after first provers).recast adding) leak limits ε) :
    ZeroKnowledgeBy sim (sealedFirst sealer next adding provers) leak limits (ε + 1 / 2 ^ 250) := by
  refine hides_restart (s := (Service.after first provers).recast adding) (start := sealer.asExperimentStep.bind fun b => ((Service.after (next b) provers).recast adding).start.underRule endRule) endRule_rare (fun h e => ?_) zk
  rw [Ride.run_bind, Ride.run_step, PMF.pure_bind]; erw [run_underRule]; rw [e]
  simp only [Service.recast, Service.after, Ride.run_bind, same]
theorem passesSealed {A K Pf X} {key : Pf → K} {under : B → Commitment × A → Request → Pf → DeterministicOracleAlgorithm Bool} {request : X → Request} {test h c x π} (yes : test x (key π))
    (k : (under (sealer.evaluate h) c (request x) π).evaluate h = true) : (testing (sealingFirst sealer key under) request test c x π).run h = PMF.pure true :=
  (runs ..).trans (congrArg _ (Bool.and_eq_true_iff.2 ⟨@decide_eq_true _ (_) yes, (evaluate_bind ..).trans k⟩))
end
theorem requestUnder_eq (files : PublicFiles) (bytes told r) (π : files.KeyedProof) (y) : (((files.outerUnder bytes).verifier fun _ => files.allows).underRule endRule).verify told r (π, y) =
    (files.sealed bytes).requestVerifier.verify told r (((PublicFiles.Places.sealed π.1.1 bytes, π.1.2), π.2), y) := by obtain ⟨_, _, _ | _⟩ := files <;> rfl
theorem roomUnder_eq {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (bytes told r) (π : rooms.KeyedProof) (y) : (Rooms.requestVerifierUnder bytes).verify told r (π, y) =
    ((rooms.setup π.1.1.1).sealed (bytes.at π.1.1.1)).requestVerifier.verify told r (((PublicFiles.Places.sealed π.1.1.2 (bytes.at π.1.1.1), π.1.2), π.2), y) := by
  refine .trans ?_ (requestUnder_eq _ _ told r ((π.1.1.2, π.1.2), π.2) y)
  simp only [Rooms.requestVerifierUnder, Verifier.underRule, Outer.verifier, Outer.verifyRequest]
  rw [Rooms.Once.Proof.batchUnder formed]; rfl
attribute [local irreducible] Outer.verifyRequest
theorem soundSealed {setup : Setup} (unlisted : setup.Unlisted) {sealer : DeterministicOracleAlgorithm Picked} {n} (few : sealer.asExperimentStep.QueryBound n) (ties : setup.OnceTies sealer) :
    (setup.sealedRequestVerifier sealer).Sound setup.sealedExtractor setup.sealedSafeguardExtractor (fun _ => setup.Holds) fun q => Keyed.errorForAnyFiles (q + n) 1 := by
  let files (x : Picked) (e : x.setup = setup ∧ x.files.FormedOnce) (π : setup.KeyedProof × Bytes) : OnRequests.verifierOfAnyFiles.Proof :=
    ⟨⟨x, e.2, Once.Proof.unlistedAt (e.1 ▸ unlisted)⟩, ((PublicFiles.Places.sealed (files := x.setup) (e.1 ▸ π.1.1.1) x.seal, π.1.1.2), π.1.2), π.2⟩
  refine soundSealing (OnRequests.soundnessForAnyFiles _ (by simp)).one few (fun x π => if e : _ then files x e π else files _ (ties blake2b).1 π) fun h c r π yes => ?_
  obtain ⟨e, tied⟩ := ties h
  replace yes := (congrArg (·.evaluate h) (requestUnder_eq _ _ c r π.1 π.2)).symm.trans ((evaluate_bind ..).symm.trans yes)
  rw [dif_pos e]
  generalize sealer.evaluate h = x at *; obtain ⟨rfl, e⟩ := e
  refine ⟨by simp only [files, evaluate_bind, evaluate_pure, tied, Bool.true_and]; exact yes, ?_⟩
  rintro log _ ⟨⟩ _ ⟨⟩ ⟨w, m, s, m', v⟩
  have found : ∃ weights : x.setup.Weights, ∃ y : Picked, y.setup = x.setup ∧ weights.1 ∈ (y.weights c.1 log).map (·.1) := ⟨w, x, rfl, congrArg _ m⟩
  obtain ⟨y, -, u⟩ := found.choose_spec; obtain ⟨w', u, z⟩ := Option.map_eq_some_iff.1 u
  exact ⟨_, dif_pos found, s, sameGuard m' s rfl, Subtype.ext ((anyFiles_oneClaim x y w m w' u).2.1.trans z) ▸ v⟩
theorem guardIn {kinds} {rooms : Rooms kinds} {x : Picked} {i} (e : x.setup = rooms.setup i) {c log s} (m : s ∈ x.safeguard c log) : ∃ t ∈ rooms.sealedSafeguardExtractor c log, s.1 = t.1 := by
  obtain ⟨_, _⟩ := x; cases e
  have e := (rooms.alike i).secrets (rooms.settings i) false false
  exact ⟨⟨s.1, (congrArg (clip · _) e.1.2).symm.trans s.2.1, (congrFun e.2.2 _).mp s.2.2⟩, sameGuard m _ rfl, rfl⟩
theorem soundSealedRooms {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (unlisted : ∀ room, (rooms.setup room).Unlisted) {sealer : DeterministicOracleAlgorithm rooms.Seal} {n} (few : sealer.asExperimentStep.QueryBound n) (ties : Rooms.OnceTies sealer) :
    (Rooms.sealedRequestVerifier sealer).Sound rooms.sealedExtractor rooms.sealedSafeguardExtractor rooms.Holds fun q => Keyed.errorForAnyFiles (q + n) 1 := by
  obtain ⟨pick, given⟩ := ties
  have ties h i := let ⟨a, b, c, d⟩ := given h i; And.intro (And.intro a (d (formed.2 i).1)) (And.intro b c)
  let files (x : Picked) (π : rooms.KeyedProof × Bytes) (e : x.setup = rooms.setup π.1.1.1.1 ∧ x.files.FormedOnce) : OnRequests.verifierOfAnyFiles.Proof :=
    ⟨⟨x, e.2, Once.Proof.unlistedAt (e.1 ▸ unlisted _)⟩, ((PublicFiles.Places.sealed (files := x.setup) (e.1 ▸ π.1.1.1.2) x.seal, π.1.1.2), π.1.2), π.2⟩
  refine soundSealing (OnRequests.soundnessForAnyFiles _ (by simp)).one few (fun x π => if e : _ then files (pick x π.1.1.1.1) π e else files _ π (ties blake2b _).1) fun h c r ⟨⟨⟨⟨i, y⟩, tag⟩, π⟩, o⟩ yes => ?_
  obtain ⟨e, z, tied⟩ := ties h i
  replace yes := (congrArg (·.evaluate h) (roomUnder_eq formed _ c r ((⟨i, y⟩, tag), π) o)).symm.trans ((evaluate_bind ..).symm.trans yes)
  rw [dif_pos e]; dsimp only at yes; rw [← z] at yes
  generalize pick (sealer.evaluate h) i = x at *
  have guard {c log s} := guardIn (c := c) (log := log) (s := s) e.1
  obtain ⟨one, _⟩ := x; obtain ⟨⟨⟩, e⟩ := e
  refine ⟨by simp only [files, evaluate_bind, evaluate_pure, tied, Bool.true_and]; exact yes, ?_⟩
  rintro log _ ⟨⟩ _ ⟨⟩ ⟨w, m, s, m', v⟩
  have e := (rooms.alike i).secrets (rooms.settings i) false false
  have found : ∃ weights : rooms.Weights, ∃ y : Picked, (∃ room, y.setup = rooms.setup room) ∧ weights.1 ∈ (y.weights c.1 log).map (·.1) :=
    ⟨⟨w.1, (congrArg (clip · _) e.1.1).symm.trans w.2.1, (congrFun e.2.1 _).mp w.2.2⟩, _, ⟨i, rfl⟩, congrArg _ m⟩
  obtain ⟨y, -, u⟩ := found.choose_spec; obtain ⟨w', u, z⟩ := Option.map_eq_some_iff.1 u; obtain ⟨t, a, b⟩ := guard m'
  obtain rfl : w = found.choose.at i := Subtype.ext ((anyFiles_oneClaim _ y w m w' u).2.1.trans z); obtain rfl : s = t.at i := Subtype.ext b
  exact ⟨_, dif_pos found, t, a, v.1, Rooms.Proof.valid (i := i) v.2.1, v.2.2⟩
theorem soundSealedKits {J : Beside} (one : Sets.OneFrame J.sets) (formed : J.FormedOnce) (unlisted : ∀ kit room, ((J.sets kit).setup room).Unlisted) {sealer : DeterministicOracleAlgorithm J.Seal} {n} (few : sealer.asExperimentStep.QueryBound n)
    (ties : Sets.OnceTies (Beside.bare sealer)) : (Beside.sealedRequestVerifier sealer).Sound (Sets.sealedExtractor J.sets) J.sealedSafeguards (Sets.Holds J.sets) fun q => OnRequests.errorForBrought J.last (q + n) 1 := by
  obtain ⟨pick, given⟩ := ties
  have ties h j i := let ⟨a, b, c, d⟩ := given h j i; And.intro (And.intro a (d ((formed j).2 i).1)) (And.intro b c)
  let V := Verifier.among fun _ : Fin (J.last + 1) => OnRequests.verifierOfAnyFiles
  have k : V.SoundForMany (fun c log => some fun x : Picked => x.weights c log) (fun c log => some fun kit (x : Picked) => x.safeguard (c kit) log) (fun key w s => OnRequests.HoldsUnder key.2.1.1 w (s key.1)) ([·]) (OnRequests.errorForBrought J.last) :=
    OnRequests.Proof.brought (by simp) List.ofFn (fun _ => List.length_ofFn.le) V (fun c π => (c.1, c.2 π.1)) (fun _ _ => ⟨.head _, .tail _ (List.mem_ofFn.2 ⟨_, rfl⟩)⟩) (fun π => (.inl ⟨π.2.1, π.2.2.1⟩, π.2.2.2)) (·.2.1.1.files.allows) (fun _ => rfl) (fun _ _ _ => rfl)
      fun _ _ _ _ k => ⟨_, rfl, _, rfl, k⟩
  let files (x : Picked) (π : Σ kit, (J.sets kit).KeyedProof × Bytes) (e : x.setup = (J.sets π.1).setup π.2.1.1.1.1 ∧ x.files.FormedOnce) : V.Proof :=
    ⟨π.1, ⟨x, e.2, Once.Proof.unlistedAt (e.1 ▸ unlisted _ _)⟩, ((PublicFiles.Places.sealed (files := x.setup) (e.1 ▸ π.2.1.1.1.2) x.seal, π.2.1.1.2), π.2.1.2), π.2.2⟩
  refine soundSealing k.one few (fun x π => if e : _ then files (pick x.1 π.1 π.2.1.1.1.1) π e else files _ π (ties blake2b _ _).1) fun h c r ⟨j, ⟨⟨⟨i, y⟩, tag⟩, π⟩, o⟩ yes => ?_
  obtain ⟨e, z, tied⟩ := ties h j i
  rw [show (Beside.bare sealer).evaluate h = (sealer.evaluate h).1 from evaluate_bind ..] at e z tied
  replace yes := (congrArg (·.evaluate h) (roomUnder_eq (formed j) _ (c.1, c.2 j) r ((⟨i, y⟩, tag), π) o)).symm.trans ((evaluate_bind ..).symm.trans yes)
  rw [dif_pos e]; dsimp only at yes; rw [← z] at yes
  generalize pick (sealer.evaluate h).1 j i = x at *
  have guard {c log s} := guardIn (c := c) (log := log) (s := s) e.1; have model {c log w} := Sets.Proof.picks (c := c) (log := log) (w := w) one e.1
  obtain ⟨_, _⟩ := x; obtain ⟨⟨⟩, e⟩ := e
  refine ⟨by simp only [V, files, evaluate_bind, evaluate_pure, tied, Bool.true_and]; exact yes, ?_⟩
  rintro log _ ⟨⟩ _ ⟨⟩ ⟨w, m, s, m', v⟩
  obtain ⟨all, a, b, valid⟩ := model m; obtain ⟨t, a', b'⟩ := guard m'
  obtain rfl : w = (all.1 j).at i := Subtype.ext b; obtain rfl : s = t.at i := Subtype.ext b'
  exact ⟨all, a, _, rfl, valid _ _ v.2.1, t, a', v.1, Rooms.Proof.valid (i := i) v.2.1, v.2.2⟩
theorem stepped {B : Type} {make : B → DeterministicOracleAlgorithm Stamps} {b h z} (u : z ∈ (((RandomizedOracleAlgorithm.done b).bind fun b => (make b).asExperimentStep.bind fun m => .done (b, m)).run h).support) : z.1 = b := by
  obtain ⟨_, -, rfl⟩ := Ride.mem_map_run u; rfl
end Six

/-! ## The statements -/

attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy HoldsInEveryRun Outer.verifyRequest
/-- **6 for sealed files**: binding at the error for any files, with the sealer's queries counted. -/
theorem OnRequests.isCommitAndProveArgumentForSealedFiles {setup : Setup} (formed : setup.FormedOnce) (provider standIn : Provider setup) (samePlans : standIn.plans = provider.plans) (unlisted : setup.Unlisted) (routines : provider.RoutinesForAll)
    (sealer : DeterministicOracleAlgorithm Picked) {asks} (few : sealer.asExperimentStep.QueryBound asks) (small : asks ≤ 2 ^ 32) (ties : setup.OnceTies sealer) : let P := Placing.alone (fun _ => provider.somePlaces) id fun _ => 0
    IsZKCPArgWith setup.requestRelation (provider.sealedArgumentOn sealer P routines) (bothExtracted setup.sealedExtractor setup.sealedSafeguardExtractor fun _ => ()) (standIn.simulatorOn (setup.stampingAfter (bytesOf sealer)) P formed.1) 0
      (fun committerQueries proverQueries => Keyed.errorForAnyFiles (committerQueries + proverQueries + asks) 1) (withOpenings (keyedHidingError setup) provider.batchLimit) := by
  intro P
  have seated i x (k : setup.requestRelation.rel i x ()) : Six.Seated P i x () := ⟨k, rfl, provider.takesAnyOne _ _ k.2.1.1⟩
  obtain ⟨a, b⟩ := Once.Proof.cheapAfter formed (bytesOf sealer) (qb_done few _)
  refine ⟨?_, Six.binds (Six.soundSealed unlisted few ties) (fun _ _ => True) rfl fun _ _ _ _ k _ => k, fun i E valid => ?_⟩
  · have k i := Six.holdsSealed (sealer := sealer) (next := fun picked => (setup.stampingAfter (.done picked.seal)).run) (adding := Setup.addingBehind (setup.stampingAfter (bytesOf sealer)) fun _ => id)
      (provers := fun made => (provider.taggedUnder ((setup.stampingAfter (bytesOf sealer)).bytes made) (routines i).tables setup.kernel.forest).service i) fun y => Six.servesAlone (step := setup.stampingAfter (.done y.seal)) formed.1 provider routines (Once.Proof.bridgedAfter formed _) i
    refine Sealing.completeWithBits (Y := fun z : Seal × Stamps => setup.outerUnder z.1) (G := fun h z => z ∈ ((setup.stampingAfter (.done (sealer.evaluate h).seal)).run.run (endRule.on h)).support) (fun i x _ ok => (seated i x ok).fits provider)
      (fun h z u c x π _ _ k => Six.passesSealed trivial ?_) ⟨Nat.one_pos, le_rfl⟩ k
    obtain ⟨y, m⟩ := z; obtain rfl : y = _ := Six.stepped (make := (setup.outerUnder · |>.make)) u
    exact (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 k)
  obtain ⟨ε, zk, le⟩ := Six.hidesAlone (step := setup.stampingAfter (bytesOf sealer)) formed.1 provider standIn samePlans routines a b (by omega) i
  have most : provider.batchLimit ≤ 2 ^ 15 := min_le_right ..
  refine Sealing.hidesWithBits (leak := setup.kernel.tells provider.tables i) (admits := fun _ => provider.tables.admits) (Six.tellsInOrder _ i) (fun v x z e => (seated i x (valid v x z e)).told provider) _
    (fun _ => Six.evenSealed fun y => Six.evenAloneAt (step := setup.stampingAfter (.done y.seal)) provider routines i _) (by omega)
    (Six.hidesSealed (fun h => by simp only [PublicFiles.stampingAfter, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run]) zk) fun q N => ?_
  unfold withOpenings; split_ifs with y; exacts [.inr ⟨y.symm, add_le_add le (Six.price (by omega))⟩, .inl rfl]
namespace Rooms.OnRequests
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (unlisted : ∀ room, (rooms.setup room).Unlisted) (staff : rooms.Staff) (routines : staff.RoutinesForAll)
  (seat) (seats : staff.Seats seat) (sealer : DeterministicOracleAlgorithm rooms.Seal) {asks} (few : sealer.asExperimentStep.QueryBound asks) (small : asks ≤ 2 ^ 32) (ties : OnceTies sealer)
include formed unlisted seats few small ties
theorem Proof.sealed {X} (request : X → Request) (copy) {budget : LinkBudget} (renews : staff.Renews budget) (serves : 0 < budget.batches) : let P := Placing.alone (seatOf seat <| request ·) request copy
    let R := rooms.requestRelation P.key request; let A := sealedArgumentOn sealer P budget routines; let S := staff.simulatorOn (rooms.stampingAfter sealer.asExperimentStep) P budget formed.1
    HasCompletenessError R A 0 ∧ HasIndexBindingWith R A (bothExtracted rooms.sealedExtractor rooms.sealedSafeguardExtractor fun _ => ()) (fun a b => Final.Keyed.errorForAnyFiles (a + b + asks) 1) ∧
    ∀ i (E : ViewEnv 256 _ X Unit _), E.IsValid R i → ((P.copy = fun _ => 0) → budget.links = 0 → PrivacyFor R A S (withOpenings (1 / 2 ^ 146) (min budget.batches (2 ^ 15))) i E) ∧
      ∀ [Lifetime], (∀ v x z, E v = some (x, z) → InTurns (fun _ => (0 : Fin 1)) P.copy (fun _ => budget) v.sessions x) → PrivacyFor R A S (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) i E := by
  intro P R A S
  have good i x z (k : R.rel i x z) := Six.seatedInRoom (P := P) (z := z) seats routines rfl k rfl id
  obtain ⟨a, b⟩ := Once.Proof.cheapAfter formed _ few
  refine ⟨?_, Six.binds (Six.soundSealedRooms formed unlisted few ties) (fun x places => places.1 = (P.key x).1) rfl fun w s x key k e => (congrFun₃ (Six.sameRoom e) ..).mp k, fun i E valid => ?_⟩
  · have k i := Six.holdsSealed (sealer := sealer) (next := fun bytes => (rooms.stampingAfter (.done bytes)).run) (adding := addingBehindLinked (rooms.stampingAfter sealer.asExperimentStep) fun _ => id)
      (provers := fun made => (routines i).bareUnder ((rooms.stampingAfter sealer.asExperimentStep).bytes made) budget) fun y => Six.servesRooms (step := rooms.stampingAfter (.done y)) formed.1 routines (Once.Proof.bridgedAfter formed _) i (budget.links + 1)
    refine Sealing.completeOnCopies (Y := fun z : rooms.Seal × Stamps => rooms.outerUnder z.1) (G := fun h z _ => z ∈ ((rooms.stampingAfter (.done (sealer.evaluate h))).run.run (endRule.on h)).support)
      (fun i x z ok => Six.InRoom.fits (T := fun i => Rooms.Proof.adopting (routines i)) (good i x z ok)) (fun h z c u x π _ e k => Six.passesSealed (congrArg (·.1) e) ?_) serves ⟨Nat.lt_succ_self _, le_rfl⟩ k
    obtain ⟨y, m⟩ := z; obtain rfl : y = _ := Six.stepped (make := (rooms.outerUnder · |>.make)) u
    exact (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 k)
  exact Six.roomsHide (more := asks + 2 ^ 42) _ (by omega) renews.2.1 (Six.evenSealed fun y => Six.evenRooms (step := rooms.stampingAfter (.done y)) routines i) (fun v x z e => good i x z (valid v x z e)) fun turns =>
    Six.hidesSealed (fun h => by simp only [Rooms.stampingAfter, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run]) (Six.hidesRooms (step := rooms.stampingAfter sealer.asExperimentStep) formed.1 routines a b i renews turns)
/-- **For sealed rooms**, on one copy and on renewed ones. -/
theorem sealed_isCommitAndProveArgument : let extractor {X} : Extractor 256 _ X Unit _ (rooms.KeyedProof × Bytes) := bothExtracted rooms.sealedExtractor rooms.sealedSafeguardExtractor fun _ => ()
    let error committerQueries proverQueries := Final.Keyed.errorForAnyFiles (committerQueries + proverQueries + asks) 1; let step := rooms.stampingAfter sealer.asExperimentStep
    (∀ count, 0 < count ∧ count ≤ staff.serves → let P := Placing.alone (seatOf seat) id fun _ => 0
      IsZKCPArgWith (rooms.requestRelation (seatOf seat) id) (sealedArgumentOn sealer P ⟨0, count⟩ routines) extractor (staff.simulatorOn step P ⟨0, count⟩ formed.1) 0 error (withOpenings (1 / 2 ^ 146) (min count (2 ^ 15)))) ∧
    ∀ [Lifetime] budget, staff.Renews budget → 0 < budget.batches → let P := Placing.alone (fun x : Request × ℕ => seatOf seat x.1) Prod.fst Prod.snd
      IsZKCPArgUnderQuota (rooms.requestRelation P.key Prod.fst) (sealedArgumentOn sealer P budget routines) extractor (staff.simulatorOn step P budget formed.1) (·.2) budget 0 error (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) :=
  ⟨fun count serves => let ⟨a, b, c⟩ := Proof.sealed formed unlisted staff routines seat seats sealer few small ties id (fun _ => 0) (budget := ⟨0, count⟩) ⟨by simp, Nat.zero_le _, serves.2⟩ serves.1; ⟨a, b, fun i E valid => (c i E valid).1 rfl rfl⟩,
    fun _ renews serves => let ⟨a, b, c⟩ := Proof.sealed formed unlisted staff routines seat seats sealer few small ties Prod.fst Prod.snd renews serves; Six.quota a b fun i E valid => (c i E valid).2⟩
end Rooms.OnRequests
namespace Beside
variable [Lifetime] {J : Beside} (one : Sets.OneFrame J.sets) (formed : J.FormedOnce) (unlisted : ∀ kit room, ((J.sets kit).setup room).Unlisted) (room : J.HasRoom) (serves : ∀ kit, 0 < (J.site kit).budget.batches) (standIn : J.StandIn) (teams : J.Teams)
  (sealer : DeterministicOracleAlgorithm J.Seal) {asks} (few : sealer.asExperimentStep.QueryBound asks) (small : asks ≤ 2 ^ 32) (ties : Sets.OnceTies (bare sealer))
include one unlisted room serves few small ties
open Proof Six in
attribute [local irreducible] Rooms.outerUnder in
theorem Six.arguesSealed {X} (key : X → Sets.Places J.sets) (request copy) : let P := Placing.alone key request copy
    let With := IsZKCPArgWhereTaken (requestRelation key request) (teams.Takes P) (teams.sealedArgumentOn sealer P) (bothExtracted (Sets.sealedExtractor J.sets) J.sealedSafeguards fun _ => ())
      (standIn.simulatorOn (makingAfter sealer.asExperimentStep) (fun y => stamped y.1 y.2) stampsUnder P (formedOfOnce formed)); let ε a b := OnRequests.errorForBrought J.last (a + b + asks) 1
    ((copy = fun _ => 0) → With (fun _ _ => True) 0 ε (onFirstCopies J J.onceError)) ∧ With (InTurns (key · |>.1) copy (J.site · |>.budget)) 0 ε (withOpeningsOnCopies J.onceError J.links) := by
  intro P With ε
  have c := cheapAfter formed few; have := fewKits room
  let s i : Service (J.showing J.interface.Published) := (sealedFirst sealer (fun bytes => makingAfter (.done bytes)) (behind (fun y => stamped y.1 y.2) stampsUnder fun _ => id) fun y => Routines.besideTagged (J := J.runBy (teams i).2.others) (teams i).2.routines (stamped y.1 y.2) :)
  have a := complete (key := key) (request := request) (copy := copy) (teams := teams) room serves (V := testing (sealedRequestVerifier sealer) request (InItsRoom P)) (O := fun (y : J.Seal × J.Made) i => (J.sets i).outerUnder (y.1.1 i)) (s := s)
    (G := fun h y => y ∈ ((makingAfter (.done (sealer.evaluate h))).run (endRule.on h)).support)
    (fun h y u c x π e yes => Final.Six.passesSealed (congrArg (fun m : (J.sets (key x).1).Places => (⟨_, m.1⟩ : Σ kit, (J.sets kit).Room)) e)
      ((PMF.mem_support_pure_iff ..).1 (made u).1 ▸ (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 yes)))
    fun i => by
      have k := Final.Six.holdsSealed (sealer := sealer) (next := fun bytes => makingAfter (.done bytes)) (adding := behind (fun y => stamped y.1 y.2) stampsUnder fun _ => id)
        (provers := fun y => taggedBesideUnder (J := J.runBy (teams i).2.others) (adopting _ (teams i).2.fit) (stamped y.1 y.2) (secretsOf (teams i).2)) fun y =>
        servedAsAsked (J := J.runBy (teams i).2.others) (first := makingAfter (.done y)) (bytes := fun y => stamped y.1 y.2) (z := stampsUnder) (formedOfOnce formed) (tiedAdopting _ (teams i).2.fit) (bridgedAfter formed)
      simp only [s, sameTagged (J := J.runBy (teams i).2.others) _ _ (teams i).2.fit]; exact k
  have b := Final.Six.binds (R := requestRelation key request) (B := teams.sealedArgumentOn sealer P) (filler := fun _ => ()) (Final.Six.soundSealedKits one formed unlisted few ties) (InItsRoom P) rfl fun w s x k u e => (congrFun₃ (sameRoom e) ..).mp u
  have d i E valid := hides (key := key) (request := request) (copy := copy) (teams := teams) (R := requestRelation key request) (i := i) (E := E) room (V := testing (sealedRequestVerifier sealer) request (InItsRoom P))
    (s := s) (opensBelow (formedOfOnce formed) _ _ _ (fun _ => id) standIn.tables standIn.secrets) valid (Final.Six.evenSealed fun y => even (first := makingAfter (.done y)) _)
    ((Final.Six.hidesSealed (fun h => by simp only [makingAfter, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run]) (hidden (teams i).2 room formed standIn c.1 (by omega) c.2)).mono' (onceSmall room (by omega)))
  exact ⟨fun e => ⟨a, b, fun i E valid k => (d i E fun v x y u => ⟨valid v x y u, (k v x y u).1⟩).1 e⟩, a, b, fun i E valid k => (d i E fun v x y u => ⟨valid v x y u, (k v x y u).1⟩).2 fun v x y u => (k v x y u).2⟩
/-- **For sealed kits.** -/
theorem isCommitAndProveArgumentOnRequestsForSealedFiles :
    let With {X : Type} (P : Placing (Sets.Places J.sets) X Unit) := IsZKCPArgWhereTaken (requestRelation P.key P.request) (teams.Takes P) (teams.sealedArgumentOn sealer P) (bothExtracted (Sets.sealedExtractor J.sets) J.sealedSafeguards fun _ => ())
      (standIn.simulatorOn (makingAfter sealer.asExperimentStep) (fun y => stamped y.1 y.2) stampsUnder P (Proof.formedOfOnce formed))
    let error committerQueries proverQueries := OnRequests.errorForBrought J.last (committerQueries + proverQueries + asks) 1
    With (X := Sets.Places J.sets × Request) (.alone (·.1) (·.2) fun _ => 0) (fun _ _ => True) 0 error (onFirstCopies J J.onceError) ∧
    With (X := (Sets.Places J.sets × Request) × ℕ) (.alone (·.1.1) (·.1.2) (·.2)) (InTurns (·.1.1.1) (·.2) (J.site · |>.budget)) 0 error (withOpeningsOnCopies J.onceError J.links) :=
  ⟨(Six.arguesSealed one formed unlisted room serves standIn teams sealer few small ties ..).1 rfl, (Six.arguesSealed one formed unlisted room serves standIn teams sealer few small ties ..).2⟩
end Beside
end KL.Final
