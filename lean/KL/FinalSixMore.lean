-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSixMore.lean: statement 6 on requests with bits, with hashed coins and drawn routines, and where the prover tries a first key and then the total one. -/
import KL.FinalSixKits
import KL.SixSeeded
import KL.FinalOnceDrawn
import KL.FinalOnceWholeInOrder
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open CommitAndProve WithLinks FlashProve FlashProve.Compiler KL KL.Klv
section
variable {Ix X W IVK Pf Y : Type} {I : Interface} {n count : ℕ} {D : Counter (I.withBits Y) n X W IVK Pf} {ask piece seat} {s : Fin (count + 1) → Ix → Service I} {V} {R : IndexedRelation Ix X W Unit} {E : Extractor 256 Ix X W IVK Pf} {S ε} {ζ : ℕ → ℕ → ℝ≥0∞} {a b : ℕ} [Lifetime]
  (few : ∀ c i, (s c i).AsksAtMost a b 0) (small : a + (∑ k, D.links k) * b ≤ 2 ^ 73 ∧ b ≤ 2 ^ 55) (short : ∀ q N, ζ q N = 1 ∨ q ≤ 2 ^ 64 ∧ N ≤ Lifetime.turns)
include few small short
theorem Counter.seeded_argues (each : ∀ c, IsZKCPArgWith R (D.ruled ask piece seat endRule s V c) E S 0 ε ζ) (plan) : IsZKCPArgWith R (D.seeded ask piece seat endRule s V plan) E S 0 ε (KL.Final.withSeeds ζ) :=
  ⟨seeded_complete (each · |>.1), (each 0).2, fun i Z v => seeded_hides (fun c => (each c).3 i Z v) (few · i) small short⟩
theorem Counter.seeded_arguesUnderQuota {copy budget} (each : ∀ c, IsZKCPArgUnderQuota R (D.ruled ask piece seat endRule s V c) E S copy budget 0 ε ζ) (plan) : IsZKCPArgUnderQuota R (D.seeded ask piece seat endRule s V plan) E S copy budget 0 ε (KL.Final.withSeeds ζ) :=
  ⟨seeded_complete (each · |>.1), (each 0).2, fun i Z v u => seeded_hides (fun c => (each c).3 i Z v u) (few · i) small short⟩
theorem Counter.seeded_arguesUnderQuotas {L} {kit : X → L} {copy budget} (each : ∀ c, IsZKCPArgUnderQuotas R (D.ruled ask piece seat endRule s V c) E S kit copy budget 0 ε ζ) (plan) :
    IsZKCPArgUnderQuotas R (D.seeded ask piece seat endRule s V plan) E S kit copy budget 0 ε (KL.Final.withSeeds ζ) :=
  ⟨seeded_complete (each · |>.1), (each 0).2, fun i Z v u => seeded_hides (fun c => (each c).3 i Z v u) (few · i) small short⟩
theorem Counter.seeded_arguesWhereTaken {Takes : _ → _ → _ → _ → Prop} {Allowed} (each : ∀ c, IsZKCPArgWhereTaken R (Takes c) (D.ruled ask piece seat endRule s V c) E S Allowed 0 ε ζ) (plan) :
    IsZKCPArgWhereTaken R (fun i x w => ∀ c, Takes c i x w) (D.seeded ask piece seat endRule s V plan) E S Allowed 0 ε (KL.Final.withSeeds ζ) :=
  ⟨seeded_complete fun c i x w k => (each c).1 i x w ⟨k.1, k.2 c⟩, (each 0).2, fun i Z v u => seeded_hides (fun c => (each c).3 i Z v fun a x w e => ⟨(u a x w e).1 c, (u a x w e).2⟩) (few · i) small short⟩
end
theorem Counter.seeded_arguesPriced {Ix X W IVK Pf Y : Type} {I : Interface} {n count : ℕ} {D : Counter (I.withBits Y) n X W IVK Pf} {ask piece seat} {s : Fin (count + 1) → Ix → Service I} {V} {R : IndexedRelation Ix X W Unit} {E : Extractor 256 Ix X W IVK Pf} {S ε ζ} {a b start batch : ℕ}
    (few : ∀ c i, (s c i).AsksAtMost a b 0) (small : a + (∑ k, D.links k) * b ≤ start ∧ b ≤ batch) (each : ∀ c, IsZKCPArgWith R (D.ruled ask piece seat endRule s V c) E S 0 ε ζ) (plan) :
    IsZKCPArgWith R (D.seeded ask piece seat endRule s V plan) E S 0 ε fun q n => ζ q n + (SeedPlan.price (q + start + n * batch) n + (1 / 2 ^ 250 + 1 / 2 ^ 250)) :=
  ⟨seeded_complete (each · |>.1), (each 0).2, fun i Z v => seeded_priced endRule_rare (fun c => (each c).3 i Z v) (few · i) small⟩
/-- Trying a first instance changes nothing where the instance tells the outcome of the try. -/
theorem IsZKCPArgWhereTaken.inOrder {Ix X IVK Pf : Type} {R : IndexedRelation Ix X Unit Unit} {K : Ix → Type} {A : ∀ i, Argument 256 Ix X Unit IVK (K i) Pf} {V E S Takes Allowed ε ζ} (k : IsZKCPArgWhereTaken R Takes (KL.byIndex A V) E S Allowed 0 ε ζ)
    (first total : X → X) (test : Ix → X → DeterministicOracleAlgorithm Bool) : IsZKCPArgWhereTaken R (fun i x w => Takes i x w ∧ ∀ h, (if (test i x).evaluate h then first x else total x) = x)
      (KL.byIndex (fun i => tryingFirst (A i) first total (test i)) V) E S Allowed 0 ε ζ := by
  let B := KL.byIndex (fun i => tryingFirst (A i) first total (test i)) V
  refine ⟨fun i x w ok => le_of_eq_of_le (MeasureTheory.lintegral_congr fun h => congrArg (prob · _) ?_) (k.1 i x w ⟨ok.1, ok.2.1⟩), k.2, fun i Z valid keeps => ?_⟩
  · simp only [completenessExp, sessionExp, bind_eq, CommitAndProve.run_bind, KL.byIndex, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, tryingFirst_run, ok.2.2 h]; rfl
  have loop h key (U : AdvVerifier 256 X Pf) : ∀ n u, (realLoop B Z ⟨i, key⟩ U n u).run h = (realLoop (KL.byIndex A V) Z ⟨i, key⟩ U n u).run h := by
    induction U with
    | halt => simp only [realLoop, implies_true]
    | query _ _ ih | sample _ _ ih => simp only [realLoop, OracleAlgorithm.run, ih, implies_true]
    | request _ ih =>
      rintro (_ | n) u <;> simp only [realLoop]
      rcases e : Z u with _ | ⟨x, w⟩; · rfl
      simp only [CommitAndProve.run_bind, ih]
      exact congrArg (PMF.bind · _) (tryingFirst_run.trans (by rw [(keeps u x w e).1.2 h]; rfl))
  have e U N T : CommitAndProve.Pr (realExp B U Z i N) T = CommitAndProve.Pr (realExp (KL.byIndex A V) U Z i N) T := MeasureTheory.lintegral_congr fun h => congrArg (prob · _) <| by
    simp only [realExp, bind_eq, CommitAndProve.run_bind, show B.C i = ((A i).C i).bind _ from rfl, show (KL.byIndex A V).C i = ((A i).C i).bind _ from rfl, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, loop]
  have := k.3 i Z valid fun v x w e => ⟨(keeps v x w e).1.1, (keeps v x w e).2⟩; intro q U N few; simp only [show ∀ T, CommitAndProve.Pr (realExp (KL.byIndex (fun i => tryingFirst (A i) first total (test i)) V) U Z i N) T = _ from e U N]; exact this q U N few
end VerifiableInference
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Bits
open OnRequest (Request Verifier)
variable {count : ℕ}
namespace Provider
variable {setup : Setup} (provider : Provider setup) {X Z : Type} (P : Placing setup.Places X Z) (routines : Fin (count + 1) → provider.RoutinesForAll)
/-- **The arguments with hashed coins.** The committer's seed also picks the routines. -/
def seededOn := (setup.sealing.counter someTag P (Proof.facts setup).2.1.some).seeded () openingAt seatOf endRule (provider.aloneAsAsked setup.stamping <| routines ·) (testing setup.requestVerifier P.request fun _ _ => True)
def seededOnCopiesOn (budget : LinkBudget) := (setup.sealing.linkedCounter someTag P .plain budget.links).seeded () openingAt seatInTurn endRule (provider.renewingAsAsked setup.stamping budget <| routines ·)
  (testing setup.requestVerifier P.request fun _ _ => True)
end Provider
def Rooms.seededOn {kinds} {rooms : Rooms kinds} {staff : rooms.Staff} {X Z : Type} (P : Placing rooms.Places X Z) (budget : LinkBudget) (routines : Fin (count + 1) → staff.RoutinesForAll) :=
  (rooms.sealing.linkedCounter someTag P .plain budget.links).seeded () openingAt seatInTurn endRule (Rooms.renewingAsAsked rooms.stamping budget <| routines ·) (testing rooms.requestVerifier P.request fun x places => places.1 = (P.key x).1 ∧ True)
def Beside.seededOn {J : Beside} {X : Type} (P : Placing (Sets.Places J.sets) X Unit) (teams : Fin (count + 1) → J.Teams) :=
  (Kits.counter someTag (J.sets · |>.sealing) P allCommitments (J.site · |>.budget.links)).seeded () openingAt seatInTurn endRule (fun c secrets => (teams c secrets).2.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps)
    (testing (Sets.requestVerifier J.sets) P.request (InItsRoom P))

/-! ## Proofs -/

namespace Six
theorem short [Lifetime] {e few} (le : few ≤ 2 ^ 15) (q N) : withOpenings e few q N = 1 ∨ q ≤ 2 ^ 64 ∧ N ≤ Lifetime.turns := Jobs.within (.imp_right fun y => (y.trans le).trans Lifetime.le)
theorem shortOnCopies [Lifetime] {e links} (q N) : withOpeningsOnCopies e links q N = 1 ∨ q ≤ 2 ^ 64 ∧ N ≤ Lifetime.turns := Jobs.within (.imp_right le_of_add_le_left)
theorem noLinks (a b : ℕ) : a + (∑ _ : Fin 1, 0) * b ≤ a ∧ b ≤ b := by simp
theorem seededAlone {e few} (le : few ≤ 2 ^ 15) (q n) : withOpenings e few q n + (SeedPlan.price (q + 2 ^ 51 + n * (2 ^ 53 + 2 ^ 50)) n + (1 / 2 ^ 250 + 1 / 2 ^ 250)) ≤ withOpenings (e + 1 / 2 ^ 171) few q n ∨ withOpenings (e + 1 / 2 ^ 171) few q n = 1 := by
  unfold withOpenings; split_ifs with h; swap; · exact .inr rfl
  have ha := h.1; have hb : n ≤ 2 ^ 15 := h.2.trans le
  refine .inl ((add_le_add le_rfl ?_).trans_eq (add_right_comm _ _ (1 / 2 ^ 171)))
  rw [SeedPlan.price]; grw [ha, hb]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]; norm_num
theorem light {links most : ℕ} (few : links ≤ 2 ^ 15) (le : most ≤ 2 ^ 55) {a} (small : a ≤ 2 ^ 72) : a + (∑ _ : Fin 1, links) * most ≤ 2 ^ 73 ∧ most ≤ 2 ^ 55 := by
  have := Nat.mul_le_mul few le; rw [Fin.sum_univ_one]; omega
section
open Final.Proof
variable {setup : Setup} (formed : setup.FormedOnce) (provider : Provider setup) (routines : provider.RoutinesForAll) (i : setup.Index)
include formed
theorem asksAlone : (provider.aloneAsAsked setup.stamping routines i).AsksAtMost (2 ^ 51) (2 ^ 53 + 2 ^ 50) 0 := by
  have k := efforts provider; have c := checked setup.accepted; have few := PublicFiles.cheap formed setup.accepted; let step := setup.stamping
  have a : (Setup.addingBehind step fun _ => id).Asks (2 ^ 48 + 2 ^ 49) (5 * 2 ^ 47 + 4) :=
    Recast.Asks.behind (Spun.stampedAsks (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp c.1 formed.1 c.2.1 few.2)
  have b : (provider.bareBehind step (routines i)).AsksAtMost (2 ^ 42 + setup.schedules.pair.sizes.start) setup.schedules.pair.batchEffort 0 := .after few.1 fun z =>
    Keyed.Proof.asksOnce (S := setup.kernel.under (setup.names (step.bytes z)) (step.bytes z).batch.length) _ _ (Pair.passes_named _ _ (Keyed.Proof.ready formed.1 provider).1.1) _
  exact asks_more (Recast.asks a b) (by omega) ((add_le_add_left k.2 _).trans (by norm_num))
theorem asksRenewing {budget} (renews : provider.Renews budget) : (provider.renewingAsAsked setup.stamping budget routines i).AsksAtMost (2 ^ 51) (2 ^ 54) 0 :=
  have k := efforts provider; have few := PublicFiles.cheap formed setup.accepted; let step := setup.stamping
  asks_more (Spun.asksBehind (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp (fun _ => id) _ _ (checked setup.accepted).1 (plannedAll provider).1 (ownMeets provider (routines i)) formed.1
    (Keyed.Proof.plansFree provider) (checked setup.accepted).2.1 few.2 few.1 budget) (show _ + setup.schedules.pair.sizes.start + _ ≤ _ by omega) ((add_le_add_left (add_le_add k.2 (of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2).2.2.2) _).trans (by norm_num))
end
open Rooms.Proof Rooms.Keyed.Proof Rooms.Once.Proof in
theorem asksRooms {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) {staff : rooms.Staff} (routines : staff.RoutinesForAll) (budget i) : (Rooms.renewingAsAsked rooms.stamping budget routines i).AsksAtMost (2 ^ 54) (2 ^ 55) 0 := by
  let T := adopting (routines i); obtain ⟨-, -, a, b⟩ := Rooms.Proof.steady T; have c := Rooms.cheap formed
  have k := Recast.asks (Sealing.behindLinked_asks (fun _ => id) (adds (step := rooms.stamping) formed.1 c.2)) (Service.AsksAtMost.after c.1 fun z => (Rooms.Once.Proof.bare formed.1 T (rooms.stamping.bytes z) budget i 0 0 0).2)
  simp only [Rooms.renewingAsAsked, adoptedUnder]
  exact asks_more k (by omega) (by omega)
open Beside Beside.Proof Beside.Six in
set_option maxHeartbeats 800000 in
theorem asksKits [Lifetime] {J : Beside} (formed : J.FormedOnce) (room : J.HasRoom) {w} (team : J.Team w) : (team.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps).AsksAtMost (2 ^ 72) (2 ^ 54 + 2 ^ 50) 0 := by
  let K := J.runBy team.others; let tables := adopting (J := K) _ team.fit; let x := secretsOf team; have f : K.Formed := formedOfOnce formed; have room' : K.HasRoom := roomBy room _
  let P i := staff tables i; have c := cheapOwn formed
  have light i : (P i).tagged.best.Light (P i).links (P i).blank (K.site i).budget.links (2 ^ 53) := ⟨Rooms.Proof.work ((K.site i).provider.taking (tables i)), (room'.renews i).1.1, fun m => (Keyed.Proof.idle (f i) (P i) m).met⟩
  have kits := fewKits room
  have each y : (taggedBesideUnder tables (stamped J.own y) x).AsksAtMost ((J.last + 1) * 2 ^ 54) (2 ^ 54) 0 := by
    rw [taggedSites tables _ x f]
    exact Fleet.asksNamed (F := taggedFleet tables) (x := x) (blank := fun i : Fin (K.last + 1) => (P i).blank) (a := 2 ^ 54) (taggedReady tables f) (framedTagged tables _) (fun i => (Final.Proof.facts ((K.site i).rooms.setup 0)).2.1.some) light (by norm_num)
  have asks := Recast.asks (I := J.taggedFace.also _) (Recast.Asks.behind (same := fun _ => stampingBack ..) (part := keyedPart) (kept := fun _ => id) (R := fun y => stamping (stamped J.own y) (J.ownStamps y))
    (addsBehind fun y => stampedAdds formed (stamped J.own y) (c.2 y))) (Service.AsksAtMost.after (I := J.taggedFace) c.1 each)
  rw [Beside.Six.adopted]; exact asks_more asks (by omega) (by norm_num)
end Six

/-! ## The statements -/

variable [Lifetime]
attribute [local irreducible] Service.AsksAtMost HasCompletenessError HasIndexBindingWith PrivacyFor HasStrongIndexPrivacyWith
/-- **6 with hashed coins and drawn routines**, on one copy and on renewed ones. The simulator draws no routine, so the choice is hidden. -/
theorem OnRequests.isCommitAndProveArgument_seeded {setup : Setup} (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) (routines : Fin (count + 1) → provider.RoutinesForAll) :
    let error committerQueries proverQueries := keyedError (committerQueries + proverQueries)
    (∀ plan, let P := Placing.alone (fun _ => provider.somePlaces) id fun _ => 0
      IsZKCPArgWith setup.requestRelation (provider.seededOn P routines plan) (bothExtracted setup.extractor setup.safeguardExtractor fun _ => ()) (standIn.simulatorOn setup.stamping P formed.1) 0 error (withOpenings (keyedHidingError setup + 1 / 2 ^ 171) provider.batchLimit)) ∧
    ∀ budget, provider.Renews budget → 0 < budget.batches → ∀ plan, let P := Placing.alone (fun _ => provider.somePlaces) Prod.fst Prod.snd
      IsZKCPArgUnderQuota (Single.namingCopy setup.requestRelation) (provider.seededOnCopiesOn P routines budget plan) (bothExtracted setup.extractor setup.safeguardExtractor fun _ => ()) (standIn.simulatorOnCopiesOn setup.stamping P budget formed.1)
        (·.2) budget 0 error (withSeeds (withOpeningsOnCopies (keyedHidingErrorWithLinks setup) budget.links)) :=
  ⟨fun plan => Single.coarser (Counter.seeded_arguesPriced (fun c => Six.asksAlone formed provider (routines c)) (Six.noLinks ..) (fun c => isCommitAndProveArgument formed standIn provider samePlans (routines c)) plan) (Six.seededAlone (min_le_right ..)),
    fun budget renews serves => Counter.seeded_arguesUnderQuota (fun c i => Six.asksRenewing formed provider (routines c) i renews) (Six.light renews.2.2.1 (by norm_num) (by norm_num)) Six.shortOnCopies
      fun c => isCommitAndProveArgument_onCopies formed standIn provider samePlans (routines c) budget renews serves⟩
omit [Lifetime] in
/-- **The argument is the system**: its verifier is that of 1, and its key is a commitment to the weights with one to the safeguard. -/
theorem OnRequests.argument_isTheSystem {setup : Setup} (formed : setup.FormedOnce) (provider : Provider setup) (routines : provider.RoutinesForAll) {X Z} (P : Placing setup.Places X Z) (hash) : let A := provider.argumentOn P routines fun _ => True
    (∀ told x proof, (A.V told x proof).run hash = PMF.pure ((setup.requestVerifier.verify told (P.request x) proof).evaluate hash)) ∧
    ∀ secrets, ∀ key ∈ ((A.C secrets).run hash).support, Provider.Opens secrets.2 secrets.1 hash key.1 := by
  refine ⟨fun c x π => (Six.runs (V := setup.requestVerifier) (request := P.request) (test := fun _ _ => True) c x π hash).trans (by simp), fun i key m => ?_⟩
  obtain ⟨_, m', e⟩ := (PMF.mem_support_bind_iff ..).1 (CommitAndProve.run_bind .. ▸ m :); cases (PMF.mem_support_pure_iff ..).1 e
  obtain ⟨_, u, v⟩ := Ride.mem_bind (RandomizedOracleAlgorithm.run_toCommitAndProve .. ▸ m' :); obtain ⟨_, -, rfl⟩ := Ride.mem_map_run v; obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  have k := Compiler.Proof.underRule_of_found (property := fun h view => ∀ hash, endRule.on hash = h → provider.OnceServed i.2 i.1 hash view) (Once.Proof.servesAlone formed provider (routines i)) fun _ _ _ => id
  obtain ⟨first, m, opens, -⟩ := k ⟨fun _ => none, fun _ _ => .stop, 0, nofun, fun _ _ => trivial, Nat.zero_le _⟩ hash ⟨y.1, y.2.1, [], [], [], []⟩ (into_bind u' ((PMF.mem_support_pure_iff ..).2 rfl)) hash rfl
  obtain ⟨c, _ | _, _⟩ := y <;> cases m; exact opens
omit [Lifetime] in
/-- For rooms: the key opens to weights and safeguard. -/
theorem Rooms.OnRequests.argument_commits {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) {staff : rooms.Staff} (routines : staff.RoutinesForAll) {X Z} (P : Placing rooms.Places X Z) (budget test hash secrets) :
    ∀ key ∈ (((argumentOn P budget routines test).C secrets).run hash).support, Final.Provider.Opens (setup := rooms.setup 0) secrets.2 secrets.1 hash key.1 := fun key m => by
  obtain ⟨_, m', e⟩ := (PMF.mem_support_bind_iff ..).1 (CommitAndProve.run_bind .. ▸ m :); cases (PMF.mem_support_pure_iff ..).1 e
  obtain ⟨_, u, v⟩ := Ride.mem_bind (RandomizedOracleAlgorithm.run_toCommitAndProve .. ▸ m' :); obtain ⟨_, -, rfl⟩ := Ride.mem_map_run v; obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  let T := Rooms.Proof.adopting (routines secrets)
  have k : HoldsInEveryRun ((renewingAsAsked rooms.stamping budget routines secrets).underRule endRule) (Limits.withLinks ⟨T.troupe.Fits secrets, 0, 0, 0⟩) fun h view => ∀ hash, endRule.on hash = endRule.on h →
      ∃ first ∈ view.published.head?, Final.Provider.Opens (setup := rooms.setup 0) secrets.2 secrets.1 hash (view.commitment, first.safeguardCommitment) := by
    have k := Once.Proof.added formed.1 (fun _ => id) (Once.Proof.bridged formed) T budget secrets 0 0 0
    simp only [renewingAsAsked, Keyed.Proof.adoptedUnder]
    refine Compiler.Proof.underRule_of_found (property := fun h (view : ServiceView (keyedTurns rooms.Places)) => ∀ hash, endRule.on hash = h → ∃ first ∈ view.published.head?,
      Final.Provider.Opens (setup := rooms.setup 0) secrets.2 secrets.1 hash (view.commitment, first.safeguardCommitment)) (fun run h v seen finds hash is => ?_) fun _ _ _ => id
    obtain ⟨z, -, w, ⟨first, m, o, -⟩, rfl⟩ := k run h v seen finds
    subst is; have o' := Rooms.Proof.opens_under T (rooms.stamped rooms.own z) (w := secrets.1) (s := secrets.2) (h := hash) (by exact o)
    have o'' := Beside.Proof.opensOwn (rooms := rooms) (made := z) o'
    exact ⟨first, m, o''⟩
  obtain ⟨first, m, opens⟩ := k ⟨fun _ => none, fun _ _ => .stop, 0, nofun, fun _ _ => trivial, Nat.zero_le _⟩ hash ⟨y.1, y.2.1, [], [], [], []⟩ (into_bind u' ((PMF.mem_support_pure_iff ..).2 rfl)) hash rfl
  obtain ⟨c, _ | _, _⟩ := y <;> cases m; exact opens
/-- For kits: each kit's pair of commitments in the key opens to the team's weights and this kit's safeguard. -/
theorem Beside.argumentOn_commits {J : Beside} (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (teams : J.Teams) {X} (P : Placing (Sets.Places J.sets) X Unit) (hash secrets) :
    ∀ key ∈ (((teams.argumentOn P).C secrets).run hash).support, ∀ kit, Final.Provider.Opens (setup := (J.sets kit).setup 0) ((teams secrets).2.safeguards kit) ((teams secrets).1.1 kit) hash (key.1.1, key.1.2 kit) := fun key m kit => by
  obtain ⟨_, m', e⟩ := (PMF.mem_support_bind_iff ..).1 (CommitAndProve.run_bind .. ▸ m :); cases (PMF.mem_support_pure_iff ..).1 e
  obtain ⟨_, u, v⟩ := Ride.mem_bind (RandomizedOracleAlgorithm.run_toCommitAndProve .. ▸ m' :); obtain ⟨_, -, rfl⟩ := Ride.mem_map_run v; obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  obtain ⟨⟨all, id, ids⟩, -⟩ := ((onceRoutinesServe formed room standIn).1 _ (teams secrets).2.fit).1 ⟨fun _ => none, fun _ _ => .stop, 0, nofun, fun _ _ => trivial, Nat.zero_le _⟩ hash ⟨y.1, y.2.1, [], [], [], []⟩ (into_bind u' ((PMF.mem_support_pure_iff ..).2 rfl))
  obtain ⟨first, m, opens, -⟩ := all kit
  have e : (y.2.1 0).1 = (y.2.1 kit).1 := (ids 0).1.trans (ids kit).1.symm
  show Final.Provider.Opens _ _ hash ((y.2.1 0).1, (bothOf default (y.2.1 kit).2).2)
  rw [e]; change first ∈ (y.2.1 kit).2.head? at m; change Final.Provider.Opens _ _ hash ((y.2.1 kit).1, _) at opens
  generalize y.2.1 kit = p at *; obtain ⟨c, _ | _⟩ := p <;> cases m; exact opens
/-- **For rooms.** -/
theorem Rooms.OnRequests.isCommitAndProveArgument_seeded {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (staff : rooms.Staff) (routines : Fin (count + 1) → staff.RoutinesForAll) (seat) (seats : staff.Seats seat) :
    let error committerQueries proverQueries := keyedError (committerQueries + proverQueries)
    (∀ batches, 0 < batches ∧ batches ≤ staff.serves → ∀ plan, let P := Placing.alone (seatOf seat) id fun _ => 0
      IsZKCPArgWith (rooms.requestRelation (seatOf seat) id) (seededOn P ⟨0, batches⟩ routines plan) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping P ⟨0, batches⟩ formed.1) 0 error
        (withSeeds (withOpenings (1 / 2 ^ 146) (min batches (2 ^ 15))))) ∧
    ∀ budget, staff.Renews budget → 0 < budget.batches → ∀ plan, let P := Placing.alone (fun x : Request × ℕ => seatOf seat x.1) Prod.fst Prod.snd
      IsZKCPArgUnderQuota (rooms.requestRelation (seatOf seat ·.1) Prod.fst) (seededOn P budget routines plan) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping P budget formed.1) (·.2) budget 0 error
        (withSeeds (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links)) :=
  ⟨fun batches serves => Counter.seeded_argues (fun c => Six.asksRooms formed (routines c) _) (Six.light (links := (⟨0, batches⟩ : LinkBudget).links) (most := 2 ^ 55) (a := 2 ^ 54) (Nat.zero_le _) (by norm_num) (by norm_num)) (Six.short (min_le_right ..)) fun c => isCommitAndProveArgument formed staff (routines c) seat seats batches serves,
    fun budget renews serves => Counter.seeded_arguesUnderQuota (fun c => Six.asksRooms formed (routines c) _) (Six.light (most := 2 ^ 55) (a := 2 ^ 54) renews.2.1 (by norm_num) (by norm_num)) Six.shortOnCopies
      fun c => isCommitAndProveArgument_onCopies formed staff (routines c) seat seats budget renews serves⟩
/-- **In the service's order.** The prover proves at the tried key, keeps the proof if its test passes, and else proves at the total key. Completeness and privacy are for instances that name the key which comes out:
a bit on weights, safeguard and text that the client can steer. The try doesn't count against the copy, and its time isn't in the view. -/
theorem Rooms.OnRequests.isCommitAndProveArgument_inOrder {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (staff : rooms.Staff) (routines : staff.RoutinesForAll) (budget) (renews : staff.Renews budget) (serves : 0 < budget.batches)
    (seat tried : List Token × List Token → rooms.Places) : let P : Placing _ ((rooms.Places × Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2)
    let verifier := testing rooms.requestVerifier P.request fun x places => places.1 = (P.key x).1 ∧ True; let at' (seat) (x : (rooms.Places × Request) × ℕ) := ((seatOf seat x.1.2, x.1.2), x.2)
    let test secrets (x : (rooms.Places × Request) × ℕ) := (routines secrets).testAt (seatOf tried x.1.2) (x.1.2.prompt, x.1.2.reply)
    IsZKCPArgWhereTaken (rooms.requestRelation P.key P.request) (fun secrets x _ => ((rooms.setup x.1.1.1).WellFormed x.1.2.prompt x.1.2.reply ∧ (routines secrets).troupe.Fits secrets x.1.1 [sent x.1.2]) ∧
        ∀ hash, (if (test secrets x).evaluate hash then at' tried x else at' seat x) = x)
      (byIndex (fun secrets => tryingFirst ((rooms.sealing.linkedCounter someTag P .plain budget.links).argument (((renewingAsAsked rooms.stamping budget routines secrets).underRule endRule).withBits () openingAt seatInTurn) verifier) (at' tried) (at' seat) (test secrets)) verifier)
      (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping P budget formed.1) (InTurn (·.2) budget) 0
      (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) :=
  (isCommitAndProveArgument_keyTold formed staff routines budget renews serves).inOrder ..
namespace Beside
variable {J : Beside} (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (formed : Sets.AllFormedOnce J.sets) (room : J.HasRoom) (serves : ∀ kit, 0 < (J.site kit).budget.batches) (standIn : J.StandIn)
include one kept formed room serves
/-- **For kits, with hashed coins and drawn teams**: for the instances that each team takes. -/
theorem isCommitAndProveArgumentOnRequests_seeded (teams : Fin (count + 1) → J.Teams) :
    let With {X : Type} (P : Placing (Sets.Places J.sets) X Unit) plan := IsZKCPArgWhereTaken (requestRelation P.key P.request) (fun secrets x w => ∀ c, (teams c).Takes P secrets x w) (seededOn P teams plan)
      (bothExtracted (Sets.extractor J.sets) (Sets.safeguardExtractor J.sets) fun _ => ()) (standIn.simulatorOn J.making.asExperimentStep (stamped J.own) J.ownStamps P (Proof.formedOfOnce formed.2.1))
    let error committerQueries proverQueries := errorForKits J.last (committerQueries + proverQueries) 1
    (∀ plan, With (X := Sets.Places J.sets × Request) (.alone (·.1) (·.2) fun _ => 0) plan (fun _ _ => True) 0 error (withSeeds (onFirstCopies J J.onceError))) ∧
    ∀ plan, With (X := (Sets.Places J.sets × Request) × ℕ) (.alone (·.1.1) (·.1.2) (·.2)) plan (InTurns (·.1.1.1) (·.2) (J.site · |>.budget)) 0 error (withSeeds (withOpeningsOnCopies J.onceError J.links)) := by
  have each c := isCommitAndProveArgumentOnRequests one kept formed room serves standIn (teams c)
  obtain ⟨a, b, few, small⟩ : ∃ a b, (∀ c i, ((teams c i).2.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps).AsksAtMost a b 0) ∧ a + (∑ kit, (J.site kit).budget.links) * b ≤ 2 ^ 73 ∧ b ≤ 2 ^ 55 := by
    have few : ∑ kit, (J.site kit).budget.links ≤ _ := Six.fewLinks room
    exact ⟨_, _, fun c i => Final.Six.asksKits formed.2.1 room (teams c i).2, by omega, by norm_num⟩
  exact ⟨Counter.seeded_arguesWhereTaken few small (fun _ _ => Jobs.within <| .imp_right fun y => ((y 0).trans (room.renews 0).2).trans Lifetime.le) (each · |>.1), Counter.seeded_arguesWhereTaken few small Final.Six.shortOnCopies (each · |>.2)⟩
/-- **For kits, in the service's order**, with any test by the prover. -/
theorem isCommitAndProveArgumentOnRequests_inOrder (teams : J.Teams) (seat tried : Request → Sets.Places J.sets) (test : J.Index → (Sets.Places J.sets × Request) × ℕ → DeterministicOracleAlgorithm Bool) :
    let P : Placing _ ((Sets.Places J.sets × Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2); let verifier := testing (Sets.requestVerifier J.sets) P.request (InItsRoom P)
    let at' (seat : Request → Sets.Places J.sets) (x : (Sets.Places J.sets × Request) × ℕ) := ((seat x.1.2, x.1.2), x.2)
    IsZKCPArgWhereTaken (requestRelation P.key P.request) (fun secrets x w => teams.Takes P secrets x w ∧ ∀ hash, (if (test secrets x).evaluate hash then at' tried x else at' seat x) = x)
      (byIndex (fun secrets => tryingFirst ((Kits.counter someTag (J.sets · |>.sealing) P allCommitments (J.site · |>.budget.links)).argument
        ((((teams secrets).2.asAsked J.making.asExperimentStep (stamped J.own) J.ownStamps).underRule endRule).withBits () openingAt seatInTurn) verifier) (at' tried) (at' seat) (test secrets)) verifier)
      (bothExtracted (Sets.extractor J.sets) (Sets.safeguardExtractor J.sets) fun _ => ()) (standIn.simulatorOn J.making.asExperimentStep (stamped J.own) J.ownStamps P (Proof.formedOfOnce formed.2.1))
      (InTurns (·.1.1.1) (·.2) (J.site · |>.budget)) 0 (fun committerQueries proverQueries => errorForKits J.last (committerQueries + proverQueries) 1) (withOpeningsOnCopies J.onceError J.links) :=
  (isCommitAndProveArgumentOnRequests one kept formed room serves standIn teams).2.inOrder ..
end Beside
end KL.Final
