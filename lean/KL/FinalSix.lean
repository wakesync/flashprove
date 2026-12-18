-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSix.lean: statement 6 on requests with bits, for one setup and for rooms. The index is weights and safeguard, the key is both commitments, and a proof is the client's files with the opening of its slot. After KL/FinalOnceCopies and KL/FinalOnceInBatch. -/
import KL.SixOuter
import KL.FinalBitsSealed
import KL.FinalRequest
import KL.FinalOnceInBatch
import KL.KeyedGRunSecure
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Bits
open OnRequest (Request Verifier)
open scoped ENNReal Classical
/-- The verifier of requests, after a test of instance and key. -/
def testing {A X : Type} (V : Verifier A) (request : X → Request) (test : X → V.Key → Prop) (told : Commitment × A) (x : X) (proof : V.Proof) : OracleAlgorithm 256 Bool :=
  if test x (V.key proof) then (V.verify told (request x) proof).asExperimentStep.toCommitAndProve else .pure false
/-- It extracts both secrets, each from its commitment. -/
abbrev bothExtracted {A W S X Z Pf : Type} (weights : Commitment → QueryLog → Option W) (safeguard : A → QueryLog → Option S) (filler : X → Z) : Extractor 256 (W × S) X Z (Commitment × A) Pf :=
  ⟨fun told log => (weights told.1 log).bind fun w => (safeguard told.2 log).map (w, ·), fun _ _ x _ _ => filler x⟩
/-- An error on one copy, or with links, with the price of opening slot by slot. -/
def withOpenings (error : ℝ≥0∞) (few queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ proofs ≤ few then error + few / 2 ^ 166 else 1
def withOpeningsOnCopies [Lifetime] (error : ℝ≥0∞) (links queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ proofs + links ≤ Lifetime.turns then error + Lifetime.turns / 2 ^ 166 else 1
section
variable {setup : Setup}
abbrev Setup.Index (setup : Setup) : Type := setup.Weights × setup.Safeguard
/-- **The relation**: the request holds, reply and bits. -/
def Setup.requestRelation (setup : Setup) : IndexedRelation setup.Index Request Unit Unit := ⟨fun secrets request _ => setup.Holds secrets.1 secrets.2 request, fun _ => ()⟩
/-- In a shared batch: the instance also has the client's number, and the other requests are the witness. -/
def Setup.requestBatchRelation (setup : Setup) (places : setup.Places) : IndexedRelation setup.Index (Request × ℕ) Company Unit :=
  ⟨fun secrets x others => setup.Holds secrets.1 secrets.2 x.1 ∧ (Placing.placed x).Sits (setup.Admitted places) others, fun _ => ()⟩
namespace Provider
variable (provider : Provider setup) (step : Stamping Seal setup.Places) {X Z : Type} (P : Placing setup.Places X Z) (budget : LinkBudget)
abbrev RoutinesForAll : Type := ∀ secrets : setup.Index, Routine setup provider.plans secrets.2 secrets.1
variable (routines : provider.RoutinesForAll)
/-- The services of 4 and 5, for clients that name the score themselves. -/
def aloneAsAsked (secrets : setup.Index) : Service (keyedBatches setup.Places) := (Service.recast (Setup.addingBehind step fun _ => id) (provider.bareBehind step (routines secrets)) :)
def renewingAsAsked (secrets : setup.Index) : Service (keyedTurns setup.Places) := (provider.bareRenewingBehind step budget (routines secrets)).recast (Setup.addingBehindLinked step fun _ => id)
variable (enters : X → Prop)
/-- **The arguments**, on one copy and on renewed ones. -/
def argumentOn := setup.sealing.withBits someTag P (testing setup.requestVerifier P.request fun x _ => enters x) (Proof.facts setup).2.1.some fun secrets => (provider.aloneAsAsked setup.stamping routines secrets).underRule endRule
def argumentOnCopiesOn := setup.sealing.withBitsOnCopies someTag P .plain (testing setup.requestVerifier P.request fun x _ => enters x) budget.links fun secrets => (provider.renewingAsAsked setup.stamping budget routines secrets).underRule endRule
variable (formed : setup.Formed)
/-- **The simulators** have no secret among their arguments. -/
def simulatorOn := setup.sealing.simulatorWithBits someTag P (Proof.facts setup).2.1.some (provider.opensBelow formed step fun _ => id)
def simulatorOnCopiesOn := setup.sealing.simulatorWithBitsOnCopies someTag P .plain budget.links (provider.opensBelowWithLinks formed step (fun _ => id) budget)
end Provider
end
namespace Rooms
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
abbrev Index : Type := rooms.Weights × rooms.Safeguard
/-- **The relation**: the request holds in the room that its key names. -/
def requestRelation {X : Type} (key : X → rooms.Places) (request : X → Request) : IndexedRelation rooms.Index X Unit Unit := ⟨fun secrets x _ => rooms.Holds (key x) secrets.1 secrets.2 (request x), fun _ => ()⟩
def requestBatchRelation (key : Request × ℕ → rooms.Places) : IndexedRelation rooms.Index (Request × ℕ) Company Unit :=
  ⟨fun secrets x others => rooms.Holds (key x) secrets.1 secrets.2 x.1 ∧ (Placing.placed x).Sits ((rooms.setup (key x).1).Admitted (key x).2) others, fun _ => ()⟩
variable {rooms} (staff : rooms.Staff) (step : Stamping rooms.Seal rooms.Places) {X Z : Type} (P : Placing rooms.Places X Z) (budget : LinkBudget)
abbrev Staff.RoutinesForAll : Type := ∀ secrets : rooms.Index, Routine staff secrets.2 secrets.1
variable {staff} (routines : staff.RoutinesForAll)
def renewingAsAsked (secrets : rooms.Index) : Service (keyedTurns rooms.Places) := (Service.after step.run fun made => (routines secrets).bareUnder (step.bytes made) budget).recast (addingBehindLinked step fun _ => id)
/-- **The argument.** The verifier also tests that the proof lies in the instance's room. -/
def argumentOn (test : X → Prop) := rooms.sealing.withBitsOnCopies someTag P .plain (testing rooms.requestVerifier P.request fun x places => places.1 = (P.key x).1 ∧ test x) budget.links
  fun secrets => (renewingAsAsked rooms.stamping budget routines secrets).underRule endRule
def Staff.simulatorOn (staff : rooms.Staff) (formed : rooms.Formed) := rooms.sealing.simulatorWithBitsOnCopies someTag P .plain budget.links (staff.opensBelow formed step (fun _ => id) budget)
/-- The text picks the key. -/
abbrev seatOf (seat : List Token × List Token → rooms.Places) (request : Request) : rooms.Places := seat (request.prompt, request.reply)
end Rooms

/-! ## Proofs -/

namespace Six
theorem runs {A X} {V : Verifier A} {request : X → Request} {test} (c x π h) : (testing V request test c x π).run h = PMF.pure (decide (test x (V.key π)) && (V.verify c (request x) π).evaluate h) := Once.Proof.tested rfl
theorem binds {A W S X Z K} {V : Verifier A} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option S} {Holds ε} (sound : V.Sound e e' Holds ε) {R : IndexedRelation (W × S) X Z Unit} {request : X → Request} (test : X → V.Key → Prop) {filler}
    {B : Argument 256 (W × S) X Z (Commitment × A) K V.Proof} (is : B.V = testing V request test) (filled : ∀ w s x key, Holds key w s (request x) → test x key → R.rel (w, s) x (filler x)) :
    HasIndexBindingWith R B (bothExtracted e e' filler) fun a b => ε (a + b) := bindsOnRequests sound request test (fun c x π h => is ▸ runs c x π h) filled
theorem passes {Mode W S X} {modes : Modes (Mode × Tag) W S ℕ} {Y : Outer modes} {allows} {request : X → Request} {test h c x} {π : Y.Proof × Bytes} (yes : test x π.1.1.1)
    (k : Check.at (endRule.on h) (Y.verifyRequest allows c (request x) π.1 π.2) = some ()) : (testing ((Y.verifier allows).underRule endRule) request test c x π).run h = PMF.pure true :=
  (runs ..).trans (congrArg _ (Bool.and_eq_true_iff.2 ⟨decide_eq_true yes, (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 k)⟩))
theorem inOrder (l : List (ClientRequest × Bool)) : ((l.zipIdx.filter (·.1.2)).map (·.2)).Pairwise (· ≤ ·) :=
  List.pairwise_map.2 ((List.pairwise_map.1 (by rw [List.zipIdx_map_snd]; exact List.pairwise_le_range' ..)).filter _)
theorem price {t} (few : t ≤ 2 ^ 30) : openingPrice (2 ^ 64) t (2 ^ 24) ≤ t / 2 ^ 166 := bitsPrice few
theorem evenWithin {T : ServiceTypes} {G V Q R : Type} {Tape} {protocol : T.Mode → Protocol T.Weights G V} (honest : Compiler.Honest protocol Q Tape R) (later : LinkStrategies protocol Q Tape) (x budget) :
    ((honest.linkingService later x).within budget).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => budget := evenNode ⟨T, _, _, _, _, protocol, honest, later, budget, fun _ _ => (([], []), []), fun _ _ => True⟩ x
theorem quota {Ix X Z IVK K Pf} {R : IndexedRelation Ix X Z Unit} {A : Argument 256 Ix X Z IVK K Pf} {E S copy budget ε ζ} (a : HasCompletenessError R A 0) (b : HasIndexBindingWith R A E ε)
    (c : ∀ i (Z : ViewEnv 256 IVK X Z Pf), Z.IsValid R i → (∀ v x w, Z v = some (x, w) → InTurns (fun _ => (0 : Fin 1)) copy (fun _ => budget) v.sessions x) → PrivacyFor R A S ζ i Z) : IsZKCPArgUnderQuota R A E S copy budget 0 ε ζ :=
  ⟨a, b, fun i Z valid keeps => c i Z valid fun v x w e => by simpa only [InTurns, decide_true, List.filter_true] using keeps v x w e⟩
section
open Final.Proof Final.Keyed.Proof Keyed.AsRun.Proof
variable {setup : Setup} (formed : setup.Formed) (provider standIn : Provider setup) (same : standIn.plans = provider.plans) (routines : provider.RoutinesForAll) {step : Stamping Seal setup.Places} {X Z : Type} {P : Placing setup.Places X Z}
  {modes : step.Made → Modes (setup.Places × Tag) setup.Weights setup.Safeguard ℕ} {Y : ∀ z, Outer (modes z)} (bridge : ∀ h, ∀ z ∈ (step.run.run h).support, (Y z).Bridges (setup.sealingUnder (step.bytes z)) (step.stamp z) h)
  {more : ℕ} (few : step.run.QueryBound more) (once : ∀ z cs files, ((step.stamp z).paste cs files).asExperimentStep.QueryBound (2 ^ 49)) (le : more ≤ 2 ^ 43) {budget : LinkBudget} (i : setup.Index)
variable (P) in
/-- The request holds, and sits in a batch that is admitted. -/
def Seated (i : setup.Index) (x : X) (z : Z) : Prop := setup.Holds i.1 i.2 (P.request x) ∧ (P.batch x z)[P.slot x]? = some (sent (P.request x)) ∧ setup.Admitted (P.key x) (P.batch x z)
theorem Seated.fits {i x z} (k : Seated P i x z) : P.Fits (fun i => setup.kernel.relation i.1) (fun i => (setup.kernel.IsRight · i.1.1 i.2.1)) (fun _ => setup.allows) (fun _ => provider.tables.admits) i x z :=
  ⟨⟨k.2.1, (provider.admits ..).2 k.2.2⟩, k.1.1, (relation_iff ..).2 k.1.2.1, fun _ v => (Final.Proof.oneVerdict setup i.1 i.2 k.1.2.1.1).unique ((right_iff ..).1 v) k.1.2.2⟩
theorem Seated.told {i x z} (k : Seated P i x z) : provider.tables.admits (P.key x) (P.batch x z) ∧ Keyed.AsRun.Proof.Told (setup.kernel.tells provider.tables i) (P.key x) (sent (P.request x)) (some (P.request x).bits) (P.batch x z) (P.slot x) := by
  obtain ⟨⟨-, valid, right⟩, sits, ok⟩ := k
  have lt : P.slot x < setup.schedules.slots := (List.getElem?_eq_some_iff.1 sits).1.trans_le (short ok)
  refine ⟨(provider.admits ..).2 ok, sits, setup.kernel.reports provider.tables i (P.key x) (P.batch x z), ?_, ?_⟩
  · simp only [Spun.tells, marked_shown sits, marked_all, List.map_cons, List.map_nil]
    exact congrArg (fun bit => PMF.pure (([bit], [P.slot x]), _)) (decide_eq_true ((relation_iff setup i.1 ..).2 valid))
  · rintro _ ⟨⟩
    have k := (shownRight provider i.1 i.2 _ _ ok _ lt).2; rw [textAt sits] at k
    exact (List.getElem?_map.trans (congrArg _ (List.getElem?_range lt))).trans (congrArg some ((provider.verdicts ..).trans ((Final.Proof.oneVerdict setup i.1 i.2 valid.1).unique (k valid) right)))
theorem tellsInOrder (W x) : ∀ b, ∀ told ∈ (setup.kernel.tells W x b).support, told.1.2.Pairwise (· ≤ ·) := fun _ _ m => (PMF.mem_support_pure_iff ..).1 m ▸ inOrder _
theorem evenAloneAt (b) : ((provider.aloneAsAsked step routines i).underRule endRule).Even () (fun _ => (0 : Fin 1)) (fun _ => false) b := by
  unfold Provider.aloneAsAsked Provider.bareBehind
  refine Service.EvenFrom.underRule (Service.EvenFrom.recast (who := fun _ => 0) (renews := fun _ => false) (Service.EvenFrom.after (fun _ => ?_) _) (Setup.addingBehind step fun _ => id) fun _ _ => ⟨rfl, rfl⟩) _
  exact evenAlone _ _ b
theorem evenRenewing : ((provider.renewingAsAsked step budget routines i).underRule endRule).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => budget := by
  unfold Provider.renewingAsAsked Provider.bareRenewingBehind
  refine Service.EvenFrom.underRule (Service.EvenFrom.recast (who := fun _ => 0) (renews := Option.isNone) (Service.EvenFrom.after (fun _ => ?_) _) (Setup.addingBehindLinked step fun _ => id) fun _ m => by cases m <;> exact ⟨rfl, rfl⟩) _
  exact evenWithin _ _ _ budget
include formed
include bridge in
theorem servesAlone : HoldsInEveryRun ((provider.aloneAsAsked step routines i).underRule endRule) ⟨provider.tables.admits, 1, 0, 1⟩ fun h v => ∃ z, z ∈ (step.run.run (endRule.on h)).support ∧
    (Y z).ServesAlone (setup.kernel.relation i.1) (setup.kernel.IsRight · i.1.1 i.2.1) (fun _ => setup.schedules.slots) (endRule.on h) (fun _ _ => True) v := by
  have k := Spun.servesOnceBehind (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp (fun _ => id) (provider.somePlaces, someTag) setup.kernel.forest (checked setup.accepted).1 (plannedAll provider).1
    (ownMeets provider (routines i)) formed (plansFree provider) bridge (provider.plans.links setup.schedules.pair) 1 0 1
  refine Compiler.Proof.underRule_of_found (property := fun h v => ∃ z, z ∈ (step.run.run h).support ∧ (Y z).ServesAlone _ _ _ h _ v) (fun run h v seen finds => ?_) fun _ _ _ => id
  obtain ⟨z, u, w, ⟨first, m, -, y⟩, rfl⟩ := k run h v seen finds
  exact ⟨z, u, first, m, trivial, y⟩
include bridge in
theorem servesRenewing (renews : provider.Renews budget) (turns) : HoldsInEveryRun ((provider.renewingAsAsked step budget routines i).underRule endRule) (Limits.withLinks ⟨provider.tables.admits, turns, 0, turns⟩) fun h v => ∃ z, z ∈ (step.run.run (endRule.on h)).support ∧
    (Y z).Serves (setup.kernel.relation i.1) (setup.kernel.IsRight · i.1.1 i.2.1) (fun _ => setup.schedules.slots) (endRule.on h) budget (fun _ _ => True) v := by
  obtain ⟨⟨-, links, -, light, -⟩, -⟩ := links_plain (S := setup.kernel) (planned provider) renews.1 rfl rfl rfl renews.2.2.2 0 0
  have k := Spun.servesBehind (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp (fun _ => id) (provider.somePlaces, someTag) provider.trees (checked setup.accepted).1 (plannedAll provider).1
    (ownMeets provider (routines i)) formed (plansFree provider) bridge links light budget turns 0 turns
  refine Compiler.Proof.underRule_of_found (property := fun h v => ∃ z, z ∈ (step.run.run h).support ∧ (Y z).Serves _ _ _ h budget _ v) (fun run h v seen finds => ?_) fun _ _ _ => id
  obtain ⟨z, u, w, ⟨first, m, -, y⟩, rfl⟩ := k run h v seen finds
  exact ⟨z, u, first, m, trivial, y⟩
include same few once le
theorem hidesAlone : ∃ ε, ZeroKnowledgeBy ((Setup.addingBehind step fun _ => id).simulator (standIn.bareSimulatorBehind step)) (provider.aloneAsAsked step routines i) (setup.kernel.tells provider.tables i)
    ⟨provider.tables.admits, provider.batchLimit, 2 ^ 64, 2 ^ 64⟩ ε ∧ ε + 1 / 2 ^ 250 ≤ keyedHidingError setup :=
  ⟨_, Once.Proof.addedBehind formed provider standIn same (routines i) (fun _ => id) few once _ _ _, Once.Proof.aloneSmall provider le_rfl le_rfl le⟩
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesRenewing [Lifetime] (renews : provider.Renews budget) : ∃ ε, ZeroKnowledgeBy (I := keyedTurns setup.Places) ((Setup.addingBehindLinked step fun _ => id).simulator (ServiceSimulator.after step.run fun made table =>
      ((standIn.taggedUnder (step.bytes made) standIn.tables standIn.trees).linkingSimulator (standIn.renewingUnder (step.bytes made) standIn.tables standIn.trees) table).within budget)) (provider.renewingAsAsked step budget routines i) (leakWithLinks (setup.kernel.tells provider.tables i))
    (Limits.withLinks ⟨provider.tables.admits, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) ε ∧ ε + 1 / 2 ^ 250 ≤ keyedHidingErrorWithLinks setup := by
  erw [← ownTells provider (routines i)]; rw [show provider.tables.admits = standIn.tables.admits from funext₂ fun _ _ => propext ((provider.admits ..).trans (standIn.admits ..).symm)]
  cases provider with | mk _ _ _ _ _ _ endTokens places => ?_
  cases same
  obtain ⟨⟨-, links, hopes, -, rare⟩, small⟩ := links_plain (S := setup.kernel) (planned standIn) renews.1 rfl rfl rfl renews.2.2.2 Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + more)
  exact ⟨_, Spun.hidesBehind (setup.names <| step.bytes ·) (step.bytes · |>.batch.length) (step.bytes · |>.indexFrame) (facts setup).2.1.some step.stamp (fun _ => id) (places, someTag) (standIn.somePlaces, someTag) (checked setup.accepted).1 (plannedAll standIn).1
    (ownMeets standIn (routines i)) formed (plansFree standIn) (checked setup.accepted).2.1 once few links hopes rare renews.2.1 Lifetime.turns (2 ^ 64) (2 ^ 64), (add_le_add_left small _).trans (Once.Proof.renewingSmall renews.2.2.1 le)⟩
end
section
variable {setup : Setup} (formed : setup.FormedOnce) (standIn provider : Provider setup) (same : standIn.plans = provider.plans) (routines : provider.RoutinesForAll) {X Z : Type} {P : Placing setup.Places X Z} {enters : X → Prop}
  {R : IndexedRelation setup.Index X Z Unit} {filler : X → Z} (seated : ∀ i x z, R.rel i x z → Seated P i x z ∧ enters x) (filled : ∀ w s x, setup.Holds w s (P.request x) → enters x → R.rel (w, s) x (filler x))
include formed same seated filled
attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy PublicFiles.outer
theorem alone : IsZKCPArgWith R (provider.argumentOn P routines enters) (bothExtracted setup.extractor setup.safeguardExtractor filler) (standIn.simulatorOn setup.stamping P formed.1) 0
    (fun a b => keyedError (a + b)) (withOpenings (keyedHidingError setup) provider.batchLimit) := by
  have c := PublicFiles.cheap formed setup.accepted
  refine ⟨?_, binds (OnRequests.soundness setup formed).1 (fun x _ => enters x) rfl fun w s x _ => filled w s x, fun i E valid => ?_⟩
  · have k := servesAlone (step := setup.stamping) (Y := fun _ => setup.outer) formed.1 provider routines (Once.Proof.bridged formed)
    refine Sealing.completeWithBits (Y := fun _ => setup.outer) (fun i x z ok => (seated i x z ok).1.fits provider) (fun h z _ c x π ⟨i, y, ok⟩ _ k => ?_) ⟨Nat.one_pos, le_rfl⟩ k
    exact passes (seated i x y ok).2 k
  obtain ⟨ε, zk, small⟩ := hidesAlone (step := setup.stamping) formed.1 provider standIn same routines c.1 c.2 (by norm_num) i
  have few : provider.batchLimit ≤ 2 ^ 15 := min_le_right ..
  refine Sealing.hidesWithBits (K := setup.sealing) (leak := setup.kernel.tells provider.tables i) (s := fun i => (provider.aloneAsAsked setup.stamping routines i).underRule endRule) (admits := fun _ => provider.tables.admits) (tellsInOrder _ i) (fun v x z e => (seated i x z (valid v x z e)).1.told provider) _ (evenAloneAt provider routines i) (by omega) (zk.underRule endRule_rare) fun q N => ?_
  unfold withOpenings; split_ifs with y; exacts [.inr ⟨y.symm, add_le_add small (price (by omega))⟩, .inl rfl]
theorem onCopies [Lifetime] {budget} (renews : provider.Renews budget) (some' : 0 < budget.batches) : IsZKCPArgUnderQuota R (provider.argumentOnCopiesOn P budget routines enters) (bothExtracted setup.extractor setup.safeguardExtractor filler)
    (standIn.simulatorOnCopiesOn setup.stamping P budget formed.1) P.copy budget 0 (fun a b => keyedError (a + b)) (withOpeningsOnCopies (keyedHidingErrorWithLinks setup) budget.links) := by
  have c := PublicFiles.cheap formed setup.accepted; have := Lifetime.most
  refine quota (Sealing.completeOnCopies (Y := fun _ => setup.outer) (G := fun h z _ => z ∈ (setup.stamping.run.run (endRule.on h)).support) (fun i x z ok => (seated i x z ok).1.fits provider) (fun h z c _ x π ⟨i, y, ok⟩ _ k => ?_) some' ⟨Nat.lt_succ_self _, le_rfl⟩ (servesRenewing formed.1 provider routines (Once.Proof.bridged formed) · renews _))
    (binds (OnRequests.soundness setup formed).1 (fun x _ => enters x) rfl fun w s x _ => filled w s x) fun i E valid keeps => ?_
  · exact passes (seated i x y ok).2 k
  obtain ⟨ε, zk, small⟩ := hidesRenewing (step := setup.stamping) formed.1 provider standIn same routines c.1 c.2 (by norm_num) i renews
  refine Sealing.hidesOnCopies (admits := fun _ => provider.tables.admits) (tellsInOrder _ i) (fun v x z e => (seated i x z (valid v x z e)).1.told provider) _ (evenRenewing provider routines i) (by omega) (zk.underRule endRule_rare) (.inr keeps) fun q N => ?_
  unfold withOpeningsOnCopies; split_ifs with y; exacts [.inr ⟨y.symm, .inr keeps, add_le_add small (price this)⟩, .inl rfl]
end
section
open Final.Keyed.Proof Rooms.Proof Rooms.Keyed.Proof Keyed.AsRun.Proof
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.Formed) {staff : rooms.Staff} (routines : staff.RoutinesForAll) {step : Stamping rooms.Seal rooms.Places} {X Z : Type} {P : Placing rooms.Places X Z}
  {A B : step.Made → Type} {modes : ∀ z, Modes (rooms.Places × Tag) (A z) (B z) ℕ} {Y : ∀ z, Outer (modes z)} (bridge : ∀ h, ∀ z ∈ (step.run.run h).support, (Y z).Bridges (rooms.sealingUnder (step.bytes z)) (step.stamp z) h)
  {more : ℕ} (few : step.run.QueryBound more) (once : ∀ z cs files, ((step.stamp z).paste cs files).asExperimentStep.QueryBound (2 ^ 49)) {budget : LinkBudget} (i : rooms.Index)
variable (P) in
/-- The request holds in its room, and sits in a batch that the tables can prove there. -/
def InRoom (T : rooms.Staff) (i : rooms.Index) (x : X) (z : Z) : Prop := let r := P.request x
  rooms.Holds (P.key x) i.1 i.2 r ∧ (rooms.setup (P.key x).1).WellFormed r.prompt r.reply ∧ (P.batch x z)[P.slot x]? = some (sent r) ∧ T.troupe.Fits i (P.key x) (P.batch x z)
theorem InRoom.fits {T : rooms.Index → rooms.Staff} {i x z} (k : InRoom P (T i) i x z) : P.Fits (fun i => (T i).troupe.relation i.1) (fun i => (T i).troupe.right i) (fun m => (rooms.setup m.1).allows) (fun i => (T i).troupe.Fits i) i x z :=
  have v := k.1.2.1.2 _ k.2.1; letI := Lifetime.shortest
  ⟨k.2.2, k.1.1, (relation_iff (T i) i.1 _ (P.key x).2 ..).2 v, fun _ u => (Final.Proof.oneVerdict _ _ _ v.1).unique (Keyed.Rooms.Proof.right (T i) u) k.1.2.2⟩
theorem InRoom.told {T : rooms.Staff} {i x z} (k : InRoom P T i x z) : T.troupe.Fits i (P.key x) (P.batch x z) ∧ Keyed.AsRun.Proof.Told (T.troupe.best.tells i) (P.key x) (sent (P.request x)) (some (P.request x).bits) (P.batch x z) (P.slot x) :=
  letI := Lifetime.shortest
  ⟨k.2.2.2, Keyed.AsRun.Rooms.Proof.told T (P.key x) someTag k.2.2.2 (k.1.2.1.2 _ k.2.1) (by rintro _ ⟨⟩; exact k.1.2.2) k.2.2.1⟩
theorem fitsOwn' {s w} (routine : Rooms.Routine staff s w) {x l} (k : routine.troupe.Fits (w, s) x l) : (adopting routine).troupe.Fits (w, s) x l := (congrFun₂ ((fits_adopting routine (w, s)).trans (if_pos rfl)) ..).mpr k
theorem fitsTotal {s w} (routine : Rooms.Routine staff s w) {x l} (total : ¬staff.first x.1) (takes : (rooms.setup x.1).Admitted x.2 l) : routine.troupe.Fits (w, s) x l :=
  (congrFun₂ ((fits_adopting routine (w, s)).trans (if_pos rfl)) ..).mp (fitted (adopting routine) x _ l (absurd · total) takes)
theorem fitsOwn {x l} (k : (routines i).troupe.Fits i x l) : (adopting (routines i)).troupe.Fits i x l := fitsOwn' _ k
theorem troupeInOrder {p I} [Big p] (C : Troupe p I) (x) : ∀ b, ∀ told ∈ (C.tells x b).support, told.1.2.Pairwise (· ≤ ·) := fun _ _ m => (PMF.mem_support_pure_iff ..).1 m ▸ inOrder _
theorem evenRooms : ((Rooms.renewingAsAsked step budget routines i).underRule endRule).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => budget := by
  unfold Rooms.renewingAsAsked Rooms.Routine.bareUnder Cards.Rooms.unruledUnder
  refine Service.EvenFrom.underRule (Service.EvenFrom.recast (who := fun _ => 0) (renews := Option.isNone) (Service.EvenFrom.after (fun _ => ?_) _) (Rooms.addingBehindLinked step fun _ => id) fun _ m => by cases m <;> exact ⟨rfl, rfl⟩) _
  exact evenWithin _ _ _ budget
include formed
include bridge in
theorem servesRooms (turns) : let T := adopting (routines i); HoldsInEveryRun ((Rooms.renewingAsAsked step budget routines i).underRule endRule) (Limits.withLinks ⟨T.troupe.Fits i, turns, 0, turns⟩) fun h v => ∃ z, z ∈ (step.run.run (endRule.on h)).support ∧
    (Y z).Serves (T.troupe.relation i.1) (T.troupe.right i) (fun m => (staff.troupe.room m.1).slots) (endRule.on h) budget (fun _ _ => True) v := by
  intro T
  have k := Rooms.Once.Proof.added formed (fun _ => id) bridge T budget i turns 0 turns
  simp only [Rooms.renewingAsAsked, adoptedUnder]
  refine Compiler.Proof.underRule_of_found (property := fun h v => ∃ z, z ∈ (step.run.run h).support ∧ (Y z).Serves _ _ _ h budget _ v) (fun run h v seen finds => ?_) fun _ _ _ => id
  obtain ⟨z, u, w, ⟨first, m, -, y⟩, rfl⟩ := k run h v seen finds
  exact ⟨z, u, first, m, trivial, y⟩
include few once in
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hidesRooms (renews : staff.Renews budget) (turns) : let T := adopting (routines i); ZeroKnowledgeBy (I := keyedTurns rooms.Places) ((Rooms.addingBehindLinked step fun _ => id).simulator
      (ServiceSimulator.after (I := turnsAt staff.tagged.Mode) step.run fun made => Cards.Rooms.simulatorUnder staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (step.bytes made)))) (Rooms.renewingAsAsked step budget routines i)
    (leakWithLinks (T.troupe.best.tells i)) (Limits.withLinks ⟨T.troupe.Fits i, turns, 2 ^ 64, 2 ^ 64⟩) (linkBound budget.links turns (2 ^ 64 + turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + more) (2 ^ 51)) := by
  intro T
  have k := Sealed.hides few fun z => acrossUnder (step.bytes z) formed T staff rfl renews turns (2 ^ 64 + turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) (2 ^ 64) i more
  have a := Outer.hidesLinked (named := rooms.named) (kept := fun _ => id) (a := T.troupe.Fits i) (told := T.troupe.best.tells i) (Rooms.Once.Proof.adds formed once)
    (fun m _ l y => (fits formed T _ m.1 m.2 _ l).2 y) (fun m _ l => Troupe.tells_tagged (C := T.troupe) _ m.1 m.2 _ l) k
  simp only [Rooms.renewingAsAsked, adoptedUnder]
  exact a
omit formed in
set_option exponentiation.threshold 400 in
theorem smallFirst {b more} (few : b ≤ 2 ^ 15) (le : more ≤ 2 ^ 43) : linkBound 0 b (2 ^ 64 + b * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + more) (2 ^ 51) + 1 / 2 ^ 250 ≤ 1 / 2 ^ 146 := by
  simp only [linkBound]; grw [few, le]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
end
attribute [local irreducible] PrivacyFor ZeroKnowledgeBy Rooms.sealing in
/-- Privacy for rooms from zero knowledge of the service: on the first copy, and in order and quota. -/
theorem roomsHide {kinds} {rooms : Rooms kinds} {X Z} {P : Placing rooms.Places X Z} {Shown IVK Pf} {D : Dress Shown _ IVK X _ Pf} {V R} {i : rooms.Index} {E S} {s : rooms.Index → Service (turnsShowing rooms.Places Tag Shown)} {budget : LinkBudget} {T : rooms.Staff} {more} (g : SealedInTurns S id) (le : more ≤ 2 ^ 43) (links : budget.links ≤ 2 ^ 15)
    (even : (s i).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => budget) (good : ∀ v x z, E v = some (x, z) → InRoom P T i x z) (zk : ∀ turns, ZeroKnowledgeBy S (s i) (leakWithLinks (T.troupe.best.tells i)) (Limits.withLinks ⟨T.troupe.Fits i, turns, 2 ^ 64, 2 ^ 64⟩)
      (linkBound budget.links turns (2 ^ 64 + turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + more) (2 ^ 51) + 1 / 2 ^ 250)) :
    let A := rooms.sealing.withBitsOnCopies someTag P D V budget.links s; let S := rooms.sealing.simulatorWithBitsOnCopies someTag P D budget.links g
    ((P.copy = fun _ => 0) → budget.links = 0 → PrivacyFor R A S (withOpenings (1 / 2 ^ 146) (min budget.batches (2 ^ 15))) i E) ∧
    ∀ [Lifetime], (∀ v x z, E v = some (x, z) → InTurns (fun _ => (0 : Fin 1)) P.copy (fun _ => budget) v.sessions x) → PrivacyFor R A S (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) i E := by
  refine ⟨fun first none => ?_, @fun _ keeps => ?_⟩
  · have few := min_le_right budget.batches (2 ^ 15)
    refine Sealing.hidesOnCopies (leak := T.troupe.best.tells i) (admits := fun _ => T.troupe.Fits i) (troupeInOrder T.troupe.best i) (fun v x z e => (good v x z e).told) g even (by omega) (zk (min budget.batches (2 ^ 15))) (.inl first) fun q N => ?_
    unfold withOpenings; split_ifs with y; swap; · exact .inl rfl
    exact .inr ⟨⟨by omega, y.1⟩, .inl (y.2.trans (min_le_left ..)), add_le_add (by rw [none]; exact smallFirst few le) (price (by omega))⟩
  have := Lifetime.most
  refine Sealing.hidesOnCopies (leak := T.troupe.best.tells i) (admits := fun _ => T.troupe.Fits i) (troupeInOrder T.troupe.best i) (fun v x z e => (good v x z e).told) g even (by omega) (zk Lifetime.turns) (.inr keeps) fun q N => ?_
  unfold withOpeningsOnCopies; split_ifs with y; exacts [.inr ⟨y.symm, .inr keeps, add_le_add (Keyed.Proof.smallLinked links le_rfl (by omega) (.inr rfl)) (price this)⟩, .inl rfl]
theorem sameRoom {kinds} {rooms : Rooms kinds} {a b : rooms.Places} (e : a.1 = b.1) : rooms.Holds a = rooms.Holds b := by obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; cases e; rfl
attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy Rooms.outer in
theorem inRooms {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) {staff : rooms.Staff} (routines : staff.RoutinesForAll) {X Z} (P : Placing rooms.Places X Z) {budget : LinkBudget} (renews : staff.Renews budget) (some' : 0 < budget.batches)
    {enters : X → Prop} {R : IndexedRelation rooms.Index X Z Unit} {filler} (filled : ∀ w s x, rooms.Holds (P.key x) w s (P.request x) → enters x → R.rel (w, s) x (filler x)) :
    let A := Rooms.argumentOn P budget routines enters; let S := staff.simulatorOn rooms.stamping P budget formed.1; let Good i x z := InRoom P (Rooms.Proof.adopting (routines i)) i x z
    HasIndexBindingWith R A (bothExtracted rooms.extractor rooms.safeguardExtractor filler) (fun a b => keyedError (a + b)) ∧ (∀ R' : IndexedRelation _ _ _ Unit, (∀ i x z, R'.rel i x z → Good i x z ∧ enters x) → HasCompletenessError R' A 0) ∧
    ∀ i (E : ViewEnv 256 _ X Z _), (∀ v x z, E v = some (x, z) → Good i x z) → ((P.copy = fun _ => 0) → budget.links = 0 → PrivacyFor R A S (withOpenings (1 / 2 ^ 146) (min budget.batches (2 ^ 15))) i E) ∧
      ∀ [Lifetime], (∀ v x z, E v = some (x, z) → InTurns (fun _ => (0 : Fin 1)) P.copy (fun _ => budget) v.sessions x) → PrivacyFor R A S (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) i E := by
  have c := Rooms.cheap formed
  refine ⟨binds (Rooms.OnRequests.soundness rooms formed).1 (fun x places => places.1 = (P.key x).1 ∧ enters x) rfl fun w s x key k e => filled w s x (sameRoom e.1 ▸ k) e.2, fun R' good => ?_, fun i E good => ?_⟩
  · refine Sealing.completeOnCopies (Y := fun _ => rooms.outer) (G := fun h z _ => z ∈ (rooms.stamping.run.run (endRule.on h)).support) (fun i x z ok => InRoom.fits (T := fun i => Rooms.Proof.adopting (routines i)) (good i x z ok).1) (fun h z c _ x π ⟨i, y, ok⟩ e k => ?_) some' ⟨Nat.lt_succ_self _, le_rfl⟩
      (servesRooms formed.1 routines (Rooms.Once.Proof.bridged formed) · _)
    exact passes ⟨congrArg (·.1) e, (good i x y ok).2⟩ k
  exact roomsHide _ (by norm_num) renews.2.1 (evenRooms routines i) good fun turns => (hidesRooms (step := rooms.stamping) formed.1 routines c.1 c.2 i renews turns).underRule endRule_rare
theorem seatedInRoom {kinds} {rooms : Rooms kinds} {staff : rooms.Staff} {seat} (seats : staff.Seats seat) (routines : staff.RoutinesForAll) {X Z} {P : Placing rooms.Places X Z} {i x z} (key : P.key x = Rooms.seatOf seat (P.request x)) (k : rooms.Holds (P.key x) i.1 i.2 (P.request x))
    (sits : (P.batch x z)[P.slot x]? = some (sent (P.request x))) (admitted : (rooms.setup (P.key x).1).Admitted (P.key x).2 [sent (P.request x)] → (rooms.setup (P.key x).1).Admitted (P.key x).2 (P.batch x z)) : InRoom P (Rooms.Proof.adopting (routines i)) i x z := by
  obtain ⟨j, fit⟩ := k.2.1.1; obtain ⟨total, fit, takes⟩ := seats ((P.request x).prompt, (P.request x).reply) j fit
  rw [← show P.key x = seat _ from key] at total fit takes
  exact ⟨k, fit, sits, Rooms.Proof.fitted _ _ i _ (absurd · total) (admitted takes)⟩
end Six

/-! ## The statements -/

namespace OnRequests
variable {setup : Setup} (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) (routines : provider.RoutinesForAll)
include formed samePlans
/-- **6.** The index is the model's weights and the safeguard; the key is both commitments; an instance is a request with its bits. One simulator, which sees only requests, serves all secrets and routines. -/
theorem isCommitAndProveArgument : let P := Placing.alone (fun _ => provider.somePlaces) id fun _ => 0
    IsZKCPArgWith setup.requestRelation (provider.argumentOn P routines fun _ => True) (bothExtracted setup.extractor setup.safeguardExtractor fun _ => ()) (standIn.simulatorOn setup.stamping P formed.1) 0
      (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpenings (keyedHidingError setup) provider.batchLimit) :=
  Six.alone formed standIn provider samePlans routines (fun _ _ _ k => ⟨⟨k, rfl, provider.takesAnyOne _ _ k.2.1.1⟩, trivial⟩) fun _ _ _ k _ => k
/-- **On renewed copies.** An instance also names its copy; privacy is asked of environments that keep order and quota. -/
theorem isCommitAndProveArgument_onCopies [Lifetime] (budget) (renews : provider.Renews budget) (serves : 0 < budget.batches) : let P := Placing.alone (fun _ => provider.somePlaces) Prod.fst Prod.snd
    IsZKCPArgUnderQuota (Single.namingCopy setup.requestRelation) (provider.argumentOnCopiesOn P budget routines fun _ => True) (bothExtracted setup.extractor setup.safeguardExtractor fun _ => ()) (standIn.simulatorOnCopiesOn setup.stamping P budget formed.1)
      (·.2) budget 0 (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpeningsOnCopies (keyedHidingErrorWithLinks setup) budget.links) :=
  Six.onCopies formed standIn provider samePlans routines (P := .alone (fun _ => provider.somePlaces) Prod.fst Prod.snd) (R := Single.namingCopy setup.requestRelation) (fun _ _ _ k => ⟨⟨k, rfl, provider.takesAnyOne _ _ k.2.1.1⟩, trivial⟩) (fun _ _ _ k _ => k) renews serves
/-- **In a shared batch.** The other requests and their bits stay hidden too. -/
theorem isCommitAndProveArgumentInBatch : let P := Placing.among fun _ => provider.somePlaces
    IsZKCPArgWith (setup.requestBatchRelation provider.somePlaces) (provider.argumentOn P routines fun x => setup.Enters provider.somePlaces (Placing.placed x))
      (bothExtracted setup.extractor setup.safeguardExtractor fun x => setup.filler (Placing.placed x)) (standIn.simulatorOn setup.stamping P formed.1) 0
      (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpenings (keyedHidingError setup) provider.batchLimit) :=
  Six.alone formed standIn provider samePlans routines (fun _ _ _ k => ⟨⟨k.1, Placing.among_sits k.2.1, k.2.2⟩, Proof.enters_of_admitted _ _ k.2.1 k.2.2⟩) fun _ _ _ k e => ⟨k, Proof.admitted_filler _ _ (Proof.valid_of setup k.2.1) e⟩
end OnRequests
namespace Rooms.OnRequests
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (staff : rooms.Staff) (routines : staff.RoutinesForAll)
include formed
section
variable (seat : List Token × List Token → rooms.Places) (seats : staff.Seats seat)
include seats
section
variable (count : ℕ) (serves : 0 < count ∧ count ≤ staff.serves)
include serves
/-- **6 for rooms.** The text picks a total room; score and bits are those of this room. -/
theorem isCommitAndProveArgument : let P := Placing.alone (seatOf seat) id fun _ => 0
    IsZKCPArgWith (rooms.requestRelation (seatOf seat) id) (argumentOn P ⟨0, count⟩ routines fun _ => True) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping P ⟨0, count⟩ formed.1) 0
      (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpenings (1 / 2 ^ 146) (min count (2 ^ 15))) :=
  let ⟨a, b, c⟩ := Six.inRooms formed routines (.alone (seatOf seat) id fun _ => 0) (budget := ⟨0, count⟩) ⟨by simp, Nat.zero_le _, serves.2⟩ serves.1 (R := rooms.requestRelation (seatOf seat) id) fun _ _ _ k _ => k
  have good i x z k := Six.seatedInRoom (P := .alone (seatOf seat) id fun _ => 0) (i := i) (x := x) (z := z) seats routines rfl k rfl id
  ⟨b _ fun i x z k => ⟨good i x z k, trivial⟩, a, fun i E valid => (c i E fun v x z e => good i x z (valid v x z e)).1 rfl rfl⟩
/-- **In a shared batch.** -/
theorem isCommitAndProveArgumentInBatch : let P := Placing.among (seatOf seat ·.1)
    IsZKCPArgWith (rooms.requestBatchRelation (seatOf seat ·.1)) (argumentOn P ⟨0, count⟩ routines fun x => rooms.Enters seat (Placing.placed x)) (bothExtracted rooms.extractor rooms.safeguardExtractor fun x => rooms.filler seat (Placing.placed x))
      (staff.simulatorOn rooms.stamping P ⟨0, count⟩ formed.1) 0 (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpenings (1 / 2 ^ 146) (min count (2 ^ 15))) :=
  let ⟨a, b, c⟩ := Six.inRooms formed routines (.among (seatOf seat ·.1)) (budget := ⟨0, count⟩) ⟨by simp, Nat.zero_le _, serves.2⟩ serves.1 (R := rooms.requestBatchRelation (seatOf seat ·.1)) fun _ _ _ k e => ⟨k, (Proof.batchFilled seats k.2.1 e).2⟩
  have good i x z (k : (rooms.requestBatchRelation (seatOf seat ·.1)).rel i x z) := Six.seatedInRoom (P := .among (seatOf seat ·.1)) seats routines rfl k.1 (Placing.among_sits k.2.1) fun _ => k.2.2
  ⟨b _ fun i x z k => ⟨good i x z k, Final.Proof.enters_of_admitted _ _ k.2.1 k.2.2⟩, a, fun i E valid => (c i E fun v x z e => good i x z (valid v x z e)).1 rfl rfl⟩
end
/-- **On renewed copies.** -/
theorem isCommitAndProveArgument_onCopies [Lifetime] (budget) (renews : staff.Renews budget) (serves : 0 < budget.batches) : let P := Placing.alone (fun x : Request × ℕ => seatOf seat x.1) Prod.fst Prod.snd
    IsZKCPArgUnderQuota (rooms.requestRelation (seatOf seat ·.1) Prod.fst) (argumentOn P budget routines fun _ => True) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping P budget formed.1) (·.2) budget 0
      (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) :=
  let ⟨a, b, c⟩ := Six.inRooms formed routines (.alone (fun x : Request × ℕ => seatOf seat x.1) Prod.fst Prod.snd) renews serves (R := rooms.requestRelation (seatOf seat ·.1) Prod.fst) fun _ _ _ k _ => k
  have good i x z k := Six.seatedInRoom (P := .alone (fun x : Request × ℕ => seatOf seat x.1) Prod.fst Prod.snd) (i := i) (x := x) (z := z) seats routines rfl k rfl id
  Six.quota (b _ fun i x z k => ⟨good i x z k, trivial⟩) a fun i E valid => (c i E fun v x z e => good i x z (valid v x z e)).2
end
/-- **With the key told.** An instance names room and places, first rooms too, however they were picked. Completeness and privacy are for the instances that the routine's tables can prove there, which may follow the secrets. -/
theorem isCommitAndProveArgument_keyTold [Lifetime] (budget) (renews : staff.Renews budget) (serves : 0 < budget.batches) : let P : Placing _ ((rooms.Places × Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2)
    IsZKCPArgWhereTaken (rooms.requestRelation P.key P.request) (fun secrets x _ => (rooms.setup x.1.1.1).WellFormed x.1.2.prompt x.1.2.reply ∧ (routines secrets).troupe.Fits secrets x.1.1 [sent x.1.2])
      (argumentOn P budget routines fun _ => True) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping P budget formed.1) (InTurn (·.2) budget) 0
      (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) := by
  intro P
  obtain ⟨a, b, c⟩ := Six.inRooms formed routines P renews serves (R := rooms.requestRelation P.key P.request) (filler := fun _ => ()) (enters := fun _ => True) fun _ _ _ k _ => k
  exact ⟨b _ fun i x z k => ⟨⟨k.1, k.2.1, rfl, Six.fitsOwn routines i k.2.2⟩, trivial⟩, a, fun i E valid keeps => (c i E fun v x z e => ⟨valid v x z e, (keeps v x z e).1.1, rfl, Six.fitsOwn routines i (keeps v x z e).1.2⟩).2
    fun v x z e => by simpa only [InTurns, decide_true, List.filter_true] using (keeps v x z e).2⟩
end Rooms.OnRequests
end KL.Final
