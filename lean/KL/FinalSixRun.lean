-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSixRun.lean: statement 6 on requests with bits behind the programs' yeses; what is told under a root is the root; providers exist. -/
import KL.FinalSixRoot
import KL.FinalRootWholeOnceRun
import KL.FinalGroupTiesOnce
import KL.FinalBits
import KL.PublishedProof
import KL.FinalDirect
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Main KL.Bond KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Bits
open OnRequest (Request Verifier)
namespace Six
theorem keyOf {J : Interface} {n Ix X W Y IVK Pf ask} {piece : J.Part → ℕ → Option Y} {seat} {D : Counter (J.withBits Y) n X W IVK Pf} {s : Ix → Service J} {V i h made}
    (m : made ∈ (((byIndex (fun i => D.argument (((s i).underRule endRule).withBits ask piece seat) V) V).C i).run h).support) : ∃ y ∈ ((s i).start.run (endRule.on h)).support, made.1 = D.key (y.1, y.2.1) := by
  obtain ⟨_, a, e⟩ := (PMF.mem_support_bind_iff ..).1 (CommitAndProve.run_bind .. ▸ m :); cases (PMF.mem_support_pure_iff ..).1 e
  obtain ⟨_, b, c⟩ := Ride.mem_bind (RandomizedOracleAlgorithm.run_toCommitAndProve .. ▸ a :); obtain ⟨_, -, rfl⟩ := Ride.mem_map_run c; obtain ⟨y, d, rfl⟩ := Ride.mem_map_run b
  exact ⟨y, run_underRule h _ ▸ d, rfl⟩
theorem further {I : Interface} {M P F X E U} {R : X → Recast I M P F} {back part same} {note : X → U} {first} {s : X → Service (I.also E)} {h y}
    (m : y ∈ (((Service.after first s).recast (Recast.rootedBehind R back part same note E)).start.run h).support) : ∃ x, ∃ a ∈ ((s x).start.run h).support, y.2.1.1.1.2.1 = a.2.1.2 := by
  obtain ⟨_, a, b⟩ := Ride.mem_bind m; obtain ⟨_, -, rfl⟩ := Ride.mem_map_run b; obtain ⟨x, -, c⟩ := Ride.mem_bind a; obtain ⟨z, d, rfl⟩ := Ride.mem_map_run c
  exact ⟨x, z, d, rfl⟩
/-- A choice for every index that holds the index where some member does. -/
theorem covering {W S : Type} {Team : W → Type} (told : ∀ {w}, Team w → S) (some : Σ w, Team w) : ∃ teams : W × S → Σ w, Team w, ∀ w (team : Team w), let i := (w, told team); i = ((teams i).1, told (teams i).2) :=
  ⟨fun i => if e : ∃ team : Team i.1, told team = i.2 then ⟨_, e.choose⟩ else some, fun w team => have e : ∃ t : Team w, told t = told team := ⟨team, rfl⟩; by
    exact (congrArg (Prod.mk w) e.choose_spec.symm).trans (congrArg (fun t : Σ w, Team w => (t.1, told t.2)) (dif_pos (t := fun e => ⟨w, e.choose⟩) (e := fun _ => some) e).symm)⟩
end Six

/-! ## What is told is the root -/

/-- **The key's first part is the commitment to a root whose rows are the weights**, and the verifier checks the twin and the request. -/
theorem OnRequests.argumentUnderARoot_commits {setup : Setup} {provider : Provider setup} {tie : Tied provider false} (holdings : tie.HoldingsForAll) {X Z} (P : Placing setup.Places X Z) (budget secrets hash) : let A := holdings.argumentOn P budget
    (∀ made ∈ ((A.C secrets).run hash).support, ∃ rows coins, made.1.1 = (commitRoot setup tie.root rows coins).evaluate hash ∧ OfTheRoot setup tie.root rows.1 secrets.1) ∧ ∀ told x proof, (A.V told x proof).run hash =
      PMF.pure ((twinToOnce setup tie.root told.1 proof.1.1 proof.1.2).evaluate hash && (setup.requestVerifier.verify (proof.1.1, told.2) (P.request x) proof.2).evaluate hash) := by
  refine ⟨fun made m => ?_, fun told x proof => (Six.runs (V := setup.requestVerifier.underRoot (twinToOnce setup tie.root)) (test := fun _ _ => True) ..).trans (congrArg _ ((congrArg₂ and (@decide_eq_true _ (_) trivial) (Verifier.underRoot_eq ..)).trans (Bool.true_and _)))⟩
  obtain ⟨y, a, e⟩ := Six.keyOf m; obtain ⟨z, b, c, u⟩ := Six.further a; obtain ⟨r, -, -, v⟩ := Six.begins _ _ _ _ b c
  let own := holdings secrets; let i : {g // g ∈ provider.kinds tie.only} := ⟨false, .head _⟩
  obtain ⟨o, _, w⟩ := Twinned.rootMade (honest := (provider.nodeUnder budget (setup.stamped setup.own z) own.routine.tables).honest) (R := (own.riding · |>.rider)) (i := i) (l := []) v (default, [])
  obtain ⟨coins, t⟩ := Twinned.rootCommits tie.bound ⟨_, own.hand i⟩ o.1.1.1 o.1.2 hash
  exact ⟨_, coins, (congrArg (·.1) e).trans ((congrArg (List.headD · (default, []) |>.1) u).trans (w.trans t)), ofTheRoot_ofEqual tie.accepted (by exact (own.hand i).equal.2)⟩
theorem Rooms.OnRequests.argumentUnderRoot_commits {kinds} {rooms : Rooms kinds} {staff : rooms.Staff} {tie : rooms.Tied (staff.plans 0) false} (holdings : HoldingsForAll tie) (room) {X Z} (P : Placing rooms.Places X Z) (budget secrets hash) :
    let A := holdings.argumentOn room P budget
    (∀ made ∈ ((A.C secrets).run hash).support, ∃ rows coins, made.1.1 = (commitRoot (rooms.setup 0) tie.root rows coins).evaluate hash ∧ OfTheRoot (rooms.setup 0) tie.root rows.1 secrets.1) ∧ ∀ told x proof, (A.V told x proof).run hash =
      PMF.pure (decide (proof.2.1.1.1.1 = (P.key x).1) && ((twinToOnce (rooms.setup room) tie.root told.1 proof.1.1 proof.1.2).evaluate hash && (rooms.requestVerifier.verify (proof.1.1, told.2) (P.request x) proof.2).evaluate hash)) := by
  refine ⟨fun made m => ?_, fun told x proof => (Six.runs (V := rooms.requestVerifier.underRoot (twinToOnce (rooms.setup room) tie.root)) (test := fun x places => places.1 = (P.key x).1) ..).trans (congrArg _ (congrArg₂ and (@decide_eq_decide _ _ (_) (_) |>.2 .rfl) (Verifier.underRoot_eq ..)))⟩
  obtain ⟨y, a, e⟩ := Six.keyOf m; obtain ⟨z, b, c, u⟩ := Six.further a; obtain ⟨r, -, -, v⟩ := Six.begins _ _ _ _ b c
  let own := (holdings secrets).1
  obtain ⟨o, _, w⟩ := Final.Twinned.rootMade (honest := (own.routine.nodeUnder budget (rooms.stamped rooms.own z)).honest) (R := own.rider) (i := ⟨false, .head _⟩) (l := []) v (default, [])
  obtain ⟨coins, t⟩ := Final.Twinned.rootCommits (staff.joined tie).bound ⟨_, own.hand⟩ o.1.1.1 o.1.2 hash
  exact ⟨_, coins, (congrArg (·.1) e).trans ((congrArg (List.headD · (default, []) |>.1) u).trans (w.trans t)), ofTheRoot_ofEqual (setup := rooms.setup 0) tie.accepted (by exact own.hand.equal.2)⟩
/-- For kits: at the weights of the crew that works at this index. -/
theorem Grove.Crews.argumentOn_commits {G : Grove} {under : Sets.UnderRoot G.sets} (crews : G.Crews) (checks : Checks under) {X} (P : Placing (Sets.Places G.sets) X Unit) (secrets hash) : ∀ made ∈ (((crews.argumentOn under P).C secrets).run hash).support,
    let maker := G.ties.maker G.root; ∃ rows coins, made.1.1 = (commitRoot (G.site (G.ties.memberOf maker)).member.base (G.ties.tie maker).root rows coins).evaluate hash ∧ ∀ kit, under.Of kit rows.1 ((crews secrets).1.1 kit) := fun made m => by
  obtain ⟨y, a, e⟩ := Final.Six.keyOf m; obtain ⟨z, b, c, u⟩ := Final.Six.further a
  obtain ⟨_, -, v⟩ := Ride.mem_bind c; obtain ⟨files, d, rfl⟩ := Ride.mem_map_run v
  obtain ⟨rows, coins, k, t⟩ := Twinned.rootOfFilesAt under (crews secrets).2 checks _ hash _ _ d
  exact ⟨rows, coins, (congrArg (·.1) e).trans ((congrArg (fun f => (f.1 G.root).1) u).trans k), t⟩

/-! ## Providers exist -/

/-- A provider's or a staff's own rule gives routines for all secrets, and any such routines have holdings under a root. -/
theorem routinesForAll_exist : (∀ {setup : Setup} (provider : Provider setup), Nonempty provider.RoutinesForAll ∧ ∀ (tie : Tied provider false) (routines : provider.RoutinesForAll), ∃ holdings : tie.HoldingsForAll, ∀ secrets, (holdings secrets).routine = routines secrets) ∧
    ∀ {kinds} {rooms : Rooms kinds} (staff : rooms.Staff), Nonempty staff.RoutinesForAll ∧ ∀ (tie : rooms.Tied (staff.plans 0) false) (routines : staff.RoutinesForAll), ∃ holdings : Rooms.HoldingsForAll tie, ∀ secrets, (holdings secrets).1.routine ≍ routines secrets := by
  refine ⟨fun provider => ⟨⟨fun _ => provider.routine ..⟩, fun tie routines => ?_⟩, fun staff => ⟨⟨fun i => (Rooms.routine_isTables staff.asAsked (safeguard := i.2) (weights := i.1) ⟨0, 0⟩).2.choose⟩, fun tie routines => ?_⟩⟩
  · choose hand _ using fun i => ownRoots_exist (routines i) tie.bound (tie.rows i) (tie.equal _)
    exact ⟨fun i => ⟨provider.endTokens, routines i, fun | ⟨false, _⟩ => hand i | ⟨true, k⟩ => nomatch k⟩, fun _ => rfl⟩
  choose own e using fun i => Rooms.holding_exists tie (routines i)
  exact ⟨fun i => ⟨own i, congrArg (·.1) (e i)⟩, fun i => (Sigma.mk.inj (e i)).2⟩
open Ends Single in
theorem Six.inAndOut {setup : Setup} (room : setup.schedules.terms.added + 2 ≤ setup.schedules.terms.upTo (min (Single.rows setup.schedules setup.layout) 1024)) (secrets : setup.Index) (c) (hc : c < 42) (listed : setup.allows [c]) :
    ∃ request : OnRequest.Request, request.prompt.head? = some c ∧ setup.requestRelation.rel secrets request () ∧ ¬setup.requestRelation.rel secrets { request with bits := request.bits + 1 } () := by
  have h := (Proof.facts setup).2.2.2; obtain ⟨two, small, start⟩ := h.2.1
  obtain ⟨room, free⟩ := Ends.Terms.le_upTo.1 room; unfold Ends.Manner.added at room
  let words := [0, 0, 0, 0, 0, 0, 0, 0, 0, setup.schedules.terms.start.getD 0]
  obtain ⟨y, next, hy⟩ := Published.Proof.next secrets.1 words; replace hy := hy setup.listed.2.2.2
  have fit : setup.WellFormed (c :: words) [y] := by
    refine ⟨hc, by simp [words]; exact start.trans_le (small.trans (by norm_num)), by simp [request, words], by simp [request, Ends.Request.length, words], by simp [request, words], by simp [request, words]; exact ⟨start, hy⟩,
      ⟨fun s m => by simp [request, Ends.Request.token, words, show setup.schedules.terms.start = some s from m], fun n m => by rw [show setup.schedules.terms.prompted = some n from m] at room; refine le_trans ?_ (promptRows_short (a := 0) (by omega)); simp [request, Ends.Request.length, promptRows, words] at room ⊢; omega⟩, ?_, fun k => (Nat.add_comm ..).trans_le (free k)⟩
    simp only [request, Ends.Request.length, words]; split_ifs <;> simp <;> omega
  obtain ⟨bits, right, one⟩ := Proof.oneVerdict setup secrets.1 secrets.2 fit
  refine ⟨⟨c :: words, [y], bits⟩, rfl, ⟨by simpa [PublicFiles.allows, Papers.allows, words] using listed, (Proof.files setup).own secrets.1.plain setup.listed.2.2.2 h fit fun i hi => ?_, right⟩, fun k => Nat.succ_ne_self _ (one _ k.2.2)⟩
  obtain rfl : i = 0 := by simpa using hi
  exact next
theorem Six.roomy {setup : Setup} {pin texts statement tokens} (read : setup.Read pin texts statement tokens) {plans veil report}
    (runs : Klp.checks setup.certificates setup.oneTimeNames setup.batchNames plans veil statement tokens pin texts = some report) (yes : report.yes) : setup.schedules.terms.added + 2 ≤ setup.schedules.terms.upTo (min (Single.rows setup.schedules setup.layout) 1024) := by
  obtain ⟨-, T, r, F, -, k, -⟩ := Klp.checks_eq (h := runs) (y := yes)
  obtain rfl : setup.schedules = T := congrArg Prod.fst (Except.ok.inj (read.read.1.symm.trans r))
  rw [read.read.2] at k; exact of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).2).2).2
/-- **6 on requests isn't empty behind klq's yes** on the plans, if the setup has weights: at all secrets and each listed score some request holds, and fails with other bits. -/
theorem OnRequests.providersExist (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) {plans veil report}
    (runs : Klp.checks setup.certificates setup.oneTimeNames setup.batchNames plans veil statement tokens pin texts = some report) (yes : report.yes) (some : Nonempty setup.Weights) :
    ∃ provider : Provider setup, provider.plans = plans ∧ 2 ^ 13 ≤ provider.batchLimit ∧ (∃ budget, provider.Renews budget ∧ 1 ≤ budget.links ∧ budget.batches = report.serves ∧ 2 ^ 13 ≤ budget.batches) ∧ Nonempty provider.RoutinesForAll ∧ Nonempty setup.Index ∧
      ∀ secrets : setup.Index, ∀ score < 42, setup.allows [score] → ∃ request : Request, request.prompt.head? = Option.some score ∧ setup.requestRelation.rel secrets request () ∧ ¬setup.requestRelation.rel secrets { request with bits := request.bits + 1 } () := by
  obtain ⟨provider, a, b, c, -⟩ := Direct.providersExist setup read runs yes some
  exact ⟨provider, a, b, c, (routinesForAll_exist.1 provider).1, ⟨some.some, provider.tables.blank⟩, fun secrets => Six.inAndOut (Six.roomy read runs yes) secrets⟩
namespace Beside
variable {J : Beside}
/-- Wherever a team holds the secrets, such a team works, and it takes each well-formed request at the places that a seat gives. -/
def Teams.Cover (teams : J.Teams) : Prop := ∀ weights (team : J.Team weights) kit seat, (J.site kit).provider.toStaff.Seats seat → ∀ (request : Request) room, ((J.sets kit).setup room).WellFormed request.prompt request.reply →
  ∀ copy, teams.Takes (.alone (fun _ : Unit => ⟨kit, seat (request.prompt, request.reply)⟩) (fun _ => request) copy) (weights, (some <| team.safeguards ·)) () ()
theorem teams_exist (some : Nonempty J.Weights) (teams : J.HasTeams) : ∃ teams : J.Teams, teams.Cover :=
  let ⟨t, k⟩ := Final.Six.covering (Team := J.Team) (fun team kit => Option.some (team.safeguards kit)) ⟨some.some, teams.some.some _⟩
  ⟨t, fun w team kit seat seats request room fit copy => let ⟨a, b, c⟩ := seats (request.prompt, request.reply) room fit; Teams.takes_total t _ (k w team) a b c⟩
end Beside
/-- The same for kits under one root. -/
theorem Grove.crews_cover {G : Grove} (some : Nonempty G.Weights) (crews : Nonempty (∀ weights, G.Crew weights)) : ∃ crews : G.Crews, ∀ weights (crew : G.Crew weights) kit seat, (G.site kit).provider.toStaff.Seats seat →
    ∀ (request : Request) room, ((G.sets kit).setup room).WellFormed request.prompt request.reply →
      ∀ copy, crews.Takes (.alone (fun _ : Unit => ⟨kit, seat (request.prompt, request.reply)⟩) (fun _ => request) copy) (weights, fun kit => Option.some (crew.secrets.own kit).2) () () :=
  let ⟨t, k⟩ := Final.Six.covering (Team := G.Crew) (fun crew kit => Option.some (crew.secrets.own kit).2) ⟨some.some, crews.some _⟩
  ⟨t, fun w crew kit seat seats request room fit copy => let ⟨a, b, c⟩ := seats (request.prompt, request.reply) room fit; Crews.takes_total t _ (k w crew) a b c⟩

/-! ## Behind the programs -/

section
variable [Lifetime] {twinPin : ByteArray} {twinTexts : Sources} {certificates : Run.Proofs} {twinPlans : Scrolls}
/-- **6 under a root**, as Once.underARoot_byThePrograms: there is a twin on this root, there are routines for all secrets, any such have holdings, and all holdings give the argument. -/
theorem OnRequests.underARoot_byThePrograms {setup : Setup} {pin texts statement tokens build} (read : setup.Read pin texts statement tokens) (sealed : setup.SealedAllAs build) (provider : Provider setup)
    (planned : plans false statement tokens certificates pin twinPin texts twinTexts twinPlans) (same : scrolls false provider.plans twinPlans = scrolls false twinPlans twinPlans)
    {told own files stamp} (passed : Once.TwinPassed setup twinPin twinTexts certificates told own files stamp 0) (budget) (renews : provider.Renews budget) (some : 0 < budget.batches) :
    ∃ tie : Tied provider false, (papers twinTexts = .ok (tie.root.papers, true) ∧ tie.root = rootOf tie.root.papers (laidOf twinTexts).1 certificates ∧ tie.plans = twinPlans) ∧
      (Nonempty provider.RoutinesForAll ∧ ∀ routines : provider.RoutinesForAll, ∃ holdings : tie.HoldingsForAll, ∀ secrets, (holdings secrets).routine = routines secrets) ∧
      (budget.batches ≤ batchesBeside false setup.schedules provider.plans tie.root → ∀ holdings : tie.HoldingsForAll, let error committerQueries proverQueries := withTwinOnce keyedErrorForMany (committerQueries + proverQueries) 1
        (let P := Placing.alone (fun _ => provider.somePlaces) id fun _ => 0;
          IsZKCPArgWith setup.requestRelation (holdings.argumentOn P budget) (bothExtracted (weightsUnder setup tie.root) setup.safeguardExtractor fun _ => ()) (tie.simulatorOn P budget sealed.formed.1.1) 0 error (onFirstCopy budget)) ∧
        let P := Placing.alone (fun _ => provider.somePlaces) Prod.fst Prod.snd
        IsZKCPArgUnderQuota (Single.namingCopy setup.requestRelation) (holdings.argumentOn P budget) (bothExtracted (weightsUnder setup tie.root) setup.safeguardExtractor fun _ => ()) (tie.simulatorOn P budget sealed.formed.1.1) (·.2) budget 0 error
          (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links)) := by
  obtain ⟨B, d, k⟩ := plans_give _ _ _ _ _ _ _ _ setup read planned same
  let t : Bound setup provider.plans false := ⟨_, _, _, k.1, k.2.1, k.2.2⟩
  obtain ⟨rows, equal⟩ := t.rows
  have formed := sealed.formed.1; have r := Once.Proof.rooted formed d passed
  obtain ⟨tie, e, e'⟩ : ∃ tie : Tied provider false, tie.root = rootOf B (laidOf twinTexts).1 certificates ∧ tie.plans = twinPlans := ⟨{ t with rows, equal }, rfl, rfl⟩
  dsimp only at r; rw [← e] at r
  refine ⟨tie, ⟨e ▸ d, by rw [e]; rfl, e'⟩, (routinesForAll_exist.1 provider).imp_right (· tie), fun few holdings => OnRequests.isCommitAndProveArgument_underARoot formed r.1 (Once.apartByTheChecks formed tie.beside) r.2.2 holdings budget renews some ?_⟩
  exact printedRoom provider tie.only some ⟨false, rfl⟩ (fun _ m => nomatch m) fun g t m => by cases g; exacts [Option.some.inj m ▸ few, nomatch m]
/-- **The same for rooms.** -/
theorem Rooms.OnRequests.underARoot_byThePrograms {kinds} {rooms : Rooms kinds} {pin : rooms.Room → ByteArray} {texts : rooms.Room → Sources} {statement : rooms.Room → Option String} {tokens : rooms.Room → String} {build : rooms.Room → String} (read : ∀ room, (rooms.setup room).Read (pin room) (texts room) (statement room) (tokens room))
    (sealed : ∀ room, (rooms.setup room).SealedAllAs (build room)) (noCollision : ∀ room other, IndexesApart (rooms.setup room) (rooms.setup other)) (staff : rooms.Staff)
    (planned : ∀ room, plans false (statement room) (tokens room) certificates (pin room) twinPin (texts room) twinTexts twinPlans) (same : scrolls false (staff.plans 0) twinPlans = scrolls false twinPlans twinPlans)
    {room told own files stamp} (passed : Final.Once.TwinPassed (rooms.setup room) twinPin twinTexts certificates told own files stamp 0) {seat} (seats : staff.Seats seat) (budget) (renews : staff.Renews budget) (some : 0 < budget.batches) :
    ∃ tie : rooms.Tied (staff.plans 0) false, (papers twinTexts = .ok (tie.root.papers, true) ∧ tie.root = rootOf tie.root.papers (laidOf twinTexts).1 certificates ∧ tie.plans = twinPlans) ∧
      (Nonempty staff.RoutinesForAll ∧ ∀ routines : staff.RoutinesForAll, ∃ holdings : HoldingsForAll tie, ∀ secrets, (holdings secrets).1.routine ≍ routines secrets) ∧
      (budget.batches ≤ batchesBeside false (rooms.files 0).schedules (staff.plans 0) tie.root → ∀ holdings : HoldingsForAll tie, let error committerQueries proverQueries := withTwinOnce keyedErrorForMany (committerQueries + proverQueries) 1
        let formed := (rooms.sealedAreFormedOnce sealed noCollision).1; let extractor {X Pf : Type} := bothExtracted (X := X) (Pf := Pf) (rooms.weightsUnder room tie.root) rooms.safeguardExtractor fun _ => ()
        (let P := Placing.alone (seatOf seat) id fun _ => 0; IsZKCPArgWith (rooms.requestRelation P.key id) (holdings.argumentOn room P budget) extractor (simulatorUnderRootOn tie P budget formed) 0 error (onFirstCopy budget)) ∧
        let P := Placing.alone (fun x : Request × ℕ => seatOf seat x.1) Prod.fst Prod.snd
        IsZKCPArgUnderQuota (rooms.requestRelation P.key Prod.fst) (holdings.argumentOn room P budget) extractor (simulatorUnderRootOn tie P budget formed) (·.2) budget 0 error (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links)) := by
  obtain ⟨B, d, k⟩ := plans_give _ _ _ _ _ _ _ _ _ (read 0) (planned 0) same
  have beside other : (rootOf B (laidOf twinTexts).1 certificates).beside (rooms.files other).schedules false zeroRequest := by
    obtain ⟨B', d', k'⟩ := plans_give _ _ _ _ _ _ _ _ _ (read other) (planned other) (X := twinPlans) rfl
    cases d.symm.trans d'; exact k'.2.2
  let t : Bound (rooms.setup 0) (staff.plans 0) false := ⟨_, _, _, k.1, k.2.1, k.2.2⟩
  obtain ⟨rows, equal⟩ := t.rows
  have formed := rooms.sealedAreFormedOnce sealed noCollision; have r := Final.Once.Proof.rooted (formed.2 room).1 d passed
  obtain ⟨tie, e, e'⟩ : ∃ tie : rooms.Tied (staff.plans 0) false, tie.root = rootOf B (laidOf twinTexts).1 certificates ∧ tie.plans = twinPlans := ⟨⟨_, _, _, k.1, k.2.1, beside, rows, equal⟩, rfl, rfl⟩
  dsimp only at r; rw [← e] at r
  refine ⟨tie, ⟨e ▸ d, by rw [e]; rfl, e'⟩, (routinesForAll_exist.2 staff).imp_right (· tie), fun few holdings =>
    Rooms.OnRequests.isCommitAndProveArgument_underARoot formed (Final.Once.apartByTheChecks (formed.2 0).1 (tie.beside 0)) r.1 r.2.1 r.2.2 seats renews some ?_ holdings⟩
  exact Rooms.printedRoom staff tie.only some ⟨false, rfl⟩ (fun _ m => nomatch m) fun g t m => by cases g; exacts [Option.some.inj m ▸ few, nomatch m]
end
namespace Beside
open Klp.Rooms
variable [Lifetime]
/-- **4 to 6 for sealed kits**, with bits, by one stand-in's simulators: seats, weights and teams exist; 4 and 5 hold for all routines that fit, and 6 for all teams. -/
def ServesSealedOnRequests (J : Beside) (formed : J.FormedOnce) (sealer : DeterministicOracleAlgorithm J.Seal) (asks : ℕ) : Prop :=
  ((∀ kit, ∃ seat, (J.site kit).provider.toStaff.Seats seat) ∧ Nonempty J.Weights ∧ J.HasTeams ∧ ∃ teams : J.Teams, teams.Cover) ∧ ∃ standIn : J.StandIn, let step := sealer.asExperimentStep
    (∀ (others : J.Others) (secrets : J.Secrets) (routines : Routines (J := J.runBy others) secrets), routines.Fit →
      ServesWithBits (I := J.keyedInterface.also J.Seal) () openingAt seatInTurn (routines.sealedOnceService step) J.limits (UnderTheSeal (step.underRule endRule) (OnceServedUnder (J := J.runBy others) secrets)) (AcceptedSealed (J := J.runBy others) secrets)
        (sealedBitsSimulator standIn.secrets formed standIn.tables step) (bitsLeak (J := J.runBy others) secrets) (J.onceError + Lifetime.turns / 2 ^ 166)) ∧
    ∀ teams : J.Teams,
      let With {X : Type} (P : Placing (Sets.Places J.sets) X Unit) := IsZKCPArgWhereTaken (requestRelation P.key P.request) (teams.Takes P) (teams.sealedArgumentOn sealer P)
        (bothExtracted (Sets.sealedExtractor J.sets) J.sealedSafeguards fun _ => ()) (standIn.simulatorOn (makingAfter step) (fun y => stamped y.1 y.2) stampsUnder P (Proof.formedOfOnce formed))
      let error committerQueries proverQueries := OnRequests.errorForBrought J.last (committerQueries + proverQueries + asks) 1
      With (X := Sets.Places J.sets × Request) (.alone (·.1) (·.2) fun _ => 0) (fun _ _ => True) 0 error (onFirstCopies J J.onceError) ∧
      With (X := (Sets.Places J.sets × Request) × ℕ) (.alone (·.1.1) (·.1.2) (·.2)) (InTurns (·.1.1.1) (·.2) (J.site · |>.budget)) 0 error (withOpeningsOnCopies J.onceError J.links)
theorem Six.sealedServe {J : Beside} (one : Sets.OneFrame J.sets) (formed : J.FormedOnce) (unlisted : ∀ kit room, ((J.sets kit).setup room).Unlisted) (room : J.HasRoom) (serves : ∀ kit, 0 < (J.site kit).budget.batches) (standIn : J.StandIn)
    (seats : ∀ kit, ∃ seat, (J.site kit).provider.toStaff.Seats seat) (some : Nonempty J.Weights) (teams : J.HasTeams) {sealer : DeterministicOracleAlgorithm J.Seal} {asks} (few : sealer.asExperimentStep.QueryBound asks) (small : asks ≤ 2 ^ 32) (ties : Sets.OnceTies (bare sealer)) :
    J.ServesSealedOnRequests formed sealer asks :=
  ⟨⟨seats, some, teams, teams_exist some teams⟩, standIn, fun _ _ => (routinesServeSealedFilesWithBits formed room standIn _ (ManyProofsKit.qb_mono small few)).1,
    fun teams => isCommitAndProveArgumentOnRequestsForSealedFiles one formed unlisted room serves standIn teams sealer few small ties⟩
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}
  (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
  (budget : Fin (last + 1) → LinkBudget) (batches : ∀ kit, (budget kit).batches ≤ min (lines kit 0).serves (2 ^ 15)) (serves : ∀ kit, 0 < (budget kit).batches) (yes : beside (List.ofFn fun kit => (lines kit 0, (budget kit).links)))
  (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) (kept : Sets.Kept sets) (formed : Sets.AllFormedOnce sets) (unlisted : ∀ kit room, ((sets kit).setup room).Unlisted) (read : ∀ kit, (sets kit).Read) (masters : Masters sets (lines · 0))
  (parts : ∀ i j, masters.of i = masters.of j → ((sets i).setup 0).part ((read i).statement 0) = ((sets j).setup 0).part ((read j).statement 0))
include lined fit batches yes free kept in
omit [Lifetime] in
/-- **Teams exist behind klr's yeses**: at all weights and safeguards, one for each master, a team works that takes each well-formed request at its seat. -/
theorem teamsOnMasters : ∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧
    let J : Beside := ⟨last, masters.count, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, masters.of, masters.keeper, masters.keeps, alike⟩
    (∀ kit, ∃ seat, (staff kit).Seats seat) ∧ Nonempty J.Weights ∧ J.HasTeams ∧ ∃ teams : J.Teams, teams.Cover :=
  let ⟨staff, alike, a, ⟨_, _, seats, _, any⟩, teams, _⟩ := checkedOnMasters sets lined fit budget batches yes free kept masters
  ⟨staff, alike, a, seats, any, teams, teams_exist any teams⟩
include lined fit batches serves yes free kept unlisted parts
/-- **Behind the yeses of checkedOnMasters**. Short and long bf16 on one commitment have one text of the model, so they are a case. -/
theorem sealedOnMastersOnRequests (text : Sets.OneText read) :
    ∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧
    let J : Beside := ⟨last, masters.count, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, masters.of, masters.keeper, masters.keeps, alike⟩
    J.ServesSealedOnRequests formed.2.1 (onceSealing (J := J) read) ((last + 1) * 2218) := by
  obtain ⟨staff, alike, a, ⟨one, room, seats, ⟨s⟩, some⟩, teams, -⟩ := checkedOnMasters sets lined fit budget batches yes free kept masters
  refine ⟨staff, alike, a, ?_⟩
  intro J
  have kits := Proof.fewKits room
  obtain ⟨few, ties⟩ := onceSealing_ties (J := J) read one text kept unlisted fun kit => parts _ _ (masters.keeps _).symm
  exact Six.sealedServe (J := J) one formed.2.1 unlisted room serves s seats some teams few (by change last + 1 ≤ _ at kits; omega) ties
end Beside
end KL.Final
