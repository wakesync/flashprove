-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HallOnceSites.lean: a hall whose one-time proofs hash fixed tags: its services and their sizes. After KL/FinalKeyedHall. -/
import KL.SeatOnce
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
theorem _root_.KL.Troupe.facts_named {p I} [Big p] {C : Troupe p I} (N : Names C.Mode) {x : C.Secrets} {F : C.Mode → List ClientRequest → Prop} {Q : Prop} {a b : ℕ} (k : (∀ m l, F m l → C.Met x m l) ∧ (Q → ∀ m, C.Met x m []) ∧ Nonempty C.S.Mode ∧ (a ≤ C.H.serves ∧ b ≤ C.H.spare) ∧
    ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53) : let D := C.named N
    (∀ m l, F m l → D.Met x m l) ∧ (Q → ∀ m, D.Met x m []) ∧ Nonempty D.S.Mode ∧ (a ≤ D.H.serves ∧ b ≤ D.H.spare) ∧ ∀ i, 37 * (D.room i).slots + effort ((D.room i).online false) + effort ((D.room i).online true) + D.S.index.counts.sum + 9 ≤ 2 ^ 53 := k
theorem _root_.KL.Fleet.measures_named {F : Fleet p128} (y : ∀ i, Names (F.C i).Mode) {a b} (k : (∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ a) ∧ (∀ i r c, effort (((F.C i).room r).online c) ≤ b) ∧
      (∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) ∧
      ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach) : let E := F.named y
    (∀ i c, ((E.C i).S.plansOf (E.C i).H c).size ≤ a) ∧ (∀ i r c, effort (((E.C i).room r).online c) ≤ b) ∧ (∀ i c, ∀ q ∈ ((E.C i).S.plansOf (E.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) ∧ (∀ i, (E.C i).H = (F.C i).H) ∧
    ∀ j, ∑ i, ∑ c with E.base i c = j, ((E.C i).points false c + (E.budget i).links * (E.C i).points true c) + 2 ≤ ((E.C (E.owner j).1).stamp (E.owner j).2).reach := by
  have e i := Fleet.same_named (F := F) (y := y) i
  exact ⟨fun i c => (e i).2.1 c ▸ k.1 i c, fun i r c => (e i).2.2 r c ▸ k.2.1 i r c, fun i c => (e i).2.1 c ▸ k.2.2.1 i c, fun _ => rfl, fun j => by simp only [(e _).1, Fleet.stamp_named]; exact k.2.2.2 j⟩
theorem _root_.KL.Troupe.shares_named {p I} [Big p] {C : Troupe p I} {N : Names C.Mode} {g x a r w d} (k : Spun.Shares (C.named N).S (C.named N).H (C.named N).W g x a r w d) : Spun.Shares C.S C.H C.W g x a r w d := by cases g <;> exact k
theorem Seat.Tie.sharesStamped {s : Seat} {T g} (t : s.Tie T g) (made) {x a r w d} (k : let C := s.stampedTroupe T made; Spun.Shares C.S C.H C.W g x a r w d) :
    t.site.member.base.kernel.Shares _ (t.site.member.footing t.tables).tables g (t.own x) a (t.draws r) w d := t.sharesTagged (Troupe.shares_named (C := s.tagged T) k)
namespace Hall
variable {G : Floor} (J : Hall G) (t : Fin J.n → Stamps)
def nstar : Compiler.Star ℕ := ⟨J.n, J.m, J.k, fun i => (J.seat i).stampedNode (J.tables i) (t i), fun j => (J.joined (J.maker j)).free.stock (J.joined (J.maker j)).blank,
  fun e => (J.joined e).free.bond ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0), J.memberOf, J.rootOf⟩
def nfleet : Fleet p128 := ⟨_, _, G.size, _, fun i => (J.seat i).stampedTroupe (J.tables i) (t i), fun i => (J.seat i).plans.links (J.seat i).papers.pair, fun i => (J.seat i).linksAt, fun i => (J.seat i).someTagged, fun i => (J.seat i).budget, J.master, J.owner⟩
theorem nfleet_eq : nfleet J t = J.tfleet.named fun i : Fin J.n => (J.seat i).stampedNames (t i) := rfl
variable {J}
def Secrets.nhands (x : J.Secrets) (t : Fin J.n → Stamps) : (nstar J t).Secrets := ⟨x.own, fun j => (J.joined (J.maker j)).secret (x.tied _), fun e r d => ((J.joined e).secret (x.tied e), (J.tie e).draws r.1, Tied.retape [(J.joined e).told.1.tail - 1, (J.joined e).told.1.rows - 1] d)⟩
namespace Once
variable (x : J.Secrets)
def outset (i drawn) := Kits.outset ((J.seat i).stampedNode (J.tables i) (t i)) (x.own i) (((J.seat i).stampedTroupe (J.tables i) (t i)).written G.size (drawn ∘ J.master i))
/-- As Hall.seats and Hall.asRun, below classes, with provers that hash tags. -/
def seats : Service J.tseated := (Kits.together (I := Ride.Linked Unit ℕ) G.draw (fun i => ((J.seat i).stampedNode (J.tables i) (t i)).service (x.own i)) (outset t x)).also fun state => (nstar J t).files (x.nhands t) fun i => (state.1 i).2.2.1
def tagged : Service J.tcourt := court _ Compiler.Joint.noStock (member _ (seats t x) fun j => (noNode j).service j.elim0) Compiler.Joint.noRoot
def seatsFrom (drawn : Fin G.masters → Kits.Master (Slot p128 G.size)) : type_of% (seats t x).start := (RandomizedOracleAlgorithm.each fun i => outset t x i drawn).bind fun a => ((nstar J t).files (x.nhands t) fun i => (a i).2.2.2.2.1).bind fun files =>
  .done (default, (fun i => ((a i).1, (a i).2.1), files), fun i => (a i).2.2, [])
def startFrom : G.Drawn → type_of% (tagged t x).start := courtFrom _ Compiler.Joint.noStock (seats t x) _ (seatsFrom t x) Compiler.Joint.noRoot
def seatsProgram := Compiler.Joint.program ((nfleet J t).sites x.own) ((nfleet J t).firsts x.own) ((nstar J t).files (x.nhands t))
def program := courtProgram Entry.Judge.Pairs Compiler.Joint.noStock (seatsProgram t x) noNode
def programFrom : G.Drawn → type_of% (program t x).start := courtProgramFrom _ Compiler.Joint.noStock (seatsProgram t x) _ (Compiler.Joint.programFrom ((nfleet J t).sites x.own) ((nfleet J t).firsts x.own) ((nstar J t).files (x.nhands t)))

/-! ## Proofs -/

open _root_.KL.Final.Joined
open Halls.Proof (Started blanks unnarrowed named)
variable [formed : J.Formed]
variable (J) in
set_option maxHeartbeats 1600000 in
theorem facts (i T) (x : (J.seat i).Secrets) (renews : (J.seat i).Renews) : let s := J.seat i; let C := s.stampedTroupe T (t i); (∀ (m : s.Tagged) l, s.FitsTagged T x m l → C.Met x m l) ∧ (s.Quiet x → ∀ m, C.Met x m []) ∧ Nonempty C.S.Mode ∧ (s.budget.batches ≤ C.H.serves ∧ s.budget.links * Scrolls.reads s.papers.pair ≤ C.H.spare) ∧
    ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 :=
  have k := Troupe.facts_named (C := (J.seat i).tagged T) ((J.seat i).stampedNames (t i)) (Keyed.facts J i T x renews)
  cast (by computes) k
omit formed in
theorem framed : J.tfleet.Framed fun i : Fin J.n => (J.seat i).stampedNames (t i) := fun i c => (Seat.framedAt ..).trans ((congrArg (·.2.2.2) (J.alike i c).2.1).trans (Seat.framedAt ..).symm)
theorem ready : (nfleet J t).Ready := nfleet_eq J t ▸ (Keyed.ready (J := J)).named (framed t)
set_option maxHeartbeats 800000 in
theorem masters (blank : ∀ i, (J.seat i).Secrets) : ((nfleet J t).sites blank).masters = G.draw := have k := Fleet.masters_named (F := J.tfleet) (blank := blank) Keyed.ready (framed t) blank; k.trans (Keyed.masters blank)
variable {x}
theorem tied (k : Tied x) : (nfleet J t).Tied x.own := Fleet.Tied.named (F := J.tfleet) (Keyed.tied k)
variable (x) (standIn : J.Secrets)
abbrev sites := (nfleet J t).narrowed standIn.own x.own fun i => (J.seat i).FitsTagged (J.tables i) (x.own i)
/-- Below classes and routes. -/
abbrev bareSeats : Service J.tseated := service (sites t x standIn) ((nstar J t).files (x.nhands t)) x.own
abbrev bare : Service J.tcourt := court _ Compiler.Joint.noStock (member _ (bareSeats t x standIn) fun j => (noNode j).service j.elim0) Compiler.Joint.noRoot
abbrev tellsAt (w : Who 0) : VerifiableInference.Batch (J.TTurn w) → Option (List Bool × List ℕ) × Option (List ℕ) := w.told (leakOfAll fun i => ((sites t x standIn).node i).tells (x.own i)) (none, none) fun j => (noNode j).tells j.elim0
abbrev tells := leakOfAll fun i => tellsAt t x standIn (who i)
abbrev takesAt (w : Who 0) : J.TTurn w → List ClientRequest → Prop := w.admits (fun m => ((sites t x standIn).node m.1).takes m.2) fun j => (noNode j).takes
abbrev inner [Lifetime] (q : ℕ) : Limits J.tcourt.Mode := .all (fun i => takesAt t x standIn (who i)) Lifetime.turns q (2 ^ 64)
abbrev bareFrom : G.Drawn → type_of% (bare t x standIn).start := courtFrom _ Compiler.Joint.noStock (bareSeats t x standIn) _ (serviceFrom (sites t x standIn) ((nstar J t).files (x.nhands t)) x.own) Compiler.Joint.noRoot
theorem program_eq : Compiler.Joint.program (sites t x standIn) ((nfleet J t).firsts standIn.own) ((nstar J t).files (standIn.nhands t)) = seatsProgram t standIn := narrow_program ((nfleet J t).sites standIn.own) ..
variable {x standIn}
theorem apart (room : J.HasRoom) (e y) (b : ((nstar J t).bond e).Begins y) : ¬ Compiler.Joint.First ((nfleet J t).sites standIn.own).toKits y ∧ ∀ j, ¬ Star.Begins ((nstar J t).stock j).part y := by
  obtain ⟨d, rfl⟩ : ∃ d, y = chainInput Ride.zeros "batch" ((J.joined e).root.papers.describe ++ d) := (freeFacts (J.joined e)).2.2.2.2.1 ▸ b
  have fit : ∀ a ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], Ride.Fit a := by simp [Ride.Fit]; decide
  have no {l u v} (m : l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"]) (e : chainInput Ride.zeros "batch" u = chainInput Ride.zeros l v) : False := by
    obtain rfl := (Ride.chainInput_inj Ride.length_zeros Ride.length_zeros (fit _ (.head _)) (fit _ (.tail _ m)) e).2.1; simp at m
  refine ⟨fun f => (Fleet.first_form _ f).elim (fun ⟨i, m, d, u⟩ => (J.seat i).farFromStamped (J.tables i) (t i) (room.apart e i) (clash u).2) fun ⟨_, m, _, u⟩ => no m u, fun j ⟨_, b⟩ => ?_⟩
  let f := (J.joined (J.maker j)).free.front
  exact b.elim (no (l := bif f then "weights" else "safeguard") (by cases f <;> simp)) (no (l := bif f then "sample" else "sample2") (by cases f <;> simp) ·.2)
theorem measures (room : J.HasRoom) : let F := nfleet J t; (∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ G.size) ∧ (∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53) ∧
    (∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) ∧ (∀ i, (F.C i).H = (J.tfleet.C i).H) ∧
    ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach := by
  let F := J.tfleet
  have k : (∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ G.size) ∧ (∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53) ∧ (∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) ∧
      ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach :=
    ⟨fun i => fun | false => (le_max_left ..).trans (room.few.2.2 i).2 | true => (le_max_right ..).trans (room.few.2.2 i).2,
      fun i r c => show effort ((((J.seat i).tagged (J.tables i)).room r).online c) ≤ _ from le_trans (by cases c <;> omega) ((Keyed.facts J i (J.tables i) ((J.seat i).blank (J.tables i)) (room.renews i)).2.2.2.2 r), fun i c => (Seat.forms _ _ c).2.2.2 (room.spares i c),
      fun j => (congrArg (· + 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => (Seat.forms _ (J.tables i) c).2.2.1)).trans_le ((room.tails j).trans_eq (congrArg Stamp.reach (Seat.forms ..).1).symm)⟩
  exact Fleet.measures_named _ k
set_option maxHeartbeats 800000 in
theorem alone (x) {standIn : J.Secrets} (room : J.HasRoom) (quiet : standIn.Quiet) : let T := sites t x standIn
    (∀ i, ∃ bounds opens, Nonempty ((T.node i).Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ opens (2 ^ 53 + 2 ^ 48))) ∧ J.m ≤ 32 ∧ ∀ r, ((nstar J t).files (x.nhands t) r).QueryBound (2 ^ 60) := by
  intro T
  have f (y : J.Secrets) i := facts J t i (J.tables i) (y.own i) (room.renews i)
  have node i : ∃ bounds opens, Nonempty ((T.node i).Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ opens (2 ^ 53 + 2 ^ 48)) := have r := (ready (J := J) t).steady i; ⟨_, _, r.1.1.nodeGood (C := (nfleet J t).C i) (L := (nfleet J t).L i) (trees := 2 ^ 26) (budget := (nfleet J t).budget i) (first := (nfleet J t).first i) (e := 2 ^ 53) (blank := standIn.own i)
    (V := (· = x.own i)) (admits := (J.seat i).FitsTagged (J.tables i) (x.own i)) r.1.2 r.2.1 (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(f x i).1 m l a, (f standIn i).2.1 (quiet i) m]) (by norm_num) (f x i).2.2.1.some (f x i).2.2.2.2 (Nat.add_comm ..).le r.2.2 ⟨le_rfl, le_rfl⟩ (f x i).2.2.2.1.2⟩
  have m : J.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective J.makes)).trans (Fintype.card_fin _).le)).trans room.few.1.2
  have most := room.few.1
  refine ⟨node, m, fun r => ?_⟩
  let S := onSites T (nstar J t) J.memberOf
  rw [show (nstar J t).files (x.nhands t) = S.files ⟨x.own, (x.nhands t).y, (x.nhands t).data⟩ from rfl]
  exact QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (J.m * (2 ^ 53 + 2 ^ 48 + 2) + J.k * (2 * (2 ^ 53 + 2 ^ 48) + 7)) ≤ _ by omega)
    (Star.files_few (S := S) (fun i => let ⟨_, _, ⟨g⟩⟩ := node i; FewAlg.queryBound (g.turn.2 _ _).1.2) (fun j => ⟨_, _, ⟨Ridden.stockGood (each (J.joined (J.maker j))) _⟩⟩)
      fun e _ _ _ _ => Ridden.few_made (each (J.joined e)) ((freeFacts _).2.2.2.1.trans (Nat.le_add_right ..)) ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0) _ _ _ _)
set_option maxHeartbeats 800000 in
theorem raw [Lifetime] (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (k : Tied x) : let T := sites t x standIn; let files (y : J.Secrets) := (nstar J t).files (y.nhands t)
    let sizes : ProverSizes := ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩
    (∃ bounds, Nonempty (T.Good bounds sizes (2 ^ 26) (2 ^ 48) (2 ^ 53))) ∧ (∀ i, ∃ bounds opens, Nonempty ((T.node i).Good bounds sizes opens (2 ^ 53 + 2 ^ 48))) ∧ ∀ y r, (files y r).QueryBound (2 ^ 60) := by
  intro T files sizes
  choose places shows wide some fit using room.members
  have f (y : J.Secrets) i := facts J t i (J.tables i) (y.own i) (room.renews i)
  obtain ⟨size, work, only, -, tails⟩ := measures t room
  obtain ⟨spare, ⟨good⟩⟩ := Fleet.good (ready t) (tied t k') size (x := x.own) (admits := fun i => (J.seat i).FitsTagged (J.tables i) (x.own i)) (fun i m l => ⟨(f x i).1 m l, (f standIn i).2.1 (quiet i) m⟩)
    work (fun i => (f x i).2.2.2.1.1) only wide
  exact ⟨⟨_, ⟨good⟩⟩, (alone t x room quiet).1, fun y => (alone t y room quiet).2.2⟩
end Once
end Hall
end KL.Final
