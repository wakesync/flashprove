-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.JointSource.Defs
/-! The seats with their roots. The proofs follow KL/FinalJointHall. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option maxHeartbeats 1600000
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts
theorem Chair.factsTagged (s : Chair) (T x) (formed : s.Formed) (renews : s.Renews) : let C := s.tagged T; (∀ m l, s.FitsTagged T x m l → C.Met x m l) ∧ (s.Quiet x → ∀ m, C.Met x m []) ∧ Nonempty C.S.Mode ∧
    (s.budget.batches ≤ C.H.serves ∧ s.budget.links * Scrolls.reads s.papers.pair ≤ C.H.spare) ∧
    ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 :=
  ⟨Chair.met _ _ formed, fun q m => Chair.met _ _ formed m [] (Chair.idle _ _ _ q _), (s.facts T x renews).2.2⟩
set_option maxHeartbeats 1600000 in
theorem Chair.factsStamped (s : Chair) (T x made) (formed : s.Formed) (renews : s.Renews) : let C := s.stampedTroupe T made; (∀ (m : s.Tagged) l, s.FitsTagged T x m l → C.Met (s.hold T made x) m l) ∧ (s.Quiet x → ∀ m, C.Met (s.hold T made x) m []) ∧ Nonempty C.S.Mode ∧
    (s.budget.batches ≤ C.H.serves ∧ s.budget.links * Scrolls.reads s.papers.pair ≤ C.H.spare) ∧
    ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 :=
  have k := Troupe.facts_named (C := s.tagged T) (s.stampedNames made) (s.factsTagged T x formed renews)
  _root_.cast (by computes) k
namespace Chair.TieBy
variable {s : Chair} {T g} (t : s.TieBy T g)
theorem shape (made b) : ((s.stampedTroupe T made).node (s.plans.links s.papers.pair) s.someTagged b (2 ^ 26) s.budget).shape = t.site.member.base.copyShape := by cases t; exact by funext c; cases c <;> rfl
theorem shares (made) {x a r w d} (k : let C := s.stampedTroupe T made; Spun.Shares C.S C.H C.W g (s.hold T made x) a r w d) : t.site.member.base.kernel.Shares _ (t.site.member.footing t.tables).tables g (t.own x) a (t.draws r) w d := by
  have k := Troupe.shares_named k; cases t; exact k
end Chair.TieBy

theorem hides_of_below {I : Interface} [Inhabited I.Package] {A B} {s : Service I} {P : Star.Program I A B} {told limits ε} (near : Star.Below s.world (P.world told) limits ε) :
    ZeroKnowledgeBy (P.simulator.extend (Star.same _).remembering) s (fun b => PMF.pure (told b)) limits ε :=
  Star.remembered fun run => Star.Program.lazy _ _ run ▸ near.near run

namespace HallBy
open _root_.KL.Final.JoinedBy Compiler.Joint
variable {G : FloorBy} {J : HallBy G} {x : J.Secrets}
theorem plainSteady (i) : type_of% (Chair.steadyTagged (J.tables i) (J.formed i)) := Chair.steadyTagged (J.tables i) (J.formed i)
theorem stamp_eq (i c) : (J.fleet.C i).stamp c = { (J.plain.C i).stamp c with frame := (J.seat i).frame c } := (Fleet.stamp_named (F := J.plain) ..).trans (congrArg (fun frame => ({ (J.plain.C i).stamp c with frame } : Stamp p128)) (Chair.framedAt ..))
theorem ready : J.fleet.Ready := ⟨fun i => let ⟨a, b, c⟩ := plainSteady (J := J) i; let y := (J.seat i).stampedNames (J.marks i); ⟨⟨a.1.named _, a.2.namedLink _⟩, PairLinks.passes_named y.bound y.guardBound b, c⟩, fun j => (J.owns j).1, fun i c => have k := J.alike i c
  ⟨k.1, (Chair.forms ..).1.trans (Eq.trans (by rw [k.2.1]; rfl) (Chair.forms ..).1.symm), fun y => (congrArg Index.pieces (Chair.forms _ _ _ c).2.1).trans (.trans (congrArg (·.pieces) (k.2.2 y)) (congrArg (·.onWord.pieces) (Chair.forms _ _ _ c).2.1.symm))⟩⟩
theorem masters (blank : J.fleet.Secrets) : (J.fleet.sites blank).masters = G.draw := (Fleet.masters_eq _ ready).trans (congrArg _ (funext fun j => congrArg (Kits.master _) ((congrArg Stamp.n (Chair.forms ..).1).trans (J.owns j).2)))
theorem tied (k : Tied x) : J.fleet.Tied x.held := Fleet.Tied.named (F := J.plain) (x := x.own) fun i => fun | false, _ => (k i).1 | true, s => congrFun (k i).2 s
attribute [local irreducible] Stamp.id in
theorem id_eq (y : J.Secrets) (μ : Fin G.masters → Kits.Master (Slot p128 G.size)) (j) : let o := J.owner j; let C := J.fleet.C o.1
    (C.stamp o.2).id o.2 (bif o.2 then C.S.index.pieces else []) (C.rows o.2 (y.held o.1)) (μ j) = let z := held y j; Stamp.id z.2.1 z.1 z.2.2.1 z.2.2.2 (μ j) :=
  have all {I N} (C : Troupe p128 I) (y : Names C.Mode) (x μ c f) (e : (bif c then y.guardFrame else y.frame) = f) : ((C.named y).stamp c).id (N := N) c (bif c then (C.named y).S.index.pieces else []) ((C.named y).rows c x) μ =
      ({ C.stamp c with frame := f } : Stamp p128).id c (bif c then C.S.index.pieces else []) (C.rows c x) μ := by subst e; cases c <;> rfl
  have k := all ((J.seat (J.owner j).1).tagged (J.tables _)) ((J.seat (J.owner j).1).stampedNames (J.marks _)) (y.held (J.owner j).1) (μ j) (J.owner j).2 _ ((J.seat (J.owner j).1).framedAt (J.marks _) _)
  _root_.cast (by computes) k
theorem measures (room : J.HasRoom) : let F := J.fleet; (∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ G.size) ∧ (∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53) ∧
    (∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) ∧ (∀ i, (F.C i).H = (J.plain.C i).H) ∧
    ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach :=
  Fleet.measures_named (F := J.plain) _ ⟨fun i => fun | false => (le_max_left ..).trans (room.few.2.2 i).2 | true => (le_max_right ..).trans (room.few.2.2 i).2,
    fun i r c => show effort ((((J.seat i).tagged (J.tables i)).room r).online c) ≤ _ from le_trans (by cases c <;> omega) (((J.seat i).factsTagged (J.tables i) ((J.seat i).blank (J.tables i)) (J.formed i) (room.renews i)).2.2.2.2 r), fun i c => (Seat.forms (J.seat i).seat _ c).2.2.2 (room.spares i c),
    fun j => (congrArg (· + 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => (Seat.forms (J.seat i).seat (J.tables i) c).2.2.1)).trans_le ((room.tails j).trans_eq (congrArg Stamp.reach (Seat.forms (J.seat _).seat (J.tables _) _).1).symm)⟩
variable (x) (standIn : J.Secrets)
abbrev sites := J.fleet.narrowed standIn.held x.held fun i => (J.seat i).FitsTagged (J.tables i) (x.own i)
abbrev bareSeats : Service J.seated := service (sites x standIn) (J.star.files x.hands) x.held
def seatsProgram := Compiler.Joint.program (J.fleet.sites x.held) (J.fleet.firsts x.held) (J.star.files x.hands)
theorem program_eq : Compiler.Joint.program (sites x standIn) (J.fleet.firsts standIn.held) (J.star.files standIn.hands) = seatsProgram standIn := narrow_program (J.fleet.sites standIn.held) ..
theorem both_eq : (⟨seats x, seatsFrom x⟩ : Halls.Proof.Started J.seated G.Drawn) = ⟨bareSeats x standIn, serviceFrom (sites x standIn) (J.star.files x.hands) x.held⟩ := by
  let b : J.fleet.Secrets := fun i => (J.seat i).hold _ _ ((J.seat i).blank (J.tables i))
  have own : (⟨seats x, seatsFrom x⟩ : Halls.Proof.Started J.seated G.Drawn) = ⟨Compiler.Joint.service (J.fleet.sites b) (J.star.files x.hands) x.held, serviceFrom (J.fleet.sites b) (J.star.files x.hands) x.held⟩ :=
    congrArg (fun d => (⟨(Kits.together (I := Ride.Linked Unit ℕ) d (fun i => (J.node i).service (x.held i)) (outset x)).also fun σ => J.star.files x.hands fun i => (σ.1 i).2.2.1, seatsFrom x⟩ : Halls.Proof.Started J.seated _)) (masters b).symm
  exact own.trans (Halls.Proof.blanks ready b standIn.held ..)
theorem seats_eq : seats x = bareSeats x standIn := congrArg Sigma.fst (both_eq x standIn)
variable {x standIn}
theorem apart (room : J.HasRoom) (e y) (b : (J.star.bond e).Begins y) : ¬ Compiler.Joint.First (J.fleet.sites standIn.held).toKits y ∧ ∀ j, ¬ Star.Begins (J.star.stock j).part y := by
  obtain ⟨d, rfl⟩ : ∃ d, y = chainInput Ride.zeros "batch" ((J.joined e).labels.batch ++ d) := (freeFacts (J.joined e)).2.2.2.2.1 ▸ b
  have fit : ∀ a ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], Ride.Fit a := by simp [Ride.Fit]; decide
  have no {l u v} (m : l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"]) (e : chainInput Ride.zeros "batch" u = chainInput Ride.zeros l v) : False := by
    obtain rfl := (Ride.chainInput_inj Ride.length_zeros Ride.length_zeros (fit _ (.head _)) (fit _ (.tail _ m)) e).2.1; simp at m
  refine ⟨fun f => (Fleet.first_form _ f).elim (fun ⟨i, m, d, u⟩ => (J.seat i).farFromStamped (J.tables i) (J.marks i) (room.apart e i) (clash u).2) fun ⟨_, m, _, u⟩ => no m u, fun j ⟨_, b⟩ => ?_⟩
  let f := (J.joined (J.maker j)).free.front
  exact b.elim (no (l := bif f then "weights" else "safeguard") (by cases f <;> simp)) (no (l := bif f then "sample" else "sample2") (by cases f <;> simp) ·.2)
set_option maxHeartbeats 1600000 in
/-- The parts of raw that need no tie. -/
theorem loose (room : J.HasRoom) (quiet : standIn.Quiet) : let T := sites x standIn; let files (y : J.Secrets) := J.star.files y.hands
    let sizes : ProverSizes := ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩
    (∀ i, ∃ bounds opens, Nonempty ((T.node i).Good bounds sizes opens (2 ^ 53 + 2 ^ 48))) ∧ ∀ y r, (files y r).QueryBound (2 ^ 60) := by
  intro T files sizes
  have f (y : J.Secrets) i := (J.seat i).factsStamped (J.tables i) (y.own i) (J.marks i) (J.formed i) (room.renews i)
  have node i : ∃ bounds opens, Nonempty ((T.node i).Good bounds sizes opens (2 ^ 53 + 2 ^ 48)) := have r := (ready (J := J)).steady i; ⟨_, _, r.1.1.nodeGood (C := J.fleet.C i) (L := J.fleet.L i) (trees := 2 ^ 26) (budget := J.fleet.budget i) (first := J.fleet.first i) (e := 2 ^ 53) (blank := standIn.held i)
    (V := (· = x.held i)) (admits := (J.seat i).FitsTagged (J.tables i) (x.own i)) r.1.2 r.2.1 (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(f x i).1 m l a, (f standIn i).2.1 (quiet i) m]) (by norm_num) (f x i).2.2.1.some (f x i).2.2.2.2 (Nat.add_comm ..).le r.2.2 ⟨le_rfl, le_rfl⟩ (f x i).2.2.2.1.2⟩
  have m : J.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective J.makes)).trans (Fintype.card_fin _).le)).trans room.few.1.2
  have most := room.few.1
  refine ⟨node, fun y r => ?_⟩
  let S := onSites T J.star J.memberOf
  rw [show files y = S.files ⟨y.held, y.hands.y, y.hands.data⟩ from rfl]
  exact QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (J.m * (2 ^ 53 + 2 ^ 48 + 2) + J.k * (2 * (2 ^ 53 + 2 ^ 48) + 7)) ≤ _ by omega)
    (Star.files_few (S := S) (fun i => let ⟨_, _, ⟨g⟩⟩ := node i; FewAlg.queryBound (g.turn.2 _ _).1.2) (fun j => ⟨_, _, ⟨Ridden.stockGoodBy (each (J.joined (J.maker j))) (forest_le _) _⟩⟩)
      fun e _ _ _ _ => Ridden.few_made (each (J.joined e)) ((freeFacts _).2.2.2.1.trans (Nat.le_add_right ..)) ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0) _ _ _ _)
theorem raw (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) :
    ∃ bounds, Nonempty ((sites x standIn).Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
  choose places shows wide some fit using room.members
  have f (y : J.Secrets) i := (J.seat i).factsStamped (J.tables i) (y.own i) (J.marks i) (J.formed i) (room.renews i)
  obtain ⟨size, work, only, -, tails⟩ := measures room
  obtain ⟨spare, ⟨good⟩⟩ := Fleet.good ready (tied k') size (x := x.held) (admits := fun i => (J.seat i).FitsTagged (J.tables i) (x.own i)) (fun i m l => ⟨(f x i).1 m l, (f standIn i).2.1 (quiet i) m⟩)
    work (fun i => (f x i).2.2.2.1.1) only wide
  exact ⟨_, ⟨good⟩⟩

/-- Each seat begins as it could alone. -/
theorem begins (k : Tied x) {h μ} (d : μ ∈ (G.draw.run h).support) (y : ∀ i, _) (m : ∀ i, y i ∈ ((outset x i μ).run h).support) (i) : y i ∈ (((J.node i).service (x.held i)).start.run h).support := by
  rw [← masters (J := J) fun i : Fin J.n => (J.seat i).hold _ _ ((J.seat i).blank (J.tables i))] at d
  exact (Fleet.begins _ ready (tied k) h μ d y m).1 i
/-- **Each master has one ID**, which its draw and what it holds determine. -/
theorem seats_named (k : Tied x) (h μ) : ∀ a ∈ ((seatsFrom x μ).run h).support, J.fleet.Named (fun j => (J.fleet.id x.held μ j).evaluate h) a.2.1.1 :=
  Fleet.service_named (h := h) (V := fun _ _ => True) (a := fun _ _ _ => True) (V' := fun _ _ => True) (a' := fun _ _ _ => True) (more := J.star.files x.hands) ready (fun i => (J.seat i).hold _ _ ((J.seat i).blank (J.tables i))) (tied k) μ
end HallBy
end KL.Final
