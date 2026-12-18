-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Ahead
import Proofs.Published.Laid

/-! A hall under published roots. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
set_option maxHeartbeats 1600000
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped Proofs.Blind.Kernel
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts

/-- A root with its rows and draws. -/
structure Issue where
  setup : Setup
  footing : Footing setup
  {guard : Bool}
  tie : JoinedBy footing guard
  own : setup.Weights × setup.Safeguard
  rows : Rows
  tied : tie.Matches own rows
  draw : RandomizedOracleAlgorithm (tie.free.A.Drawn tie.free.plans × Salts)
  drawing : Star.Drawing draw
  nameless : ∀ h, Star.Avoids h (¬HasUse [7] ·) draw

abbrev Issue.prover (u : Issue) := u.tie.free.only (u.tie.secret u.tied)
abbrev Issue.root (u : Issue) := (u.prover.stock ()).from () u.draw

theorem Issue.made (u : Issue) (h) : ∀ b ∈ (u.root.run h).support, let D := u.tie.free; let x := u.tie.secret u.tied
    Shows b.2.2 (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word x b.1) ∧ D.A.CpIndex (D.root x) (D.A.tailOf D.plans b.1 1) b.2.2.data.1 :=
  Ridden.madeFrom (D := u.prover) (fun _ => u.tie.each _) () () h u.drawing

namespace HallBy
open _root_.KL.Final.JoinedBy Compiler.Joint
variable {G : FloorBy} {J : HallBy G} (x : J.Secrets) (P : Fin J.m → Issue)

def filesUnder := filesAt (R := fun i => (J.seat i).cast.S.Both (J.seat i).planned × Salts) J.memberOf J.rootOf (fun e => ((J.tie e).rig (x.tied e)).makes)
  (fun i => (J.node i).sides (x.held i)) fun j => (P j).root
def seatsUnder : Service J.seated :=
  (Kits.together (I := Ride.Linked Unit ℕ) G.draw (fun i => (J.node i).service (x.held i)) (outset x)).also fun state => filesUnder x P fun i => (state.1 i).2.2.1
def anyHold (e) := (Chair.TieBy.kin _ _ ⟨rfl, rfl, rfl, rfl⟩ (x.tied e) (x.tied e)).wide.choose
def programUnder := laying (J.fleet.sites x.held) (faking ⟨J.n, J.m, J.k, J.node, fun j => (P j).prover.stock (),
  fun e => (((J.tie e).rig (x.tied e)).wide (anyHold x e) (anyHold x e)).bond, J.memberOf, J.rootOf⟩ (2 ^ 25) fun j => (P j).root)
abbrev simulatorUnder : ServiceSimulator J.seated (Option (List Bool × List ℕ)) (Option (List ℕ)) := (programUnder x P).simulator.extend (Star.same _).remembering

theorem seatsUnder_eq (standIn : J.Secrets) : seatsUnder x P = service (sites x standIn) (filesUnder x P) x.held := by
  have own : seatsUnder x P = Compiler.Joint.service (J.fleet.sites x.held) (filesUnder x P) x.held :=
    congrArg (fun d => ((Kits.together (I := Ride.Linked Unit ℕ) d (fun i => (J.node i).service (x.held i)) (outset x)).also fun σ => filesUnder x P fun i => (σ.1 i).2.2.1 : Service J.seated)) (masters x.held).symm
  exact own.trans (congrArg Sigma.fst (Halls.Proof.blanks ready x.held standIn.held ..))

variable {x P}
theorem readyAt (told : ∀ e, (J.joined e).told = (P (J.rootOf e)).tie.told) (rows : ∀ j, x.rows j = (P j).rows) (e h r) (u : Star.Seen) :
    ∀ b ∈ ((P (J.rootOf e)).root.run h).support, let i := J.memberOf e
    let C := (J.seat i).stampedTroupe (J.tables i) (J.marks i)
    (∀ c, ∃ w, Spun.Shares C.S C.H C.W c ((J.seat i).hold _ _ (x.own i)) u.1 r.1 w (u.2 c).data.1 ∧ KL.Shows (u.2 c) w) →
    ((J.tie e).rig (x.tied e)).ReadyAt r b.1 u.1 b.2.2 u.2 := by
  intro b made i C k
  obtain ⟨w, k⟩ := k (J.guard e)
  have tied := x.tied e; rw [rows] at tied
  have same : (J.joined e).secret tied = (J.joined e).secret (x.tied e) := by congr 1; rw [rows]
  have own := JoinedBy.carried _ _ (told e) tied (P _).tied _ ((P _).made h b made)
  rw [same] at own
  exact Ridden.ready (w := w) (each (J.joined e)) ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0) _ _ _ _ own
    (by rw [(freeFacts (J.joined e)).1]; exact ⟨same% ((J.tie e).shares (J.marks i) (x := x.own i) (a := u.1) (r := r.1) (w := w) (d := (u.2 (J.guard e)).data.1) (same% k.1)), k.2⟩)

omit x in
theorem apartFrom (u : Issue) (e y) (b : (J.star.bond e).Begins y) : ¬ Star.Begins u.prover.rider.part y := Ridden.batch_apart _ b

omit x in
set_option maxHeartbeats 6000000 in
theorem under_cross [Lifetime] {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets} {asked : ℕ} (fewer : asked ≤ Lifetime.turns * 2 ^ 50) (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn)
    (k : Tied x) (told : ∀ e, (J.joined e).told = (P (J.rootOf e)).tie.told) (told' : ∀ e, (O.tie e).joined.told = (P (J.rootOf e)).tie.told) (rows : ∀ j, x.rows j = (P j).rows) :
    ZeroKnowledgeBy (I := J.seated) (simulatorUnder standIn P) (seatsUnder (J := J.redo O) x P) (fun b => PMF.pure (tells (J := J.redo O) x b))
      ⟨HallBy.takes (J := J.redo O) x, Lifetime.turns, asked, 2 ^ 64⟩ (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  choose places shows wide most fit using room.members
  have f i := (J.seat i).factsStamped (J.tables i) (standIn.own i) (J.marks i) (J.formed i) (room.renews i)
  have f' i := (J.seat i).factsStamped (O.tables i) (x.own i) (J.marks i) (J.formed i) (room.renews i)
  obtain ⟨size, work, only, -, tails⟩ := measures room
  let any e : _ × (J.tie e).site.member.base.kernel.Both ((J.tie e).site.member.footing (J.tie e).tables).planned := ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)
  have m : J.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective J.makes)).trans (Fintype.card_fin _).le)).trans room.few.1.2
  let some := standIn.redo O
  choose z held using fun e => (Chair.TieBy.kin _ _ (O.kin e) (standIn.tied e) (x.tied e)).wide
  have shape e : (J.tie e).site.member.base.copyShape = (J.fleet.C (J.memberOf e)).copyShape := ((J.tie e).shape _ (standIn.held _)).symm.trans (by funext c; cases c <;> rfl)
  have opened i g : ∑ e with J.memberOf e = i ∧ (J.joined e).free.front = g, (J.joined e).free.H.opens ≤ shows i * places i := by
    simp only [fun e => (freeFacts (J.joined e)).1, fun e => (freeFacts (J.joined e)).2.2.2.2.2.1]; exact fit i g
  have key := Fleet.laid (F := J.fleet) (fun i => let C := (J.seat i).stampedTroupe (O.tables i) (J.marks i); ⟨C.W, C.tables, C.verdict⟩)
    (plans := fun i => ((J.seat i).stampedTroupe (O.tables i) (J.marks i)).plans) (funext fun i => (J.seat i).samePlans (O.tables i) (J.tables i) _)
    (blank := standIn.held) (blank' := same% some.held) (x := same% x.held) (admits := fun i => (J.seat i).FitsTagged (O.tables i) (x.own i))
    ready (ready (J := J.redo O)) (tied stands) (tied (J := J.redo O) k) size tails
    (fun i => (f i).2.1 (quiet i)) (fun i => (f' i).1)
    work
    (fun i => ⟨(f i).2.2.2.1.1, (room.few.2.2 i).1⟩) only wide
    ⟨⟨room.few.1.1, room.few.2.1⟩, m, room.few.1.2⟩ J.memberOf J.rootOf J.maker most
    (a := fun e => ((J.tie e).rig (standIn.tied e)).wide (anyHold standIn e) (z e)) (fun e => (held e _).1) (funext fun e => (held e _).2.1) J.node (G := fun j => (P j).prover)
    (fun j => ⟨_, _, _, fun _ => (P j).tie.each _⟩) (fun j => (P j).drawing)
    (fun e h r u b made k => (congrArg (fun Q => @Q r _ _ b.1 u.1 b.2.2 u.2) (held e _).2.2).mpr (readyAt (J := J.redo O) told' rows e h r u b made k))
    (fun e => ⟨fun c => (shapes _ _ (told e) (any e) c).trans (congrArg (Star.Bond.order _ _ · c) (shape e)), fun y b => ⟨(apart room e y b).1, fun j => apartFrom (P j) e y b⟩⟩)
    opened asked fewer
  rw [seatsUnder_eq x P some, HallBy.tells, ← tells_eq x some]
  exact same% (hides_of_below key)

omit x in
set_option maxHeartbeats 1600000 in
theorem mildUnder (x : J.Secrets) {standIn : J.Secrets} (room : J.HasRoom) (quiet : standIn.Quiet) : Mild (seatsUnder x P) (2 ^ 70) (2 ^ 55) := by
  obtain ⟨nodes, -⟩ := loose (x := x) room quiet
  obtain ⟨shaped, -⟩ := shy x room quiet
  let T := sites x standIn
  have few : T.m ≤ 16 := room.few.1.1
  have most := room.few.1
  have m : J.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective J.makes)).trans (Fintype.card_fin _).le)).trans room.few.1.2
  let any e : _ × (J.tie e).site.member.base.kernel.Both ((J.tie e).site.member.footing (J.tie e).tables).planned := ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)
  have both {α h} : ∀ {a : RandomizedOracleAlgorithm α}, Star.Avoids h (¬HasUse [2, 3, 8, 12] ·) a → Star.Avoids h (¬HasUse [7] ·) a → Star.Avoids h (¬HasUse [2, 3, 7] ·) a := fun {a} => by
    induction a with
    | done => exact fun _ _ => trivial
    | query _ _ ih => exact fun u v => ⟨fun ⟨k, m, e⟩ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl; exacts [u.1 ⟨_, by decide, e⟩, u.1 ⟨_, by decide, e⟩, v.1 ⟨_, by decide, e⟩], ih _ u.2 v.2⟩
    | sample _ _ ih => exact fun u v i => ih i (u i) (v i)
  have avoids h ok (u : Ahead.Shy h ok) r : Star.Avoids h ok (filesUnder x P r) := by
    refine (Star.Avoids.each fun i => .step (same% (u.sides (N := T.node i) (shaped i) (x.held i) (r i)))).bind fun _ _ => (Star.Avoids.each fun j => ?_).bind fun _ _ =>
      (Star.Avoids.each fun e => (Star.Avoids.quiet (Star.own_quiet _)).bind fun _ _ => .step (u.bond ((Ridden.formed (each (J.joined e))).2 (any e)) _ _ _ _)).map _
    let K := (P j).prover.stock (); have k : Compiler.Joint.Alone K := (Ridden.formed (D := (P j).prover) fun _ => (P j).tie.each _).1 ()
    exact ((both ((P j).drawing.aside h) ((P j).nameless h)).more u.rest).bind fun d _ => (Star.Avoids.step (d := K.release () d)
      (have v := u.release (part := K.part.salted) [] ((K.committer () d.1).salted d.2) k.2.1 k.2.2.1 fun a b c => (k.2.2.2 () d.1 a b c).salted _; v.1.bind ((Star.only_side (v.2 1)).bind (Ride.only_pure _)))).map _
  have files r : (filesUnder x P r).QueryBound (2 ^ 60) :=
    QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (J.m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + J.k * (0 + (2 * (2 ^ 53 + 2 ^ 48) + 7))) ≤ _ by omega)
      (ManyProofsKit.qb_bind (Star.qb_each fun i => same% (FewAlg.queryBound ((nodes i).choose_spec.choose_spec.some.turn.2 (x.held i) (r i)).1.2)) fun _ => ManyProofsKit.qb_bind (Star.qb_each fun j =>
        Star.Stock.from_few (Ridden.stockGood (D := (P j).prover) (fun _ => (P j).tie.each _) ()) _ (P j).drawing) fun _ => qb_done (Star.qb_each fun e => ManyProofsKit.qb_bind (Star.own_quiet _) fun _ =>
          FewAlg.queryBound (Ridden.few_made (each (J.joined e)) ((freeFacts _).2.2.2.1.trans (Nat.le_add_right ..)) (any e) _ _ _ _)) _)
  have nodes' i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((T.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) := let ⟨_, _, k⟩ := nodes i; ⟨_, _, _, _, _, le_rfl, k⟩
  have start μ := Ride.qb_mono _ ((from_asks (S := T) files μ).1 x.held fun i => let ⟨_, _, g⟩ := nodes i; ⟨_, _, _, g⟩) (show _ ≤ 2 ^ 70 by omega)
  rw [seatsUnder_eq x P standIn]
  refine ⟨Ahead.timid_sites (S := T) shaped avoids _, ?_, fun σ => (turn_asks (S := T) (more := filesUnder x P) (sizes := ⟨0, 0, 0, _, 0, 0⟩) nodes' σ).imp_left fun u _ _ => Ride.qb_mono _ (u _ _) (by norm_num)⟩
  erw [service_from]
  exact Nat.zero_add (2 ^ 70) ▸ ManyProofsKit.qb_bind Kits.Sites.quiet start

omit x
variable {ι : Type} {N : Indexes p128 ι} (at' : (ι → Bytes) → Fin J.n → Stamps)
variable (P) in
abbrev underAhead (N : Indexes p128 ι) (standIn : J.Secrets) := N.simulator (I := J.seated) _root_.id fun t => simulatorUnder (J := J.mark (at' t)) (standIn.mark (at' t)) P

attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 1600000 in
theorem under_ahead [Lifetime] {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets} {asked : ℕ} (fair : N.Fair) (fewer : asked + 2 ^ 48 ≤ Lifetime.turns * 2 ^ 50) (room : J.HasRoom) (quiet : standIn.Quiet)
    (stands : Tied standIn) (room' : (J.redo O).HasRoom) (k : Tied x) (told : ∀ e, (J.joined e).told = (P (J.rootOf e)).tie.told) (told' : ∀ e, (O.tie e).joined.told = (P (J.rootOf e)).tie.told) (rows : ∀ j, x.rows j = (P j).rows) :
    ZeroKnowledgeBy (I := J.seated.also _) (underAhead (J := J) P at' N standIn) (Service.after (I := J.seated) N.making.asExperimentStep fun made => seatsUnder (J := (J.redo O).mark (at' (N.tags made))) (x.mark _) P)
      (fun b => PMF.pure (Proofs.Joint.taggedTells x b)) ⟨HallBy.takes (J := J.redo O) x, Lifetime.turns, asked, 2 ^ 64⟩ (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
  have most := Lifetime.most
  have mild t := mildUnder (J := (J.redo O).mark (at' t)) (P := P) (x.mark (at' t)) (standIn := (standIn.redo O).mark (at' t)) ⟨room'.1, room'.2, room'.3, room'.4, room'.5, room'.6, room'.7⟩ quiet
  refine fair.hides (I := J.seated) (T := fun t => seatsUnder (J := (J.redo O).mark (at' t)) (x.mark _) P) (fun t => (mild t).1) (fun t => (mild t).2) (by dsimp only; omega) fun t => ?_
  have z := under_cross (J := J.mark (at' t)) (P := P) (O := O.mark _) (standIn := standIn.mark _) (x := x.mark (at' t)) fewer ⟨room.1, room.2, room.3, room.4, room.5, room.6, room.7⟩ quiet stands k told told' rows
  exact hides_congr (congrArg (fun f b => PMF.pure (f b)) (Proofs.Joint.hall_tells (x.mark (at' t)))) (same% z)
end HallBy
end KL.Final
