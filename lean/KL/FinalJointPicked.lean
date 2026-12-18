-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJointPicked.lean: statements 4 and 5 where all texts and plans are picked after the IDs that they name. -/
import KL.FinalJointHall
import KL.JointIds
import KL.JointChosen
noncomputable section
namespace KL.Final
open KL.Klv HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
namespace Floor
variable (G : Floor)
abbrev Named : Type := Fin G.masters
abbrev Drawn : Type := (Fin G.masters → Kits.Master (Slot p128 G.size)) × ∀ j, (Compiler.Joint.noStock j).Drawn × Salts
/-- All coins of masters. -/
def first : RandomizedOracleAlgorithm G.Drawn := firstDraw Compiler.Joint.noStock G.draw
end Floor
namespace Hall
variable {G : Floor} {J : Hall G} (x : J.Secrets)
/-- What a master holds: side, form and frame, index and rows. -/
def held (j : Fin G.masters) := let o := J.owner j; let C := J.fleet.C o.1; (o.2, C.stamp o.2, (bif o.2 then C.S.index.pieces else []), C.rows o.2 (x.own o.1))
def id (drawn : G.Drawn) (j : G.Named) : DeterministicOracleAlgorithm Commitment := let y := held x j; y.2.1.id y.1 y.2.2.1 y.2.2.2 (drawn.1 j)
/-- The ID as it is published. -/
def shownId (files : J.interface.Published) (j : G.Named) : Commitment :=
  (files.1 0).2.elim (fun own => let y := own.1 (J.owner j).1; bif (J.owner j).2 then (y.2.map (·.safeguardCommitment)).headD default else y.1) default
/-- The starts of service and program, after the first coins (starts_eq). -/
def seatsFrom (drawn : Fin G.masters → Kits.Master (Slot p128 G.size)) : type_of% (seats x).start := (RandomizedOracleAlgorithm.each fun i => outset x i drawn).bind fun a => (J.star.files x.hands fun i => (a i).2.2.2.2.1).bind fun files =>
  .done (default, (fun i => ((a i).1, (a i).2.1), files), fun i => (a i).2.2, [])
def startFrom : G.Drawn → type_of% (asRun x).start := courtFrom _ Compiler.Joint.noStock (seats x) _ (seatsFrom x) Compiler.Joint.noRoot
def programFrom : G.Drawn → type_of% (program x).start := courtProgramFrom _ Compiler.Joint.noStock (seatsProgram x) _ (Compiler.Joint.programFrom (J.fleet.sites x.own) (J.fleet.firsts x.own) (J.star.files x.hands))
end Hall
/-- **A hall for each value of the named IDs.** If two of them are equal, the usual hall serves. -/
structure Halls (G : Floor) where
  (k most : ℕ)
  named : Fin k → G.Named
  hall : (Fin k → Commitment) → Hall G
  usual : Fin k → Commitment
namespace Halls
variable {G : Floor} (J : Halls G)
abbrev Ids : Type := Fin J.k → Commitment
abbrev Secrets : Type := ∀ ids, (J.hall ids).Secrets
def pick (ids : J.Ids) : J.Ids := if ids.Injective then ids else J.usual
/-- Turns and files name their hall. -/
abbrev interfaceAsRun : Interface := ownFace (Σ ids, (J.hall ids).interface.Mode) (Σ ids, (J.hall ids).interface.Published) ℕ
abbrev interface : Interface := naming J.interfaceAsRun
def limits [Lifetime] : Limits J.interface.Mode := ⟨fun m => (J.hall m.1).limits.admits m.2, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
def HasRoom : Prop := J.k ≤ 64 ∧ ∀ ids, (J.hall ids).HasRoom ∧ (J.hall ids).copies ≤ J.most
def error [Lifetime] : ℝ≥0∞ := (J.most + 1) * Lifetime.turns / 2 ^ 153
def classes : Carrier J.interface.Mode (Option ℕ) := { write m := (J.hall m.1).classes.write m.2, unwrite m := (J.hall m.1).classes.unwrite m.2, Clean _ _ := True, unwrite_write m := (J.hall m.1).classes.unwrite_write m.2 }
variable {J} (x : J.Secrets)
/-- Each hall's seats are tied, and what is named holds the same in all halls. -/
def Tied : Prop := ∀ ids, Hall.Tied (x ids) ∧ ∀ i, Hall.held (x ids) (J.named i) = Hall.held (x J.usual) (J.named i)
def ids (drawn : G.Drawn) : DeterministicOracleAlgorithm J.Ids := do
  let all ← (List.finRange J.k).mapM fun i => Hall.id (x J.usual) drawn (J.named i)
  pure (all.getD · default)
def asRun : Service J.interfaceAsRun := chosen (fun ids => Hall.asRun (x ids)) (picking _ G.first (ids x) J.pick fun ids => Hall.startFrom (x ids))
def route (asked : J.interface.Mode) (requests : List ClientRequest) : J.interface.Mode := ⟨asked.1, Hall.route (x _) asked.2 requests⟩
def unruled : Service J.interface := routed (route x) (asRun x)
/-- **The service** draws masters, makes the named IDs, and then starts and serves as the hall that they pick. It refuses turns of other halls. -/
def service : Service J.interface := (unruled x).underRule endRule
def leak (batch : VerifiableInference.Batch J.interface.Mode) : PMF ((J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  (Hall.leak (x batch.mode.1) ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
namespace Proof
open Hall.Proof
theorem ids_eq (drawn h) : (ids x drawn).evaluate h = fun i => (Hall.id (x J.usual) drawn (J.named i)).evaluate h := funext fun i => by simp [ids, evaluate_mapM]
variable {x}
theorem last {p I N h} [Big p] (C : Troupe p I) (y μ c) : ((C.stamp c).id (N := N) c C.S.index.pieces (C.rows c y) μ).evaluate h = ((C.stamp c).id c (bif c then C.S.index.pieces else []) (C.rows c y) μ).evaluate h := by
  have k (t : Stamp p) g a b r : (t.id g a (fun _ => r) μ).evaluate h = (t.id g b (fun _ => r) μ).evaluate h := by simp only [Stamp.id, evaluate_bind]
  cases c; exacts [k _ _ _ _ y.1.1, by rw [cond_true]]
section
variable {H : Hall G} (x standIn : H.Secrets)
abbrev bareFrom : G.Drawn → type_of% (Hall.Proof.bare x standIn).start := courtFrom _ Compiler.Joint.noStock (bareSeats x standIn) _ (serviceFrom (sites x standIn) (H.star.files x.hands) x.own) Compiler.Joint.noRoot
abbrev Started (I : Interface) (Ω : Type) := Σ s : Service I, Ω → type_of% s.start
theorem blanks {F : Fleet p128} (ready : F.Ready) (b b' y V a V' a') {X} (more : _ → RandomizedOracleAlgorithm X) : (⟨Compiler.Joint.service (F.sites b) more y, serviceFrom (F.sites b) more y⟩ : Started _ _) =
    ⟨Compiler.Joint.service ((F.sites b').narrow V a V' a') more y, serviceFrom ((F.sites b').narrow V a V' a') more y⟩ :=
  have k {S : Kits.Sites ℕ (Slot p128 F.size)} (V a V' a' y) (more : _ → RandomizedOracleAlgorithm X) : (⟨Compiler.Joint.service S more y, serviceFrom S more y⟩ : Started _ _) = ⟨Compiler.Joint.service (S.narrow V a V' a') more y, serviceFrom (S.narrow V a V' a') more y⟩ := rfl
  Eq.trans (congrArg (fun d => (⟨(Kits.together (I := Ride.Linked Unit ℕ) d (fun i => ((F.sites b).node i).service (y i)) fun i ν => Kits.outset _ (y i) ((F.sites b).write i ν)).also fun σ => more fun i => (σ.1 i).2.2.1, serviceFrom (F.sites b) more y⟩ : Started _ _))
    ((Fleet.masters_eq b ready).trans (Fleet.masters_eq b' ready).symm)) (k (S := F.sites b') ..)
theorem unnarrowed {N X} {S : Kits.Sites ℕ (Slot p128 N)} {V a V' a' first} {more : _ → RandomizedOracleAlgorithm X} (Q : ∀ P : Star.Program _ _ _, (_ → type_of% P.start) → Prop)
    (k : Q (Compiler.Joint.program (S.narrow V a V' a') first more) (programFrom (S.narrow V a V' a') first more)) : Q (Compiler.Joint.program S first more) (programFrom S first more) := by
  have carry {P P'} (e : P = P') {u u'} (v : HEq u u') : Q P u → Q P' u' := by subst e; cases v; exact id
  exact carry (narrow_program S ..) .rfl k
theorem named {F : Fleet p128} (ready : F.Ready) {y} (k : F.Tied y) {X} (more : _ → RandomizedOracleAlgorithm X) (first μ h) : ∀ z ∈ ((programFrom (F.sites y) first more μ).run h).support, F.Named (fun j => (F.id y μ j).evaluate h) z.2.1.1 :=
  have := Fleet.program_named (h := h) (V := fun _ _ => True) (a := fun _ _ _ => True) (V' := fun _ _ => True) (a' := fun _ _ _ => True) (more := more) ready k μ first
  unnarrowed (S := F.sites y) (V := fun _ _ => True) (a := fun _ _ _ => True) (V' := fun _ _ => True) (a' := fun _ _ _ => True) (fun _ u => ∀ z ∈ ((u μ).run h).support, F.Named (fun j => (F.id y μ j).evaluate h) z.2.1.1) this
theorem both_eq : (⟨Hall.asRun x, Hall.startFrom x⟩ : Started H.interfaceAsRun G.Drawn) = ⟨(Hall.Proof.bare x standIn).onRequests (labels x).tag, bareFrom x standIn⟩ := by
  let o j := (noNode j).service j.elim0; let b i := (H.seat i).blank (H.tables i); let tag (m : H.seated.Mode) := (H.seat m.1).tag (x.own _) m.2
  let all (z : Started H.seated _) : Started H.interfaceAsRun G.Drawn := ⟨court _ Compiler.Joint.noStock (member _ z.1 o) Compiler.Joint.noRoot, courtFrom _ Compiler.Joint.noStock z.1 o z.2 Compiler.Joint.noRoot⟩
  let tagged (z : Started H.seated (Fin G.masters → Kits.Master (Slot p128 G.size))) : Started H.seated _ := ⟨z.1.onRequests tag, z.2⟩
  have same {I : Interface} (u : Service I) : u = u.onRequests fun _ r => r := by simp only [Service.onRequests, List.map_id']
  have key {t t' : ∀ w, Service (H.face.moded (H.Turn w))} (e : t = t') {u u' b b'} (v : HEq u u') (w : HEq b b') : (⟨court _ Compiler.Joint.noStock t Compiler.Joint.noRoot, Compiler.Joint.startFrom (Z := fun w => (t w).State) Compiler.Joint.noStock u b Compiler.Joint.noRoot⟩ : Started H.interfaceAsRun G.Drawn) =
    ⟨court _ Compiler.Joint.noStock t' Compiler.Joint.noRoot, Compiler.Joint.startFrom (Z := fun w => (t' w).State) Compiler.Joint.noStock u' b' Compiler.Joint.noRoot⟩ := by subst e; cases v; cases w; rfl
  have out z : all (tagged z) = ⟨(all z).1.onRequests (labels x).tag, (all z).2⟩ :=
    key (t := member _ (z.1.onRequests tag) o) (u := z.2) (u' := z.2) (b := ()) (b' := ()) (t' := fun w => (member _ z.1 o w).onRequests fun m r => (Seat.carrier (H.seatAt w m)).write () (labelAt x w m r) r) (funext fun | .first => rfl | .board => same _) .rfl .rfl
  have own : ⟨Hall.seats x, Hall.seatsFrom x⟩ = tagged ⟨Compiler.Joint.service (H.fleet.sites b) (H.star.files x.hands) x.own, serviceFrom (H.fleet.sites b) (H.star.files x.hands) x.own⟩ :=
    congrArg (fun d => (⟨(Kits.together (I := Ride.Linked Unit ℕ) d (fun i => (H.seat i).unruled (H.tables i) (x.own i)) (Hall.outset x)).also fun σ => H.star.files x.hands fun i => (σ.1 i).2.2.1, Hall.seatsFrom x⟩ : Started H.seated _)) (masters b).symm
  exact (congrArg all (own.trans (congrArg tagged (blanks ready b standIn.own ..)))).trans (out ⟨bareSeats x standIn, _⟩)
variable {x standIn}
theorem id_turned (x : H.Secrets) (ω) {σ h h'} (t : Turned σ h h') (i) : (Hall.id x ω i).evaluate h' = σ ((Hall.id x ω i).evaluate h) := Stamp.id_turned _ _ t ..
theorem ids_ask (x : H.Secrets) (ω) {n} (le : 2 ^ 49 ≤ n) {α} (f : α → G.Named) : ∀ l : List α, (l.mapM fun i => Hall.id x ω (f i)).asExperimentStep.QueryBound (l.length * n)
  | [] => trivial
  | i :: l => by
    erw [List.mapM_cons, Ride.step_bind, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine ManyProofsKit.qb_bind ?_ fun _ => by erw [Ride.step_bind]; exact qb_done (ids_ask x ω le f l) _
    generalize f i = j
    have s := (ready (J := H)).steady (H.owner j).1; have yes := Guarded.sides s.1.1.one.base.1.passes
    have : (H.fleet.C (H.owner j).1).S.index.pieces.length ≤ 2 ^ 48 := (Index.length_pieces _).trans_le ((Nat.le_add_left ..).trans s.2.2.1)
    refine Ride.qb_mono _ (Stamp.id_asks _ _ ?_ ..) ?_ <;> simp only [Hall.held] <;> cases (H.owner j).2
    exacts [(System.sizes _ yes.1).1, (System.sizes _ yes.2).1, show 0 + _ ≤ _ by omega, show List.length (Index.pieces _) + _ ≤ _ by omega]
end
end Proof
variable {x} (tied : Tied x)
/-- A provider whose plans meet the premises at some IDs, as its checks tell, may serve the usual hall at all others. -/
theorem orElse (J : Halls G) (passes : J.Ids → Prop) (usual : passes J.usual) (few : J.k ≤ 64) (room : ∀ ids, passes ids → (J.hall ids).HasRoom ∧ (J.hall ids).copies ≤ J.most) : let at' ids := if passes ids then ids else J.usual
    let K : Halls G := { J with hall := J.hall ∘ at' }; (K.HasRoom ∧ ∀ ids, passes ids → K.hall ids = J.hall ids) ∧ ∀ x : J.Secrets, (∀ ids, passes ids → Hall.Tied (x ids) ∧
      ∀ i, Hall.held (x ids) (J.named i) = Hall.held (x J.usual) (J.named i)) → Tied (J := K) fun ids => x (at' ids) := by
  intro at' K
  have yes ids : passes (at' ids) := by unfold at'; split <;> assumption
  refine ⟨⟨⟨few, fun _ => room _ (yes _)⟩, fun _ u => congrArg J.hall (if_pos u)⟩, fun x k ids => ⟨(k _ (yes _)).1, fun i => ?_⟩⟩
  have a := (k _ (yes ids)).2 i; have b := (k _ (yes J.usual)).2 i
  exact a.trans b.symm
/-- One hall with room is a pick, whatever is named. -/
theorem ofHall {H : Hall G} (room : H.HasRoom) {k} (few : k ≤ 64) (named usual) : let J : Halls G := ⟨k, H.copies, named, fun _ => H, usual⟩; J.HasRoom ∧ ∀ x, Hall.Tied x → Tied (J := J) fun _ => x :=
  ⟨⟨few, fun _ => ⟨room, le_rfl⟩⟩, fun _ k _ => ⟨k, fun _ => rfl⟩⟩
end Halls
end KL.Final
