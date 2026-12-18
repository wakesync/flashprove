-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnHallSeats.lean: statements 4 and 5 for picked halls whose kits have end tokens and picks of their own. The proofs follow KL/FinalJointHall and FinalJointPicked. -/
import KL.FinalOwnHall
import KL.FinalOwnSite
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
namespace Seat
/-- For a kit, any provider on the same plans and first rooms whose picks fit at these tables. -/
def Ways : (s : Seat) → s.Tables → Type | kit s, T | sealed s _, T => {other : s.Other // ∃ own : (s.runBy other).member.Tables, own.1 = T.1} | judge .., _ => Unit
/-- The seat's own. -/
def ways : (s : Seat) → ∀ T, s.Ways T | kit s, T | sealed s _, T => ⟨⟨s.provider, rfl, rfl⟩, T, rfl⟩ | judge .., _ => ()
namespace Ways
/-- As for the seat under that provider. -/
def route : {s : Seat} → {T : s.Tables} → s.Ways T → type_of% s.route
  | kit s, _, o => (kit (s.runBy o.1)).route | sealed s b, _, o => (sealed (s.runBy o.1) b).route | judge j P b r, _, _ => (judge j P b r).route
def standsFor : {s : Seat} → {T : s.Tables} → s.Ways T → type_of% s.standsFor
  | kit s, _, o => (kit (s.runBy o.1)).standsFor | sealed s b, _, o => (sealed (s.runBy o.1) b).standsFor | judge j P b r, _, _ => (judge j P b r).standsFor
def score : {s : Seat} → {T : s.Tables} → s.Ways T → type_of% s.score
  | kit s, _, o => (kit (s.runBy o.1)).score | sealed s b, _, o => (sealed (s.runBy o.1) b).score | judge j P b r, _, _ => (judge j P b r).score
def leak : {s : Seat} → {T : s.Tables} → s.Ways T → type_of% s.leak
  | kit s, _, o => (kit (s.runBy o.1)).leak | sealed s b, _, o => (sealed (s.runBy o.1) b).leak | judge j P b r, _, _ => (judge j P b r).leak
def Served : {s : Seat} → {T : s.Tables} → s.Ways T → type_of% s.Served
  | kit s, _, o => (kit (s.runBy o.1)).Served | sealed s b, _, o => (sealed (s.runBy o.1) b).Served | judge j P b r, _, _ => (judge j P b r).Served
variable {s : Seat} {T : s.Tables} (o : s.Ways T) (x : s.Secrets)
def tag (m : Option s.Places) (request : ClientRequest) := (carrier s).write () (o.score x m request) request
def unruled : Service (Ride.Linked s.Places ℕ) := ((s.node T).service x).onRequests (o.tag x)
theorem own_eq : let o := s.ways T; o.route = s.route ∧ o.standsFor = s.standsFor ∧ o.score = s.score ∧ o.leak = s.leak ∧ o.Served = s.Served := by cases s <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem anyFirst {I} (C : Troupe p128 I) (L f f' a a' b x) : @Eq (Service (Ride.Linked C.Mode ℕ)) ((C.node L f a (2 ^ 26) b).service x) ((C.node L f' a' (2 ^ 26) b).service x) ∧
    ∀ u : VerifiableInference.Batch (Option C.Mode), (C.node L f a (2 ^ 26) b).tells x u = (C.node L f' a' (2 ^ 26) b).tells x u := ⟨rfl, fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl⟩
omit o in
theorem anyPlaces (f : s.Places) (a a' : s.Secrets) : let A := (s.troupe T).node (s.plans.links s.papers.pair) f a' (2 ^ 26) s.budget
    @Eq (Service (Ride.Linked s.Places ℕ)) ((s.nodeAt T a).service x) (A.service x) ∧ ∀ u : VerifiableInference.Batch (Option s.Places), (s.nodeAt T a).tells x u = A.tells x u := anyFirst (s.troupe T) ..
omit o x in
theorem asKit (s : Site) (T : s.member.Tables) (other : s.Other) (fits x) : unruled (s := kit s) (T := T) ⟨other, ⟨T.1, fits⟩, rfl⟩ x = (kit (s.runBy other)).unruled ⟨T.1, fits⟩ x := by
  unfold unruled; rw [(anyPlaces (s := kit s) x other.1.somePlaces _ ((kit (s.runBy other)).blank ⟨T.1, fits⟩)).1]; rfl
omit o x in
/-- A kit serves as under that provider; and where the seat's provider proves in the room asked for, every provider with any of its tables is such a one. -/
theorem isTheProvider (s : Site) (b) : (∀ (T : s.member.Tables) (other : s.Other) fits x, let own : (s.runBy other).member.Tables := ⟨T.1, fits⟩
      unruled (s := kit s) (T := T) ⟨other, own, rfl⟩ x = (kit (s.runBy other)).unruled own x ∧ unruled (s := sealed s b) (T := T) ⟨other, own, rfl⟩ x = (sealed (s.runBy other) b).unruled own x) ∧
    ((s.provider.pick = fun _ _ asked _ => asked) → ∀ (other : s.Other) (own : (s.runBy other).member.Tables), ∃ T : s.member.Tables, own.1 = T.1) :=
  ⟨fun T other fits x => ⟨asKit .., by unfold unruled; rw [(anyPlaces (s := sealed s b) x other.1.somePlaces _ ((sealed (s.runBy other) b).blank ⟨T.1, fits⟩)).1]; rfl⟩,
    fun e _ own => ⟨⟨own.1, own.2.1, fun _ _ _ _ _ => .inl (by rw [e])⟩, rfl⟩⟩
theorem keeps [Lifetime] : ∀ m l, s.admits m l → let m' := o.route x m l; s.takes T x m' (l.map (o.tag x m')) ∧ o.standsFor m' = m := by
  obtain s | ⟨s, b⟩ | ⟨j, P, b, r⟩ := s; rotate_right; · exact (judge j P b r).keeps T x
  all_goals obtain ⟨o, ⟨_, fits⟩, ⟨⟩⟩ := o
  exacts [(kit (s.runBy o)).keeps ⟨T.1, fits⟩ x, (sealed (s.runBy o) b).keeps ⟨T.1, fits⟩ x]
theorem leak_eq (blank b) : o.leak x b = let m := o.route x b.mode (b.members.map (·.1)); let y := (s.nodeAt T blank).tells x ⟨m, b.members.map fun r => (o.tag x m r.1, r.2)⟩; PMF.pure ((m, b.corrupted.map (o.score x m), y.1), y.2) := by
  obtain s | ⟨s, y⟩ | ⟨j, P, n, r⟩ := s; rotate_right; · exact (judge j P n r).leak_eq T x blank b
  all_goals obtain ⟨o, ⟨_, fits⟩, ⟨⟩⟩ := o; dsimp only; rw [(anyPlaces x o.1.somePlaces blank blank).2]
  exacts [(kit (s.runBy o)).leak_eq ⟨T.1, fits⟩ x blank b, (sealed (s.runBy o) y).leak_eq ⟨T.1, fits⟩ x blank b]
end Ways
end Seat
namespace Hall
variable {G : Floor} (J : Hall G)
def Ways : Type := ∀ i, (J.seat i).Ways (J.tables i)
namespace Ways
variable {J} (ways : J.Ways) (x : J.Secrets)
def standsAt : ∀ w, J.Turn w → J.Turn w | .first, m => ⟨m.1, (ways _).standsFor m.2⟩ | .board, m => m
def standsFor (m : J.interface.Mode) : J.interface.Mode := ⟨m.1, ways.standsAt _ m.2⟩
/-- As for a hall, with these end tokens and picks. -/
def seats : Service J.seated := (Kits.together (I := Ride.Linked Unit ℕ) G.draw (fun i => (ways i).unruled (x.own i)) (outset x)).also fun state => J.star.files x.hands fun i => (state.1 i).2.2.1
def asRun : Service J.interfaceAsRun := Compiler.Joint.court _ Compiler.Joint.noStock (Compiler.Joint.member _ (seats ways x) fun j => (noNode j).service j.elim0) Compiler.Joint.noRoot
def routeAt : ∀ w, J.Turn w → List ClientRequest → J.Turn w | .first, m, l => ⟨m.1, (ways _).route (x.own _) m.2 l⟩ | .board, m, _ => m
def route (asked : J.interface.Mode) (requests : List ClientRequest) : J.interface.Mode := ⟨asked.1, routeAt ways x _ asked.2 requests⟩
def leakAt : ∀ w, VerifiableInference.Batch (J.Turn w) → PMF ((J.Turn w × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ))
  | .first, batch => ((ways batch.mode.1).leak (x.own _) ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
  | .board, batch => PMF.pure ((batch.mode, batch.corrupted.map fun _ => none, none), none)
/-- Each seat's own leak. -/
def leak (batch : VerifiableInference.Batch J.interface.Mode) : PMF ((J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  (leakAt ways x _ ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
def startFrom : G.Drawn → type_of% (asRun ways x).start := courtFrom _ Compiler.Joint.noStock (seats ways x) _ (seatsFrom x) Compiler.Joint.noRoot
open _root_.KL.Final.Hall.Proof hiding labelAt labels
open Halls.Proof (Started bareFrom blanks)
variable (standIn : J.Secrets)
def labelAt : ∀ w, J.Turn w → ClientRequest → Option ℕ | .first, m => (ways _).score (x.own _) m.2 | .board, _ => fun _ => none
def labels : Labels J.interface.Mode (Option ℕ) := { J.classes with label m := labelAt ways x _ m.2 }
theorem leak_eq : leak ways x = routedLeak (I := J.interfaceAsRun) (route ways x) ((labels ways x).leak fun b => PMF.pure (tells x standIn b)) := funext fun b => by
  have n {A : Star.Node ℕ} (V f y) : A.tells y = (A.narrow V f).tells y := funext fun | ⟨none, _⟩ | ⟨some _, _⟩ => rfl
  have leaks : ∀ w b, leakAt ways x w b = let m := routeAt ways x w b.mode (b.members.map (·.1)); let y := tellsAt x standIn w ⟨m, b.members.map fun r => ((Seat.carrier (J.seatAt w m)).write () (labelAt ways x w m r.1) r.1, r.2)⟩
      PMF.pure ((m, b.corrupted.map (labelAt ways x w m), y.1), y.2) := fun
    | .first, b => by rw [leakAt, Seat.Ways.leak_eq _ _ (standIn.own _), n (· = x.own _) ((J.seat _).Fits (J.tables _) (x.own _))]; exact PMF.pure_map ..
    | .board, _ => rfl
  rw [leak, leaks]; exact (PMF.pure_map ..).trans (Eq.symm ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)))
theorem keeps [Lifetime] (m l) (y : J.limits.admits m l) : let m' := route ways x m l; (Hall.Proof.inner x standIn).admits m' (l.map ((labels ways x).tag m')) ∧ ways.standsFor m' = m :=
  have kept : ∀ (w : Who 0) m l, w.admits (fun m => (J.seat m.1).admits m.2) (fun j => (noNode j).takes) m l → let m' := routeAt ways x w m l
      takesAt x standIn w m' (l.map fun r => (Seat.carrier (J.seatAt w m')).write () (labelAt ways x w m' r) r) ∧ ways.standsAt w m' = m := fun
    | .first, m, l, a => ((ways _).keeps _ m.2 l a).imp_right (congrArg (Sigma.mk m.1)) | .board, _, _, a => ⟨List.map_eq_nil_iff.2 a, rfl⟩
  (kept _ m.2 l y).imp_right (congrArg (Sigma.mk m.1))
theorem both_eq : (⟨asRun ways x, startFrom ways x⟩ : Started J.interfaceAsRun G.Drawn) = ⟨(Hall.Proof.bare x standIn).onRequests (labels ways x).tag, bareFrom x standIn⟩ := by
  let o j := (noNode j).service j.elim0; let b i := (J.seat i).blank (J.tables i); let tag (m : J.seated.Mode) := (ways m.1).tag (x.own _) m.2
  let all (z : Started J.seated _) : Started J.interfaceAsRun G.Drawn := ⟨court _ Compiler.Joint.noStock (member _ z.1 o) Compiler.Joint.noRoot, courtFrom _ Compiler.Joint.noStock z.1 o z.2 Compiler.Joint.noRoot⟩
  let tagged (z : Started J.seated (Fin G.masters → Kits.Master (Slot p128 G.size))) : Started J.seated _ := ⟨z.1.onRequests tag, z.2⟩
  have same {I : Interface} (u : Service I) : u = u.onRequests fun _ r => r := by simp only [Service.onRequests, List.map_id']
  have key {t t' : ∀ w, Service (J.face.moded (J.Turn w))} (e : t = t') {u u' b b'} (v : HEq u u') (w : HEq b b') : (⟨court _ Compiler.Joint.noStock t Compiler.Joint.noRoot, Compiler.Joint.startFrom (Z := fun w => (t w).State) Compiler.Joint.noStock u b Compiler.Joint.noRoot⟩ : Started J.interfaceAsRun G.Drawn) =
    ⟨court _ Compiler.Joint.noStock t' Compiler.Joint.noRoot, Compiler.Joint.startFrom (Z := fun w => (t' w).State) Compiler.Joint.noStock u' b' Compiler.Joint.noRoot⟩ := by subst e; cases v; cases w; rfl
  have out z : all (tagged z) = ⟨(all z).1.onRequests (labels ways x).tag, (all z).2⟩ :=
    key (t := member _ (z.1.onRequests tag) o) (u := z.2) (u' := z.2) (b := ()) (b' := ()) (t' := fun w => (member _ z.1 o w).onRequests fun m r => (Seat.carrier (J.seatAt w m)).write () (labelAt ways x w m r) r) (funext fun | .first => rfl | .board => same _) .rfl .rfl
  have own : ⟨seats ways x, Hall.seatsFrom x⟩ = tagged ⟨Compiler.Joint.service (J.fleet.sites b) (J.star.files x.hands) x.own, serviceFrom (J.fleet.sites b) (J.star.files x.hands) x.own⟩ :=
    congrArg (fun d => (⟨(Kits.together (I := Ride.Linked Unit ℕ) d (fun i => (ways i).unruled (x.own i)) (Hall.outset x)).also fun σ => J.star.files x.hands fun i => (σ.1 i).2.2.1, Hall.seatsFrom x⟩ : Started J.seated _)) (masters b).symm
  exact (congrArg all (own.trans (congrArg tagged (blanks ready b standIn.own ..)))).trans (out ⟨bareSeats x standIn, _⟩)
end Ways
end Hall
namespace Halls
variable {G : Floor} (J : Halls G)
/-- **All that is kept**: tables, rules for the roots' rows, secrets, and the kits' end tokens and picks. -/
structure Crew where
  other : J.Other
  secrets : (J.runBy other).Secrets
  ways : ∀ ids, ((J.runBy other).hall ids).Ways
  tied : Tied secrets
variable {J}
namespace Crew
variable (crew : J.Crew)
def asRun : Service J.interfaceAsRun := let x := crew.secrets; chosen (fun ids => (crew.ways ids).asRun (x ids)) (picking _ G.first (ids x) J.pick fun ids => (crew.ways ids).startFrom (x ids))
def route (asked : J.interface.Mode) (requests : List ClientRequest) : J.interface.Mode := ⟨asked.1, (crew.ways _).route (crew.secrets _) asked.2 requests⟩
def unruled : Service J.interface := routed crew.route crew.asRun
/-- **The service**, leak and what is served: as for Halls (crew_isTheHalls). -/
def service : Service J.interface := crew.unruled.underRule endRule
def leak (batch : VerifiableInference.Batch J.interface.Mode) : PMF ((J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  ((crew.ways batch.mode.1).leak (crew.secrets _) ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
end Crew
/-- With the seats' own end tokens and picks these are the service and the leak of KL/FinalJointPicked. -/
theorem crew_isTheHalls (other) (x : (J.runBy other).Secrets) (tied) : let crew : J.Crew := ⟨other, x, fun _ _ => Seat.ways _ _, tied⟩; crew.service = (service x :) ∧ crew.leak = (leak x :) := by
  intro crew
  have a {H : Hall G} (y : H.Secrets) : let o : H.Ways := fun _ => Seat.ways _ _; o.route y = Hall.route y ∧ o.leak y = Hall.leak y ∧ o.labels y = Hall.Proof.labels y := by
    intro o
    have u : o.routeAt y = Hall.routeAt y := funext fun | .first => funext₂ fun m l => congrArg (Sigma.mk m.1) (congrFun₃ Seat.Ways.own_eq.1 ..) | .board => rfl
    have v : o.leakAt y = Hall.leakAt y := funext fun | .first => funext fun b => congrArg (PMF.map _) (congrFun₂ Seat.Ways.own_eq.2.2.2.1 ..) | .board => rfl
    have w : o.labelAt y = Hall.Proof.labelAt y := funext fun | .first => funext fun m => congrFun₂ Seat.Ways.own_eq.2.2.1 .. | .board => rfl
    exact ⟨by unfold Hall.Ways.route; rw [u]; rfl, by unfold Hall.Ways.leak; rw [v]; rfl, by unfold Hall.Ways.labels; rw [w]; rfl⟩
  let K := J.runBy other
  refine ⟨congrArg (Service.underRule endRule) (congrArg₂ (routed (I := K.interfaceAsRun)) (funext₂ fun m l => congrArg (Sigma.mk m.1) (congrFun₂ (a (x _)).1 ..)) ?_), funext fun b => congrArg (PMF.map _) (congrFun (a (x _)).2.1 _)⟩
  exact congrArg (fun z : ∀ d, Proof.Started (K.hall d).interfaceAsRun G.Drawn => chosen (fun d => (z d).1) (picking _ G.first (ids x) K.pick fun d => (z d).2))
    (funext fun d => ((crew.ways d).both_eq (x d) (x d)).trans (Eq.trans (by rw [(a (x d)).2.2]) (Proof.both_eq (x d) (x d)).symm))
end Halls
end KL.Final
