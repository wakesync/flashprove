-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsHalls.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 with bits for picked halls. After KL/FinalBitsCourt. -/
import KL.FinalBitsCourt
import KL.FinalOnceHalls
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof Keyed.Proof Once.Proof
open Compiler.Joint (Who who gate)
namespace Seat
def takings : (s : Seat) → s.Secrets → Hash → Commitment × List ProofFiles → Option s.Places → (keyedTurns Unit).BatchFile → Option Takings
  | kit s, x => fun hash files => s.provider.takings hash files x.2 x.1 s.rooms.outer
  | sealed s b, x => fun hash files => s.provider.takings hash files x.2 x.1 (s.rooms.outerUnder b)
  | judge .., x => fun hash files mode => Judge.takings hash files x.2 x.1 (mode.map fun _ => ())
/-- As for the seat under that provider. -/
def Ways.takings : {s : Seat} → {T : s.Tables} → s.Ways T → type_of% s.takings
  | kit s, _, o => (kit (s.runBy o.1)).takings | sealed s b, _, o => (sealed (s.runBy o.1) b).takings | judge j P b r, _, _ => (judge j P b r).takings
theorem spare : ∀ (s : Seat) made, Spare (s.stamping made) | kit _, _ | sealed .., _ | judge .., _ => (spareStamped _ _ _ _).withLinks _
end Seat
namespace Hall
variable {G : Floor} {J : Hall G}
def Ways.takingsAt (ways : J.Ways) (x : J.Secrets) (hash : Hash) (own : J.face.Published) : ∀ w, J.Turn w → (keyedTurns Unit).BatchFile → Option Takings
  | .first, mode => (ways mode.1).takings (x.own _) hash (own.elim (·.1 mode.1) default) mode.2
  | .board, _ => fun _ => none
theorem leavesAll (formed : J.FormedOnce) (made : J.Made) : Blind (stamping made) ∧ Spare (stamping made) :=
  have each : ∀ w, Blind (stampingAt made w) ∧ Spare (stampingAt made w) := fun
    | .first => ⟨fun k m => (Seat.cheapAt _ (formed.1 m.1)).2.2 (k m.1) m.2, fun k m => Seat.spare _ _ (k m.1) m.2⟩ | .board => ⟨fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  ⟨fun k m => (each _).1 (k.1 m.1) m.2, fun k m => (each _).2 (k.1 m.1) m.2⟩
variable (t : Fin J.n → Stamps) (x : J.Secrets)
theorem fewSlots : ∀ e m, ((((nfleet J t).sites x.own).life e).Q m).slots ≤ 2 ^ 24 := fleetSlots _ _ fun (i : Fin J.n) room => (((Seat.steady (J.seat i) (J.tables i)).1.1.one.small.2 room).1.1.2 :)
def seatsLaid : InTurns (Once.seatsProgram t x) (2 ^ 24) := joint _ (fewSlots t x) _ _
def laid : InTurns (Once.program t x) (2 ^ 24) := court _ (seatsLaid t x) Compiler.Joint.noStock (nodes := noNode) finZeroElim
theorem laid_starts (ω) : (Once.programFrom t x ω).Always fun y => (laid t x).Ahead ∅ ∅ ∅ y.2.2 y.2.2 :=
  courtFrom_starts _ (seatsLaid t x) Compiler.Joint.noStock (nodes := noNode) finZeroElim (jointFrom_starts _ (fewSlots t x) ((nfleet J t).firsts x.own) ((nstar J t).files (x.nhands t))) ω
end Hall
namespace Halls
variable {G : Floor} {J : Halls G}
def opens (formed : J.FormedOnce) (standIn : J.Secrets) : SealedInTurns (onceSimulator standIn) (·.2.2) :=
  (((Sealed.ahead (I := J.taggedFace) fun _ => ((Bits.chosen (fun ids => Hall.laid _ (standIn ids)) _).sealed (picked_starts _ fun ids => Hall.laid_starts _ (standIn ids))).kept).recast (R := J.addingOnce)
    (leaves (fun k m => (Hall.leavesAll (formed m.1) _).1 (k.2 m.1) m.2) (fun k m => (Hall.leavesAll (formed m.1) _).2 (k.2 m.1) m.2) partKept)).graded _).routed
/-- **The simulator**: that of the service below, which opens a slot of a kit or a judge when it is told its bits. -/
def bitsSimulator (formed : J.FormedOnce) (standIn : J.Secrets) := (opens formed standIn).simulator
variable (crew : J.Crew)
def Crew.bitsLeak := VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn crew.leak
/-- Each batch of the picked hall at the seat that ran, by its verifier and files. -/
def Crew.Accepted (hash : Hash) (view : ServiceView (J.onceInterface.withBits SlotOpening)) : Prop := VerifiableInference.Accepted fileInTurn
  (fun _ file => (gate view.published.1 file.1).bind fun mode => (crew.ways _).takingsAt (crew.secrets _) hash (view.published.2.1.1 mode.1).2 _ mode.2 file.2) (·.1) (·.2) view
end Halls

/-! ## Proofs -/
namespace Bits.Proof
theorem among {X F K Z : Type} {M P : X → Type} {file : K → Option (ℕ × Bytes)} {x files} {pick : M x → F → Option Z} {T S} {v : ServiceView (proving (Sigma M) (Sigma P) F K)}
    (k : Openable file pick T S (ServiceView.among (I := proving Unit Unit F K) x files v)) : Openable file (fun m f => (gate x m).bind (pick · f)) T S v := by
  intro t m f l e b z all p
  obtain ⟨u, y, z⟩ := Option.bind_eq_some_iff.1 z
  refine k (((v.batches.map fun b => (gate x b.1).isSome).take t).count true) u f l ?_ b z all (List.mem_filterMap.2 ⟨_, p, by simp [Kits.placed, e, y]⟩)
  clear p k; simp only [ServiceView.among]
  generalize v.batches = all at e
  induction all generalizing t with
  | nil => cases e
  | cons a rest ih =>
    obtain _ | t := t; · cases e; simp [y]
    have := ih _ e; cases c : gate x a.1 <;> simpa [c] using this
theorem seatFine : ∀ {s : Seat} {T} (o : s.Ways T) x b, ∀ told ∈ (o.leak x b).support, InOrder told.1.2.2
  | .kit _, _, _, _, b | .sealed .., _, _, _, b => fineRooms b | .judge .., _, _, _, b => fineJudge (f := fun _ => (b.mode, b.corrupted.map fun _ => none))
theorem seatTaken {hash} : ∀ {s : Seat} {T} (o : s.Ways T) x v, o.OnceServed x hash v → Openable fileInTurn (o.takings x hash (v.commitment, v.published)) (·.1) (·.2) v
  | .kit _, _, _, _, _, k | .sealed .., _, _, _, _, k => taking (asRunBy k)
  | .judge .., _, _, _, _, k => fun t _ f l e => taking (Judge.Proof.openableLinked k) t _ f l ((List.getElem?_map ..).trans (congrArg _ e))
end Bits.Proof
namespace Halls
variable {G : Floor} {J : Halls G}
theorem fine (crew : J.Crew) (b) : ∀ told ∈ (crew.leak b).support, InOrder told.1.2.2 :=
  have each {K : Hall G} (ways : K.Ways) (x) : ∀ w b, ∀ told ∈ (ways.leakAt x w b).support, InOrder told.1.2.2 := fun
    | .first, _ => fun _ m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ seatFine _ _ _ y m | .board, _ => fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ nofun
  fun _ m => let ⟨_, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; let ⟨y, m, e'⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ e' ▸ each _ _ _ _ y m
theorem taken (crew : J.Crew) (hash below view) (k : crew.OnceServed hash below) (shows : Compiler.Bits.Shows () openingAt seatInTurn below view) : crew.Accepted hash view := by
  have one {K : Hall G} {ways : K.Ways} {x v stamps} (k : ways.OnceServed x hash v stamps) : Openable fileInTurn (fun mode => ways.takingsAt x hash (v.published.1 mode.1).2 _ mode.2) (·.1) (·.2) v := by
    obtain ⟨own, e, k, -⟩ := k
    refine each (v := v.without) (pick := fun i => ways.takingsAt x hash (v.published.1 i).2 (who i)) (Fin.cases ?_ (Fin.cases (fun _ _ _ _ _ => nofun) finZeroElim))
    rw [show (v.published.1 0).2 = .inl own.published from congrArg (·.published) e]; erw [e]
    exact each (v := own.without) fun i => seatTaken _ _ _ (k i)
  rw [Crew.Accepted, (Prod.mk.inj shows.1).2]
  have := among (x := below.published.1) (files := below.published.2.1) (v := ({ KL.asRun below with published := ⟨_, below.published.2.1⟩ } : ServiceView J.keyedAsRun)) (one k.1.2 :)
  exact Openable.accepted Openable.seatsInTurn (Openable.asRun (v := below) this) shows
variable [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.Secrets} (quiet : ∀ ids, (standIn ids).Quiet) (stands : Tied standIn)
include room quiet stands
/-- **4 and 5 with bits for picked halls**, by one simulator for all crews, fixed, or drawn among those with one leak. One view sees all that kits, judges, roots, twins, bonds and pairs show. -/
theorem crewsServeWithBits (crew : J.Crew) :
    ServesWithBits () openingAt seatInTurn crew.onceService J.limits crew.OnceServed crew.Accepted (bitsSimulator formed standIn) crew.bitsLeak (J.error + Lifetime.turns / 2 ^ 166) ∧
    ∀ count (crews : Fin (count + 1) → J.Crew) keys, (∀ c, (crews c).leak = crew.leak) → ServesWithBits () openingAt seatInTurn (onceDrawnBy crews keys) J.limits (fun hash view => ∃ c, (crews c).OnceServed hash view)
      (fun hash view => ∃ c, (crews c).Accepted hash view) (bitsSimulator formed standIn) crew.bitsLeak (J.error + (if keys.isSome then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166) :=
  have k := crewsServeUnderAllKeys formed room quiet stands
  ⟨serves _ (fine crew) (taken crew) (k.1 crew) turns, fun n crews keys one => serves _ (fine crew) (fun h u v ⟨c, a⟩ b => ⟨c, taken (crews c) h u v a b⟩) ((k.2 n crews keys).imp_right (· _ one)) turns⟩
include formed standIn in
/-- Any two crews look alike at equal leaks. -/
theorem crewsLookAlikeWithBits (crew other : J.Crew) : let error := J.error + Lifetime.turns / 2 ^ 166
    AlikeWithBits crew.onceService.handsBitsInTurns other.onceService.handsBitsInTurns crew.bitsLeak other.bitsLeak J.limits (error + error) :=
  alikeOf (crewsServeWithBits formed room quiet stands crew).1.2 (crewsServeWithBits formed room quiet stands other).1.2
end Halls
end KL.Final
