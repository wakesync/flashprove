-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Services.Judge
import Proofs.Services.RingBase

/-! Sets and judges in one view: on common masters, under roots, and in halls that are picked. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Compiler.Joint (Who who gate)
abbrev KeyedFile : Type := (keyedTurns Unit).BatchFile
/-- A batch's scores, and what its verifier takes: a request with its file and opening, and a slot. -/
abbrev Checks : Type := (ClientRequest → Option ℕ) × (ClientRequest → (client : Bytes) → SlotOpening → Prop) × (ℕ → Option Bytes → Prop)
/-- Each batch by the checks of the place that its file names. -/
def AcceptedBy {M : Type} (checks : M → KeyedFile → Option Checks) : List (Handed (inTurns M Unit (M × KeyedFile))) → Prop := Accepted fileInTurn (fun _ file => checks file.1 file.2) (·.1) (·.2.1) (·.2.2)
/-- The place that runs is declared, and the file names it. -/
def routedClaims {M : Type} (P : Type) (route : M → List ClientRequest → M) (batch : M → List ClientRequest → Option Graded) : Claims (inTurns M P (M × KeyedFile)) M := ⟨route, fun ran file => file.1 = ran, batch⟩
/-- Both give each turn and each of its requests and slots the same values. -/
def Claims.Agree {I : Interface} {D : Type} (claims other : Claims I D) : Prop := ∀ mode requests, claims.declared mode requests = other.declared mode requests ∧
  (∀ number, ∀ request ∈ requests[number]?, claims.revealed mode requests number request = other.revealed mode requests number request) ∧ claims.bits mode requests = other.bits mode requests
section
variable (hash : Hash) (files : Commitment × List ProofFiles)
def OneSet.checks {kinds} {rooms : Rooms kinds} (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights) {W S} {modes : Modes (rooms.Places × Tag) W S ℕ} (Y : Outer modes) (mode : Option rooms.Places) (file : KeyedFile) : Option Checks :=
  (batchIn mode file).map fun batch => (provider.score weights batch.1.1, OneSet.TakenBy provider safeguard weights Y hash files.1 files.2 batch, Rooms.SlotTakenBy Y hash files.1 files.2 batch)
def OneJudge.checks {judge : Final.Judge} (safeguard : judge.Safeguard) (weights : judge.Weights) (mode : Option Unit) (file : KeyedFile) : Option Checks :=
  (batchIn mode file).map fun batch => (fun _ => none, OneJudge.Takes safeguard weights hash files.1 files.2 batch, judge.TakesSlot hash files.1 files.2 batch)
end

namespace AtSeat
def batch : (s : Final.Seat) → s.Secrets → Option s.Places → List ClientRequest → Option Graded
  | .kit s, x | .sealed s _, x => OneSet.batch s.provider x.2 x.1
  | .judge .., x => fun asked requests => asked.map fun _ => OneJudge.judged x.2 x.1 requests
def checks : (s : Final.Seat) → s.Secrets → Hash → Commitment × List ProofFiles → Option s.Places → KeyedFile → Option Checks
  | .kit s, x => fun hash files => OneSet.checks hash files s.provider x.2 x.1 s.rooms.outer
  | .sealed s b, x => fun hash files => OneSet.checks hash files s.provider x.2 x.1 (s.rooms.outerUnder b)
  | .judge .., x => fun hash files mode => OneJudge.checks hash files x.2 x.1 (mode.map fun _ => ())
def Served : (s : Final.Seat) → s.Secrets → Hash → Record (keyedTurns s.Places) → Prop
  | .kit s, x => fun hash => OneSet.AsRunBy s.provider x.1 s.budget s.rooms.outer (Final.Provider.Opens (setup := s.rooms.setup 0) x.2 x.1 hash) hash
  | .sealed s b, x => fun hash => OneSet.AsRunBy s.provider x.1 s.budget (s.rooms.outerUnder b) ((s.rooms.sealed b 0).Opens x.2 x.1 hash) hash
  | .judge _ _ b _, x => fun hash r => OneJudge.Linked x.2 x.1 b hash ⟨r.commitment, r.published, r.turns.map fun shown => (shown.1.map fun _ => (), shown.2), []⟩
/-- As for the seat under that provider. -/
def batchBy : {s : Final.Seat} → {T : s.Tables} → s.Ways T → type_of% (batch s)
  | .kit s, _, o => batch (.kit (s.runBy o.1)) | .sealed s b, _, o => batch (.sealed (s.runBy o.1) b) | .judge j P b r, _, _ => batch (.judge j P b r)
def checksBy : {s : Final.Seat} → {T : s.Tables} → s.Ways T → type_of% (checks s)
  | .kit s, _, o => checks (.kit (s.runBy o.1)) | .sealed s b, _, o => checks (.sealed (s.runBy o.1) b) | .judge j P b r, _, _ => checks (.judge j P b r)
def ServedBy : {s : Final.Seat} → {T : s.Tables} → s.Ways T → type_of% (Served s)
  | .kit s, _, o => Served (.kit (s.runBy o.1)) | .sealed s b, _, o => Served (.sealed (s.runBy o.1) b) | .judge j P b r, _, _ => Served (.judge j P b r)
end AtSeat

namespace OnMasters
variable {J : Bench} (x : J.Secrets)
def claims : Claims J.interface J.interface.Mode := routedClaims _ (Bench.route x) fun asked => AtSeat.batch _ (x _) asked.2
/-- Each seat serves as alone, under one commitment for each master. -/
def Served (hash : Hash) (r : Record J.interface) : Prop := (((∀ i, AtSeat.Served (J.seat i) (x i) hash (Record.only (I := keyedTurns Unit) r.asRun i)) ∧
    ∃ id : Fin J.masters → Commitment, ∀ i, (r.published i).1 = id (J.master i false) ∧ (r.published i).2.map (·.safeguardCommitment) = [id (J.master i true)]) ∧
  ∀ shown ∈ r.turns, ⟨shown.2.1.1.1, (J.seat _).standsFor shown.2.1.1.2⟩ = shown.1) ∧ AcceptedBy (fun ran => AtSeat.checks _ (x _) hash (r.published ran.1) ran.2) r.handed
end OnMasters

namespace WithJudges
variable {J : Court} (x : J.Secrets) (hash : Hash)
/-- The board's turns have no values. -/
def batchAt : ∀ w, J.Turn w → List ClientRequest → Option Graded
  | .first, mode => OneSet.batch (J.ring.site mode.1).provider (x.kits.own _).2 (x.kits.own _).1 mode.2
  | .board, _ => fun _ => none
  | .other j, mode => fun requests => mode.map fun _ => OneJudge.judged (x.judge j).2 (x.judge j).1 requests
def claims : Claims J.onceInterface J.interface.Mode := routedClaims _ (Court.route x) fun asked => batchAt x _ asked.2
def checksAt (own : Commitment × J.face.Published) : ∀ w, J.Turn w → KeyedFile → Option Checks
  | .first, mode => OneSet.checks hash ((own.2.elim id default).1 mode.1) (J.ring.site mode.1).provider (x.kits.own _).2 (x.kits.own _).1 (J.ring.site _).rooms.outer mode.2
  | .board, _ => fun _ => none
  | .other j, mode => OneJudge.checks hash (own.1, own.2.elim default id) (x.judge j).2 (x.judge j).1 mode
def ServedAt (stamps : J.Program → Tag × Bytes) : ∀ w, Record (J.keyedFace.moded (J.Turn w)) → Prop
  | .first, r => ∃ files, r.published = .inl files ∧ Ring.ServedUnder x.kits hash ⟨r.commitment, files, r.turns, []⟩ fun i g => stamps (.inl (i, g))
  | .board, _ => True
  | .other j, r => ∃ files, r.published = .inr files ∧ OneJudge.Linked (x.judge j).2 (x.judge j).1 (J.budget j) hash ⟨r.commitment, files, r.turns, []⟩
/-- Sets and judges serve as alone. -/
def Served (r : Record J.onceInterface) : Prop := let own : Record J.keyedInterfaceAsRun := { r.asRun with published := r.published.1 }
  ((∀ i, ServedAt x hash r.published.2 (who i) (Record.only (I := J.keyedFace) own.without i)) ∧
    ∀ shown ∈ r.turns, ⟨shown.2.1.1.1, J.standsFor _ shown.2.1.1.2⟩ = shown.1) ∧ AcceptedBy (fun ran => checksAt x hash (r.published.1.1 ran.1) _ ran.2) r.handed
end WithJudges

namespace InHalls
variable {G : Floor}
section
variable {J : Hall G} (ways : J.Ways) (x : J.Secrets) (hash : Hash)
def batchAt : ∀ w, J.Turn w → List ClientRequest → Option Graded | .first, mode => AtSeat.batchBy (ways mode.1) (x.own _) mode.2 | .board, _ => fun _ => none
def checksAt (own : J.face.Published) : ∀ w, J.Turn w → KeyedFile → Option Checks
  | .first, mode => AtSeat.checksBy (ways mode.1) (x.own _) hash (own.elim (·.1 mode.1) default) mode.2
  | .board, _ => fun _ => none
/-- Each seat serves as alone, and twins pass. -/
def HallServed (r : Record J.keyedAsRun) (stamps : J.Program → Tag × Bytes) : Prop := let seats := Record.only (I := J.keyedFace) r.without 0
  ∃ files, seats.published = .inl files ∧ (∀ i, AtSeat.ServedBy (ways i) (x.own i) hash (Record.only (I := keyedTurns Unit) ⟨seats.commitment, files.1, seats.turns, []⟩ i)) ∧ Hall.BegunOnce hash files stamps
end
variable {J : Halls G} (crew : J.Crew)
def claims : Claims J.onceInterface J.interface.Mode := routedClaims _ crew.route fun asked => batchAt (crew.ways _) (crew.secrets _) _ asked.2.2
/-- The hall is the one that the shown commitments pick, and its turns are served. -/
def Served (hash : Hash) (r : Record J.onceInterface) : Prop := let files := r.published.2.1
  ((r.published.1 = J.pick (Hall.shownId (J := (J.runBy crew.other).hall _) files ∘ J.named) ∧
    HallServed (crew.ways _) (crew.secrets _) hash ⟨r.commitment, files, r.asRun.turns.filterMap fun b => (gate r.published.1 b.1).map (·, b.2), []⟩ r.published.2.2) ∧
    ∀ shown ∈ r.turns, ⟨shown.2.1.1.1, (crew.ways _).standsFor shown.2.1.1.2⟩ = shown.1) ∧
  AcceptedBy (fun ran file => (gate r.published.1 ran).bind fun mode => checksAt (crew.ways _) (crew.secrets _) hash (files.1 mode.1).2 _ mode.2 file) r.handed
end InHalls

/-! ## Proofs -/
namespace Carry
local notation "Batch" => VerifiableInference.Batch
section
variable {M : Type} (isBatch : M → Bool) (admits : M → List ClientRequest → Prop) (route : M → List ClientRequest → M) (batch : M → List ClientRequest → Option Graded)
def Leaks (leak : Batch M → PMF ((M × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ))) : Prop := ∀ m (members : List (ClientRequest × Bool)), let l := members.map (·.1); let b : Batch _ := ⟨m, members⟩; let c := batch m l
  isBatch (route m l) = c.isSome ∧ ∃ y, leak b = .pure ((route m l, b.corrupted.map fun r => c.bind (·.score r), c.map fun c => (b.corrupted.map c.served, Provider.numbers b)), y) ∧ ∀ slot, bitsInTurn y slot = c.map (·.bits slot)
def Tie (checks : M → KeyedFile → Option Checks) : Prop := ∀ m l f, admits m l → ∀ z ∈ checks (route m l) f, ∀ i, ∀ r ∈ l[i]?, ∀ client given, z.2.1 r client given →
  ∃ c ∈ (routedClaims Unit route batch).revealed m l i r, c.score = z.1 r ∧ c.bits = given.2
def Lates (now : Batch M → M) (all : Batch M → Option (List ℕ)) (own : Batch M → ClientRequest → Option ℕ × Bool) : Prop := ∀ m (members : List (ClientRequest × Bool)), let l := members.map (·.1); let b : Batch _ := ⟨m, members⟩; let c := batch m l
  admits m l → now b = route m l ∧ isBatch (route m l) = c.isSome ∧ (∀ slot, bitsInTurn (all b) slot = c.map (·.bits slot)) ∧ ∀ r ∈ l, own b r = (c.bind (·.score r), c.any (·.served r))
abbrev placeReads : Reads M M (M × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (Option ℕ)) := inTurnsReads (fun _ => isBatch) fun _ => Prod.mk
variable {isBatch admits route batch} {P N : Type}
theorem Leaks.tells {leak} (k : Leaks isBatch route batch leak) : Tells (routedClaims P route batch) (placeReads isBatch) (servedSlots ·.2.2) bitsInTurn leak :=
  tellsInTurns (claims := routedClaims P route batch) (told := fun a : _ × _ × _ => a.2.2) (fun _ _ _ => rfl) k
theorem Tie.accepted {checks below view hd} (k : Tie admits route batch checks) (o : Openable (P := P) fileInTurn checks (·.2.1) (·.2.2) (KL.asRun below)) (shows : Bits.Shows () openingAt seatInTurn below view)
    (items : Items (routedClaims P route batch) admits view hd) : AcceptedBy checks hd :=
  Carry.accepted ((Openable.asRun o).accepted Openable.seatsInTurn shows) items (by rintro m l ⟨_, f⟩ a ⟨⟩; exact k m l f a)
def lateReading (isBatch : M → Bool) (P : Type) : Reading ((inTurns M P (M × KeyedFile)).withBits SlotOpening).later M Unit (Option ℕ ⊕ Option (ClientRequest × Option Revealed)) M
    (ℕ ⊕ ℕ → Option (Option ℕ) ⊕ Option (ClientRequest × (Option ℕ × Bool) × Option (Option (Option ℕ)))) := let bit d (v : Option ℕ) := if isBatch d then some v else none
  ⟨fun _ d _ => d, fun _ d _ v _ => v.map (bit d) (·.map fun x => (x.1, (x.2.bind (·.score), x.2.any (·.served)), if x.2.any (·.served) then some (bit d (x.2.bind (·.bits))) else none))⟩
theorem Lates.hides {now all own S s} {limits : Limits M} {ε count} (k : Lates isBatch limits.admits route batch now all own) (old : ZeroKnowledgeLaterWithBits (I := inTurns M P (M × KeyedFile)) S s now (fun b => bitsInTurn (all b)) own (·.2) limits ε)
    (same : limits.batches = count := by rfl) : HidesLaterBy s limits (routedClaims P route batch) (simulator S.byAsk (lateReading isBatch P) count N) ε := by
  have := hidesLaterBy (N := N) (claims := routedClaims P route batch) old (fun _ => id) (fun _ d v => if isBatch d then some v else none) (fun x => (x.bind (·.score), x.any (·.served))) (fun m members a => ?_) same
  · exact (congrArg (fun g => HidesLaterBy s limits (routedClaims P route batch) (simulator S.byAsk g count N) ε) (by rfl)).mp this
  obtain ⟨p, q, t, u⟩ := k m members a
  simp only [routedClaims, Claims.bits, Claims.revealed, q]
  refine ⟨p, fun slot => (t slot).trans ?_, fun i r e => ?_⟩; · cases batch m _ <;> rfl
  rw [u r (List.mem_of_getElem? e)]; cases batch m _ <;> exact ⟨rfl, id⟩
end
section
variable {ι : Type} {M : ι → Type} {isBatch : ∀ i, M i → Bool} {admits : ∀ i, M i → List ClientRequest → Prop} {route : ∀ i, M i → List ClientRequest → M i} {batch : ∀ i, M i → List ClientRequest → Option Graded}
theorem Leaks.all {leak : ∀ i, Batch (M i) → _} (k : ∀ i, Leaks (isBatch i) (route i) (batch i) (leak i)) : Leaks (M := Σ i, M i) (fun m => isBatch _ m.2) (fun m l => ⟨m.1, route _ m.2 l⟩) (fun m => batch _ m.2)
    fun b => (leak b.mode.1 ⟨b.mode.2, b.members⟩).map fun told => ((⟨b.mode.1, told.1.1⟩, told.1.2), told.2) :=
  fun m members => let ⟨a, y, e, b⟩ := k m.1 m.2 members; ⟨a, y, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), b⟩
theorem Tie.all {checks : ∀ i, M i → _} (k : ∀ i, Tie (admits i) (route i) (batch i) (checks i)) : Tie (M := Σ i, M i) (fun m => admits _ m.2) (fun m l => ⟨m.1, route _ m.2 l⟩) (fun m => batch _ m.2) fun m => checks _ m.2 := fun m => k m.1 m.2
theorem Lates.all {now : ∀ i, Batch (M i) → M i} {all : ∀ i, Batch (M i) → _} {own : ∀ i, Batch (M i) → _} (k : ∀ i, Lates (isBatch i) (admits i) (route i) (batch i) (now i) (all i) (own i)) : Lates (M := Σ i, M i) (fun m => isBatch _ m.2) (fun m => admits _ m.2) (fun m l => ⟨m.1, route _ m.2 l⟩) (fun m => batch _ m.2)
    (fun b => ⟨b.mode.1, now _ ⟨b.mode.2, b.members⟩⟩) (fun b => all _ ⟨b.mode.2, b.members⟩) fun b => own _ ⟨b.mode.2, b.members⟩ := fun m members a => (k m.1 m.2 members a).imp_left (congrArg _)
end
theorem checking {M P F K Z : Type} {file : K → Option (ℕ × Bytes)} {pick : M → F → Option Z} {c : Z → _} {T S} {v : ServiceView (proving M P F K)} (k : Openable file pick T S v) :
    Openable (Z := Checks) file (fun m f => (pick m f).map fun z => (c z, T z, S z)) (·.2.1) (·.2.2) v := by
  rintro turn m f l e _ z; obtain ⟨b, u, rfl⟩ := Option.map_eq_some_iff.1 z; exact k turn m f l e b u
variable [Lifetime]
section
variable {kinds} {rooms : Rooms kinds} {provider : rooms.Provider} {s : rooms.Safeguard} {w : rooms.Weights}
theorem setTies {W S} {modes : Modes (rooms.Places × Tag) W S ℕ} {Y : Outer modes} {h files} : Tie provider.limits.admits (provider.route s w) (OneSet.batch provider s w) (OneSet.checks h files provider s w Y) := by
  rintro (_ | m) l (_ | f | f) a _ ⟨⟩ i r e _ _ t; exact setTie (fitting _ _ a) rfl e (takesSays (show OneSet.TakenBy provider s w Y h files.1 files.2 (_, f) r _ _ from t) :)
omit [Lifetime] in
variable (provider s w) in
theorem setLeaks : Leaks Option.isSome (provider.route s w) (OneSet.batch provider s w) (provider.leak s w) := leakRooms
omit [Lifetime] in
theorem setOpens {W S} {modes : Modes (rooms.Places × Tag) W S ℕ} {Y : Outer modes} {h budget Opens v} (k : provider.AsRunBy budget s w h Y Opens v) :
    Openable fileInTurn (OneSet.checks h (v.commitment, v.published) provider s w Y) (·.2.1) (·.2.2) v := checking (openRooms k)
theorem setLates {admits} : Lates Option.isSome admits (provider.route s w) (OneSet.batch provider s w) (provider.picked s w) (provider.verdictsIn s w) fun b r => let c := provider.scoreIn s w b r; (c, c.isSome) := by
  rintro (_ | m) members _ _ _ -; · exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  exact ⟨rfl, rfl, fun slot => congrArg some ((range_at ..).trans (by simp +zetaDelta only [graded, List.map_map]; rfl)), fun _ _ => rfl⟩
end
section
variable {judge : Final.Judge} (P : judge.Provider) {s : judge.Safeguard} {w : judge.Weights} {X : Type} {u : Option X → Option Unit} (plain : u none = none ∧ ∀ y, u (some y) = some () := by exact ⟨rfl, fun _ => rfl⟩)
include plain
theorem judgeTies {h files} : Tie (fun m => P.limitsWithLinks.admits (u m)) (fun m _ => m) (fun m l => m.map fun _ => OneJudge.judged s w l) fun m => OneJudge.checks h files s w (u m) := by
  rintro (_ | m) l f <;> simp only [plain.1, plain.2]; · nofun
  obtain _ | f | f := f <;> rintro a _ ⟨⟩ i r e _ _ t; exact ⟨_, rfl, rfl, judgeTie P a e t⟩
theorem judgeLates : Lates Option.isSome (fun m => P.limitsWithLinks.admits (u m)) (fun m _ => m) (fun m l => m.map fun _ => OneJudge.judged s w l) (·.mode)
    (fun b => b.mode.map fun _ => (List.range judge.schedules.slots).map (judge.verdicts w s (System.texts (b.members.map (·.1))))) fun _ r => (none, judge.Asked r) := by
  rintro (_ | m) members <;> simp only [plain.1, plain.2]
  exacts [fun a => ⟨trivial, rfl, fun _ => rfl, by rw [show List.map _ members = [] from a]; nofun⟩, fun _ => ⟨trivial, rfl, fun slot => congrArg some (range_at ..), fun _ _ => rfl⟩]
omit P [Lifetime] in
theorem judgeLeaks : Leaks Option.isSome (fun m _ => m) (fun m l => m.map fun _ => OneJudge.judged s w l)
    fun b => (leakWithLinks (Judge.Provider.leakWithBits s w) ⟨u b.mode, b.members⟩).map fun told => ((b.mode, b.corrupted.map fun _ => none, told.1), told.2) := by
  rintro (_ | m) members <;> simp only [plain.1, plain.2]; · exact ⟨rfl, _, PMF.pure_map .., fun _ => rfl⟩
  obtain ⟨_, e, v⟩ := judgeLeak (s := s) (w := w) (some m) members
  exact ⟨rfl, _, (congrArg (PMF.map _) ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))).trans (PMF.pure_map ..), fun slot => congrArg some (v slot)⟩
end
theorem seatTies {h files} : ∀ (s : Final.Seat) x, Tie s.admits (s.route x) (AtSeat.batch s x) (AtSeat.checks s x h files)
  | .kit _, _ | .sealed .., _ => setTies | .judge _ P .., _ => judgeTies P (u := Option.map fun _ => ())
theorem seatLates : ∀ (s : Final.Seat) x, Lates Option.isSome s.admits (s.route x) (AtSeat.batch s x) (s.picked x) (s.verdictsIn x) (s.ownIn x)
  | .kit _, _ | .sealed .., _ => setLates | .judge _ P .., _ => judgeLates P (u := Option.map fun _ => ())
theorem seatLeaks : ∀ (s : Final.Seat) x, Leaks Option.isSome (s.route x) (AtSeat.batch s x) (s.leak x)
  | .kit _, _ | .sealed .., _ => leakRooms | .judge .., _ => judgeLeaks (u := Option.map fun _ => ())
theorem seatServed {h} : ∀ (s : Final.Seat) x v, s.OnceServed x h v → AtSeat.Served s x h (recorded v []) ∧ Openable fileInTurn (AtSeat.checks s x h (v.commitment, v.published)) (·.2.1) (·.2.2) v
  | .kit _, _, _, k | .sealed .., _, _, k => ⟨asRunBy k, setOpens k⟩
  | .judge .., _, _, k => ⟨judgeRuns k, fun t _ f l e => checking (judgeLinked k) t _ f l ((List.getElem?_map ..).trans (congrArg _ e))⟩
theorem waysTies {h files} : ∀ {s : Final.Seat} {T} (o : s.Ways T) x, Tie s.admits (o.route x) (AtSeat.batchBy o x) (AtSeat.checksBy o x h files)
  | .kit s, _, o, _ => seatTies (.kit (s.runBy o.1)) _ | .sealed s b, _, o, _ => seatTies (.sealed (s.runBy o.1) b) _ | .judge .., _, _, _ => seatTies _ _
theorem waysLeaks : ∀ {s : Final.Seat} {T} (o : s.Ways T) x, Leaks Option.isSome (o.route x) (AtSeat.batchBy o x) (o.leak x)
  | .kit s, _, o, _ => seatLeaks (.kit (s.runBy o.1)) _ | .sealed s b, _, o, _ => seatLeaks (.sealed (s.runBy o.1) b) _ | .judge .., _, _, _ => seatLeaks _ _
theorem waysServed {h} : ∀ {s : Final.Seat} {T} (o : s.Ways T) x v, o.OnceServed x h v → AtSeat.ServedBy o x h (recorded v []) ∧ Openable fileInTurn (AtSeat.checksBy o x h (v.commitment, v.published)) (·.2.1) (·.2.2) v
  | .kit s, _, o, _ => seatServed (.kit (s.runBy o.1)) _ | .sealed s b, _, o, _ => seatServed (.sealed (s.runBy o.1) b) _ | .judge .., _, _, _ => seatServed _ _
theorem carriesBench {J : Bench} (x : J.Secrets) : Carries (OnMasters.claims x) J.limits.admits () openingAt seatInTurn (Bench.OnceServed x) (OnMasters.Served x) := fun h u _ hd k shows items =>
  ⟨⟨⟨fun i => (seatServed _ _ _ (k.1.1 i)).1, k.1.2⟩, k.2⟩, (Tie.all fun i => seatTies (J.seat i) (x i)).accepted (Bits.Proof.each (v := asRun u) fun i => (seatServed _ _ _ (k.1.1 i)).2) shows items⟩
section
omit [Lifetime] in
def courtBatch {n} {ι X : Type} {M : ι → Type} {O : Fin n → Type} : ∀ w : Who n, w.Turn (Σ i, Option (M i)) X O → Bool | .first, m => m.2.isSome | .board, _ => false | .other _, m => m.isSome
variable {J : Court} (x : J.Secrets)
theorem courtLeaks : Leaks (fun m : J.interface.Mode => courtBatch _ m.2) (Court.route x) (fun m => WithJudges.batchAt x _ m.2) (Court.leak x) :=
  have each : ∀ w, Leaks (courtBatch w) (Court.routeAt x w) (WithJudges.batchAt x w) (Court.leakAt x w) := fun
    | .first => (Leaks.all fun i => setLeaks (J.ring.site i).provider (x.kits.own i).2 (x.kits.own i).1 :) | .board => fun _ _ => ⟨rfl, _, rfl, fun _ => rfl⟩ | .other _ => judgeLeaks (u := id)
  Leaks.all fun i => each (who i)
abbrev courtAdmits (J : Court) (w : Who J.judges) : J.Turn w → List ClientRequest → Prop := w.admits J.ring.circle.limits.admits fun j => (J.provider j).limitsWithLinks.admits
theorem courtLates : ∀ w, Lates (courtBatch w) (courtAdmits J w) (Court.routeAt x w) (WithJudges.batchAt x w) (Court.pickedAt x w) (Court.verdictsAt x w) (Court.ownAt x w)
  | .first => (Lates.all fun i => setLates (provider := (J.ring.site i).provider) (s := (x.kits.own i).2) (w := (x.kits.own i).1) (admits := (J.ring.site i).provider.limits.admits) :)
  | .board => fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩ | .other j => judgeLates (J.provider j) (u := id)
theorem carriesCourt : Carries (WithJudges.claims x) J.limits.admits () openingAt seatInTurn (Court.OnceServed x) (WithJudges.Served x) := fun h u _ hd k shows items => by
  have one {stamps} : ∀ w v, Court.OnceServedAt x h stamps w v → WithJudges.ServedAt x h stamps w (recorded v []) ∧ Openable fileInTurn (WithJudges.checksAt x h (v.commitment, v.published) w) (·.2.1) (·.2.2) v := fun
    | .first, _, ⟨own, rfl, k⟩ => ⟨⟨_, rfl, servedUnder k⟩, Bits.Proof.each (v := own.without) fun i => setOpens (k.1.1 i)⟩
    | .board, _, _ => ⟨trivial, fun _ _ _ _ _ => nofun⟩
    | .other _, _, ⟨_, rfl, k⟩ => ⟨⟨_, rfl, judgeRuns k⟩, checking (judgeLinked k)⟩
  have ties (own : Commitment × J.face.Published) : ∀ w, Tie (courtAdmits J w) (Court.routeAt x w) (WithJudges.batchAt x w) (WithJudges.checksAt x h own w) := fun
    | .first => (Tie.all fun i => setTies (provider := (J.ring.site i).provider) (s := (x.kits.own i).2) (w := (x.kits.own i).1) (Y := (J.ring.site i).rooms.outer) (h := h) (files := (own.2.elim id default).1 i) :) | .board => fun _ _ _ _ => nofun | .other j => judgeTies (J.provider j) (u := id)
  exact ⟨⟨fun i => (one _ _ (k.1 i)).1, k.2⟩, (Tie.all fun i => ties (u.published.1.1 i) (who i)).accepted
    (Bits.Proof.each (v := ServiceView.without (I := J.keyedFace.all fun i => J.Turn (who i)) { KL.asRun u with published := u.published.1 }) fun i => (one _ _ (k.1 i)).2 :) shows items⟩
end
section
variable {G : Floor} {J : Halls G} (crew : J.Crew)
theorem hallLeaks : Leaks (fun m : J.interface.Mode => courtBatch _ m.2.2) crew.route (fun m => InHalls.batchAt (crew.ways _) (crew.secrets _) _ m.2.2) crew.leak :=
  have each {K : Hall G} (ways : K.Ways) (x) : ∀ w, Leaks (courtBatch w) (ways.routeAt x w) (InHalls.batchAt ways x w) (ways.leakAt x w) := fun
    | .first => Leaks.all fun i => waysLeaks (ways i) _ | .board => fun _ _ => ⟨rfl, _, rfl, fun _ => rfl⟩
  Leaks.all fun ids => Leaks.all fun i => each (crew.ways ids) (crew.secrets ids) (who i)
theorem carriesHalls : Carries (InHalls.claims crew) J.limits.admits () openingAt seatInTurn crew.OnceServed (InHalls.Served crew) := fun h u _ hd k shows items => by
  have one {K : Hall G} {ways : K.Ways} {x v stamps} (k : ways.OnceServed x h v stamps) : InHalls.HallServed ways x h (recorded v []) stamps ∧ Openable fileInTurn (fun mode => InHalls.checksAt ways x h (v.published.1 mode.1).2 _ mode.2) (·.2.1) (·.2.2) v := by
    obtain ⟨own, e, k, b⟩ := k
    refine ⟨⟨own.published, congrArg (·.published) e, fun i => ?_, b⟩, Bits.Proof.each (v := v.without) (pick := fun i => InHalls.checksAt ways x h (v.published.1 i).2 (who i)) (Fin.cases ?_ (Fin.cases (fun _ _ _ _ _ => nofun) finZeroElim))⟩
    · exact (congrArg (fun l => AtSeat.ServedBy (ways i) (x.own i) h (Record.only (I := keyedTurns Unit) ⟨own.commitment, own.published.1, l, []⟩ i)) (congrArg (·.batches) e :)).mpr (waysServed _ _ _ (k i)).1
    rw [show (v.published.1 0).2 = .inl own.published from congrArg (·.published) e]; erw [e]
    exact Bits.Proof.each (v := own.without) fun i => (waysServed _ _ _ (k i)).2
  have ties {K : Hall G} (ways : K.Ways) (x : K.Secrets) (own : K.face.Published) : ∀ w : Who 0, Tie (w.admits (fun m => (K.seat m.1).admits m.2) fun j => (noNode j).takes) (ways.routeAt x w) (InHalls.batchAt ways x w) (InHalls.checksAt ways x h own w) := fun
    | .first => (Tie.all fun i => waysTies (h := h) (files := own.elim (·.1 i) default) (ways i) (x.own i) :) | .board => fun _ _ _ _ => nofun
  refine ⟨⟨⟨k.1.1, (one k.1.2).1⟩, k.2⟩, Tie.accepted ?_ (Bits.Proof.among (x := u.published.1) (files := u.published.2.1) (v := ({ KL.asRun u with published := ⟨_, u.published.2.1⟩ } : ServiceView J.keyedAsRun)) ((one k.1.2).2 :) :) shows items⟩
  rintro ⟨ids, i, m⟩ l f a z y
  obtain ⟨_, p, y⟩ := Option.bind_eq_some_iff.1 y
  obtain ⟨rfl, q⟩ := Sigma.mk.inj (Compiler.Joint.gate_eq p); cases q
  exact ties (crew.ways _) _ _ (who i) m l f a z y
end
omit [Lifetime]
variable {I : Interface} {D A : Type} {claims other : Claims I D} (same : claims.Agree other)
include same
theorem sameLeakInHalls {g : Reads I.Mode D A _} {served} {leak leak' : Batch I.Mode → PMF (A × Option (List ℕ))} (a : Tells claims g served bitsInTurn leak) (b : Tells other g served bitsInTurn leak') : leak = leak' := funext fun ⟨m, members⟩ => by
  obtain ⟨y, e, u, -⟩ := a m members; obtain ⟨y', e', u', -⟩ := b m members; obtain ⟨p, q, r⟩ := same m (members.map (·.1))
  have o : owns claims m members = owns other m members := congrArg _ (List.map_congr_left fun z n => congrArg _ (q _ _ (by rw [Option.mem_def, List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 n).1]; rfl)))
  have v slot : bitsInTurn y slot = bitsInTurn y' slot := by rw [u, u', p, r]
  obtain rfl : y = y' := by
    obtain _ | y := y <;> obtain _ | y' := y'; exacts [rfl, (nomatch v 0), (nomatch v 0), congrArg some (List.ext_getElem? fun i => Option.some.inj (v i))]
  rw [e, e', p, o]
theorem Items.agree (names : claims.Names = other.Names) {admits view hd} (k : Items other admits view hd) : Items claims admits view hd := fun y m => (k y m).imp_right fun r c e => (r c e).imp fun l ⟨a, b, d⟩ =>
  ⟨a, by rw [names, (same _ l).1]; exact b, fun o n => (d o n).imp fun i z => ⟨z.1, z.2.trans ((same _ l).2.1 i _ z.1).symm⟩⟩
end Carry
open Carry
variable [Lifetime] (N : Type)

/-! ## The statements -/
namespace OnMasters
variable {J : Bench} (room : J.HasRoom) (formed : J.FormedOnce) {own : J.Tables} {standIn : J.Secrets} (quiet : ∀ i, (J.seat i).Quiet (standIn i)) (stands : Bench.Tied own standIn)
include room formed quiet stands
/-- **Completeness and zero knowledge for sets and judges on common masters**, with fixed or drawn tables; also where requests are shown later. -/
theorem servesAndHides : ∃ simulator later, ∀ x : J.Secrets,
    let Serves (service : Service J.interface) error := Serves (N := N) service.handsBitsInTurns J.limits (claims x) (Served x) simulator (error + Lifetime.turns / 2 ^ 166) ∧
      HidesLaterBy (N := N) service.handsBitsInTurns J.limits (claims x) later (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    (∀ tables, Bench.Tied tables x → Serves (Bench.onceService tables x) J.onceError) ∧
    ∀ count (tables : Fin (count + 1) → J.Tables) keys, (∀ c, Bench.Tied (tables c) x) → Serves (Bench.onceDrawn tables x keys) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨bitsSimulator (I := J.interface) (placeReads (·.2.isSome)) (servedSlots ·.2.2) (Bench.bitsSimulator standIn formed own) Lifetime.turns N, simulator (Bench.showing standIn formed own).byAsk (lateReading (·.2.isSome) _) Lifetime.turns N, fun x =>
    have k := Bench.servesWithBits (x := x) room formed quiet stands; have a := (Leaks.all fun i => seatLeaks (J.seat i) (x i)).tells (P := J.interface.Published); have b := Lates.all fun i => seatLates (J.seat i) (x i)
    ⟨fun T t => ⟨serves (k.1 T t).1 a (carriesBench x) ((FilesAll.files routes).underRule _), Lates.hides (limits := J.limits) b (k.1 T t).2⟩,
      fun n T keys t => ⟨serves (k.2 n T keys t).1 a (carriesBench x) (.keyed (fun _ => FilesAll.files routes) keys), Lates.hides (limits := J.limits) b (k.2 n T keys t).2⟩⟩⟩
/-- **They look alike** at equal instances. -/
theorem lookAlike {x x' tables tables'} (tied : Bench.Tied tables x) (tied' : Bench.Tied tables' x') : let error := J.onceError + Lifetime.turns / 2 ^ 166
    Alike (Bench.onceService tables x).handsBitsInTurns (Bench.onceService tables' x').handsBitsInTurns J.limits (claims x) (claims x') N (error + error) :=
  let ⟨_, _, k⟩ := servesAndHides N room formed quiet stands; ((k x).1 _ tied).1.2.alike ((k x').1 _ tied').1.2
end OnMasters
namespace WithJudges
variable {J : Court} (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn)
include formed room quiet stands
/-- **Completeness and zero knowledge under roots, beside judges**, with rules that are fixed or drawn; also where requests are shown later. -/
theorem rulesServe : ∃ simulator later, ∀ (other : J.Other) (x : (J.runBy other).Secrets),
    let Serves (service : Service J.onceInterface) error := Serves (I := J.onceInterface) (D := J.interface.Mode) (N := N) service.handsBitsInTurns J.limits (claims x :) (Served x :) simulator (error + Lifetime.turns / 2 ^ 166) ∧
      HidesLaterBy (I := J.onceInterface) (D := J.interface.Mode) (N := N) service.handsBitsInTurns J.limits (claims x :) later (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    (∀ rules : Court.Rules x, Serves rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Court.Rules x) keys, Serves (Court.onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨bitsSimulator (I := J.onceInterface) (placeReads fun m => courtBatch _ m.2) (servedSlots ·.2.2) (Court.bitsSimulator formed standIn) Lifetime.turns N, simulator (Court.showing formed standIn).byAsk (lateReading (fun m : J.interface.Mode => courtBatch _ m.2) _) Lifetime.turns N, fun _ x =>
    have k := Court.rulesServeWithBits (x := x) formed room quiet stands; have l := Court.zeroKnowledgeLaterWithBits (x := x) formed room quiet stands
    have a := (courtLeaks x).tells (P := J.onceInterface.Published); have b := Lates.all fun i => courtLates x (who i)
    ⟨fun r => ⟨serves (k.1 r) a (carriesCourt x) ((FilesAll.files routes).underRule _), Lates.hides (limits := J.limits) b (l.1 r)⟩,
      fun n r keys => ⟨serves (k.2 n r keys) a (carriesCourt x) (.keyed (fun _ => FilesAll.files routes) keys), Lates.hides (limits := J.limits) b (l.2 n r keys)⟩⟩⟩
/-- Any two of them look alike at equal instances. -/
theorem rulesLookAlike {other other' : J.Other} {x : (J.runBy other).Secrets} {x' : (J.runBy other').Secrets} (rules : Court.Rules x) (rules' : Court.Rules x') : let error := J.error + Lifetime.turns / 2 ^ 166
    Alike (I := J.onceInterface) (D := J.interface.Mode) rules.onceService.handsBitsInTurns rules'.onceService.handsBitsInTurns J.limits (claims x :) (claims x' :) N (error + error) :=
  let ⟨_, _, k⟩ := rulesServe N formed room quiet stands; ((k _ x).1 rules).1.2.alike ((k _ x').1 rules').1.2
end WithJudges
namespace InHalls
variable {G : Floor} {J : Halls G} (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.Secrets} (quiet : ∀ ids, (standIn ids).Quiet) (stands : Halls.Tied standIn)
include formed room quiet stands
/-- **Completeness and zero knowledge for picked halls**, for a fixed crew, or one that is drawn among those with the same values. -/
theorem crewsServe : ∃ simulator, ∀ crew : J.Crew,
    Serves (N := N) crew.onceService.handsBitsInTurns J.limits (claims crew) (Served crew) simulator (J.error + Lifetime.turns / 2 ^ 166) ∧
    ∀ count (crews : Fin (count + 1) → J.Crew) keys, (∀ c, (claims (crews c)).Agree (claims crew)) → Serves (Halls.onceDrawnBy crews keys).handsBitsInTurns J.limits (claims crew)
      (fun hash r => ∃ c, Served (crews c) hash r) simulator (J.error + (if keys.isSome then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166) :=
  ⟨bitsSimulator (I := J.onceInterface) (placeReads fun m => courtBatch _ m.2.2) (servedSlots ·.2.2) (Halls.bitsSimulator formed standIn) Lifetime.turns N, fun crew =>
    have k := Halls.crewsServeWithBits formed room quiet stands crew; have a (crew : J.Crew) := (hallLeaks crew).tells (P := J.onceInterface.Published)
    ⟨serves k.1 (a crew) (carriesHalls crew) ((FilesAll.files routes).underRule _), fun n crews keys same => serves (k.2 n crews keys fun c => sameLeakInHalls (same c) (a _) (a _)) (a crew)
      (fun h u v hd ⟨c, b⟩ shows items => ⟨c, carriesHalls (crews c) h u v hd b shows (items.agree (same c) rfl)⟩) (.keyed (fun c => FilesAll.files (routes fun m l _ e => e.trans (same c m l).1)) keys)⟩⟩
/-- Any two crews look alike at equal instances. -/
theorem crewsLookAlike (crew other : J.Crew) : let error := J.error + Lifetime.turns / 2 ^ 166
    Alike crew.onceService.handsBitsInTurns other.onceService.handsBitsInTurns J.limits (claims crew) (claims other) N (error + error) :=
  let ⟨_, k⟩ := crewsServe N formed room quiet stands; (k crew).1.2.alike (k other).1.2
end InHalls
end TwoParty
