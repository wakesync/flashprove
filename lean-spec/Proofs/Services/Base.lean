-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ArchBatchWrongTop
import Proofs.Services.CarryServed

/-! Values and served records for a setup, for a set of length keys, and for several sets. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
variable {setup : Setup} {kinds} {rooms : Rooms kinds}

namespace OneSetup
variable (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights)
/-- Nothing is declared beside the places. -/
def claims : Claims (keyedBatches setup.Places) Unit := ⟨fun _ _ => (), fun _ _ => True, fun places requests => some (graded setup places weights safeguard (provider.score weights) requests)⟩
def claimsWithLinks : Claims (keyedTurns setup.Places) Unit := ⟨fun _ _ => (), fun _ _ => True, fun asked requests => asked.map (graded setup · weights safeguard (provider.score weights) requests)⟩
variable (budget : LinkBudget) {modes : Modes (setup.Places × Tag) setup.Weights setup.Safeguard ℕ} (Y : Outer modes) (Opens : Commitment × Commitment → Prop) (hash : Hash)
abbrev TakenBy := Takes Y (fun _ => setup.allows) (fun _ => provider.score weights) (fun _ => setup.IsVerdict weights safeguard) hash
abbrev Formed (setup : Setup) (_ : setup.Places) (member : ClientRequest) : Prop := setup.WellFormed (0 :: member.prompt) member.output
/-- Each well-formed request is proved, and this verifier accepts it with its score and bits if the files allow its score and temperature. -/
def ServedBy (r : Record (keyedBatches setup.Places)) : Prop := ServedAlone Y (Formed setup) (fun _ => scored (provider.score weights)) hash Opens r ∧
  Accepted fileOf (fun places file => some (places, file)) (fun _ => provider.score weights) (TakenBy provider safeguard weights Y hash r.commitment r.published) (Provider.SlotTakenBy Y hash r.commitment r.published) r.handed
def ServedWithLinksBy (r : Record (keyedTurns setup.Places)) : Prop := ServedLinked Y (Formed setup) (fun _ => scored (provider.score weights)) hash Opens budget r ∧
  Accepted fileInTurn batchIn (fun _ => provider.score weights) (TakenBy provider safeguard weights Y hash r.commitment r.published) (Provider.SlotTakenBy Y hash r.commitment r.published) r.handed
def Served := ServedBy provider safeguard weights setup.outer (Provider.Opens safeguard weights hash) hash
def ServedWithLinks := ServedWithLinksBy provider safeguard weights budget setup.outer (Provider.Opens safeguard weights hash) hash
end OneSetup

namespace OneSet
variable (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights)
abbrev gradedAt (places : rooms.Places) := graded (rooms.setup places.1) places.2 (weights.at places.1) (safeguard.at places.1) (provider.score weights places.1)
def batch (asked : Option rooms.Places) (requests : List ClientRequest) : Option Graded := (provider.route safeguard weights asked requests).map (gradedAt provider safeguard weights · requests)
/-- Key and places that prove the batch are declared, and its file names them. -/
def claims : Claims rooms.keyedInterface (Option rooms.Places) := ⟨provider.route safeguard weights, fun ran file => file.1 = ran, batch provider safeguard weights⟩
variable (budget : LinkBudget) {W S : Type} {modes : Modes (rooms.Places × Tag) W S ℕ} (Y : Outer modes) (Opens : Commitment × Commitment → Prop) (hash : Hash)
abbrev TakenBy := Takes Y (fun places => (rooms.setup places.1).allows) (provider.score weights ·.1) (fun places => (rooms.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1)) hash
/-- At the keys that ran, each request is proved that is well formed where it was asked. -/
def AsRunBy : Record (keyedTurns rooms.Places) → Prop :=
  ServedLinked Y (fun places member => (rooms.setup (provider.standsFor places).1).WellFormed (0 :: member.prompt) member.output) (fun places => scored (provider.score weights places.1)) hash Opens budget
/-- Each key that ran stands for the key that was asked, and requests are accepted as for a setup. -/
def ServedBy (r : Record rooms.keyedInterface) : Prop := (AsRunBy provider weights budget Y Opens hash r.asRun ∧ ∀ shown ∈ r.turns, shown.2.1.1.map provider.standsFor = shown.1) ∧
  Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (provider.score weights ·.1.1) (TakenBy provider safeguard weights Y hash r.commitment r.published) (Rooms.SlotTakenBy Y hash r.commitment r.published) r.handed
def Served := ServedBy provider safeguard weights budget rooms.outer (Provider.Opens (setup := rooms.setup 0) safeguard weights hash) hash
end OneSet

section
variable {n} {kinds : Fin n → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (provider : ∀ kit, (sets kit).Provider) (safeguard : ∀ kit, (sets kit).Safeguard) (weights : ∀ kit, (sets kit).Weights)
/-- Each turn has the values of its set. -/
def claimsOfSets (P : Type) : Claims (inTurns (Σ kit, Option (sets kit).Places) P ((Σ kit, Option (sets kit).Places) × (keyedTurns Unit).BatchFile)) (Σ kit, Option (sets kit).Places) :=
  ⟨fun asked requests => ⟨asked.1, (provider _).route (safeguard _) (weights _) asked.2 requests⟩, fun ran file => file.1 = ran, fun asked => OneSet.batch (provider _) (safeguard _) (weights _) asked.2⟩
/-- Each batch at the set and key that ran, by this set's verifier and files. -/
def AcceptedAt {W S : Fin n → Type} {modes : ∀ kit, Modes ((sets kit).Places × Tag) (W kit) (S kit) ℕ} (Y : ∀ kit, Outer (modes kit)) (hash : Hash) (files : Fin n → Commitment × List ProofFiles) {M} :
    List (Handed (inTurns M Unit ((Σ kit, Option (sets kit).Places) × (keyedTurns Unit).BatchFile))) → Prop :=
  Accepted (Z := Σ kit, (sets kit).Places × (keyedBatches Unit).BatchFile) fileInTurn (fun _ file => (batchIn file.1.2 file.2).map (⟨file.1.1, ·⟩)) (fun batch => (provider _).score (weights _) batch.2.1.1)
    (fun batch => OneSet.TakenBy (provider _) (safeguard _) (weights _) (Y _) hash (files batch.1).1 (files batch.1).2 batch.2) fun batch => Rooms.SlotTakenBy (Y _) hash (files batch.1).1 (files batch.1).2 batch.2
end

/-! ## Proofs -/
namespace Carry
theorem texts_eq (score : ClientRequest → Option ℕ) (l : List ClientRequest) : System.texts (l.map fun r => withClass ((score r).getD 0) r) = l.map fun r => ((score r).getD 0 :: r.prompt, r.output) := List.map_map ..
theorem text_at {score : ClientRequest → Option ℕ} {l : List ClientRequest} {i r c} (e : r ∈ l[i]?) (a : c ∈ score r) : (l.map fun r => ((score r).getD 0 :: r.prompt, r.output)).getD i ([], []) = (c :: r.prompt, r.output) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, e, Option.map_some, a]; rfl
/-- What Takes and its kin say of score and bits. -/
abbrev Says (files : PublicFiles) (w : files.Weights) (s : files.Safeguard) (score : ClientRequest → Option ℕ) (r : ClientRequest) (given : SlotOpening) : Prop := ∃ c ∈ score r, ∃ b ∈ given.2, files.IsVerdict w s (c :: r.prompt) r.output b
theorem takesSays {Mode W S} {modes : Modes (Mode × Tag) W S ℕ} {Y : Outer modes} {allows score R h c p batch r client given} (k : Takes Y allows score R h c p batch r client given) : ∃ c ∈ score batch.1 r, ∃ b ∈ given.2, R batch.1 (c :: r.prompt) r.output b :=
  let ⟨_, _, c, a, b, d, e, _⟩ := k.1; ⟨c, a, b, d, e⟩
section
variable {provider : Provider setup} {s : setup.Safeguard} {w : setup.Weights} {budget : LinkBudget}
theorem setupTie {m l i r given} (a : provider.limits.admits m l) (e : r ∈ l[i]?) (k : Says setup w s (provider.score w) r given) :
    let c := graded setup m w s (provider.score w) l; (if c.served r then c.bits i else none) = given.2 := by
  have ok := Final.Proof.classes _ _ _ (fun _ => 0) (fun r => (provider.score w r).getD 0) a
  have lt : i < setup.schedules.slots := (List.getElem?_eq_some_iff.1 e).1.trans_le ((List.length_map _).ge.trans (Keyed.AsRun.Proof.short ok))
  have valid c (u : c ∈ provider.score w r) : setup.ValidOutput w (c :: r.prompt) r.output := by have := List.find?_some u; exact of_decide_eq_true this
  refine graded_ties valid lt (fun c u b v => ?_) k
  have := (Final.Proof.shownRight provider w s _ _ ok i lt).2
  rw [texts_eq, text_at e u] at this; cases (if_pos lt).symm.trans v; exact this (valid c u)
theorem tiesAlone {P T} (k : ∀ b r c g, T b r c g → Says setup w s (provider.score w) r g) : Ties (P := P) ((OneSetup.claims provider s w).publishing P) provider.limits.admits (fun places file => some (places, file)) (fun _ => provider.score w) T :=
  fun _ _ _ a _ _ _ _ _ e _ _ t => ⟨_, rfl, rfl, setupTie a e (k _ _ _ _ t)⟩
theorem tiesLinked [Lifetime] {P T} (k : ∀ b r c g, T b r c g → Says setup w s (provider.score w) r g) : Ties (P := P) ((OneSetup.claimsWithLinks provider s w).publishing P) provider.limitsWithLinks.admits batchIn (fun _ => provider.score w) T := by
  rintro (_ | m) l (_ | f | f) a - _ ⟨⟩ _ _ e _ _ t; exact ⟨_, rfl, rfl, setupTie a e (k _ _ _ _ t)⟩
theorem provedOnce {hash first} {view : ServiceView (keyedBatches setup.Places)} (k : provider.OnceBatches s w hash first view) : ∀ turn ∈ view.batches, Proved setup.outer (OneSetup.Formed setup) (fun _ => scored (provider.score w)) hash view.commitment first turn := by
  intro turn m member slot own a
  obtain ⟨t, e⟩ := List.getElem?_of_mem m; obtain ⟨_, _, -, -, all⟩ := k t _ _ _ e
  have := all member slot own a
  split at this; swap; · rwa [if_neg ‹_›]
  obtain ⟨client, b, c, d, -, check, -, _, -, -, u, -⟩ := this
  exact (if_pos ‹_›).mpr ⟨client, b, _, congrArg (Option.map _) d, (checked check).1, (checked check).2, u⟩
theorem openOnce {hash first view} (k : provider.OnceBatches s w hash first view) (m : first ∈ view.published.head?) :
    Openable fileOf (fun m f => some (m, f)) (OneSetup.TakenBy provider s w setup.outer hash view.commitment view.published) (Provider.SlotTakenBy setup.outer hash view.commitment view.published) view := by
  rintro turn places file l e _ ⟨⟩ all p
  refine ⟨?_, (Bits.Proof.openable k m turn places file l e _ rfl all p).2⟩
  obtain ⟨evidence, reports, parts, -, members⟩ := k turn places file l e
  cases parts _ p
  rintro member ⟨slot, _ | client⟩ a _ ⟨⟩
  have g := members member slot _ a
  split at g; swap; · cases g
  obtain ⟨_, ⟨⟩, c, u, -, check, -, bits, -, right, own, opens, _, named, is⟩ := g
  cases Bits.Proof.oneAt u right is
  obtain ⟨o, v, y⟩ := Outer.takes check own opens fun _ => setup.allows
  obtain ⟨_, v', y'⟩ := Outer.takes check own opens fun _ _ => true
  cases Option.mem_unique v' v
  exact ⟨(o, reports[slot]?), congrArg (Option.map _) v, ⟨first, m, c, u, bits.2, named, right, y⟩, first, m, c, u, bits.2, named, right, y'⟩
theorem openLinked {h u} (k : provider.OnceServedWithLinks budget s w h u) : Openable fileInTurn batchIn (OneSetup.TakenBy provider s w setup.outer h u.commitment u.published) (Provider.SlotTakenBy setup.outer h u.commitment u.published) u :=
  let ⟨_, m, _, within, _, k⟩ := k; Openable.withLinks within (openOnce k m)
theorem linkedOnce {h u hd} (k : provider.OnceServedWithLinks budget s w h u) : ServedLinked setup.outer (OneSetup.Formed setup) (fun _ => scored (provider.score w)) h (Provider.Opens s w h) budget (recorded u hd) :=
  let ⟨x, a, b, c, d, e⟩ := k; ⟨x, a, b, c, d, provedOnce e⟩
theorem carriesAlone : Carries (OneSetup.claims provider s w) provider.limits.admits () openingAt seatOf (provider.OnceServed s w) (OneSetup.Served provider s w) := .of fun h u _ _ _ _ hd k shows items =>
  let ⟨x, a, b, c, d⟩ := k
  ⟨⟨x, a, b, fun y m => ⟨c y m, provedOnce d y m⟩⟩, accepted ((openOnce d a).accepted Openable.seatsAlone shows) items (tiesAlone fun _ _ _ _ => takesSays)⟩
theorem carriesLinked [Lifetime] : Carries (OneSetup.claimsWithLinks provider s w) provider.limitsWithLinks.admits () openingAt seatInTurn (provider.OnceServedWithLinks budget s w) (OneSetup.ServedWithLinks provider s w budget) := .of fun h u _ _ _ _ hd k shows items =>
  ⟨linkedOnce k, accepted ((openLinked k).accepted Openable.seatsInTurn shows) items (tiesLinked fun _ _ _ _ => takesSays)⟩
theorem shown_at (m members slot) : (provider.shownVerdicts s w m members)[slot]? = (graded setup m w s (provider.score w) (members.map (·.1))).bits slot := (range_at ..).trans (by simp only [graded, List.map_map]; rfl)
theorem tellsSetup : Tells (OneSetup.claims provider s w) (aloneReads fun _ _ x => (x.1, x.2.2)) (fun told => servedSlots (some (told.1.map Option.isSome, told.2))) bitsAt (provider.leakWithBits s w) :=
  tellsAlone (I := keyedBatches setup.Places) (told := fun a : List (Option ℕ) × List ℕ => (a.1.map Option.isSome, a.2)) fun m members => ⟨_, rfl, congrArg (·, _) (List.map_map ..), _, rfl, shown_at m members⟩
theorem tellsLinked : Tells (OneSetup.claimsWithLinks provider s w) (inTurnsReads (fun m _ => m.isSome) fun _ _ => id) (servedSlots ·.2) bitsInTurn (provider.leakWithLinks s w) :=
  tellsInTurns (I := keyedTurns setup.Places) (told := Prod.snd) (fun _ _ _ => rfl) fun
    | none, _ => ⟨rfl, _, rfl, fun _ => rfl⟩
    | some m, members => ⟨rfl, _, congrArg (fun l => PMF.pure ((_, some (l, _)), _)) (List.map_map ..), fun slot => congrArg some (shown_at m members slot)⟩
theorem unnamed {I : Interface} {D} {s : Service I} {claims : Claims I D} {admits} (k : ∀ d f, claims.Names d f := by exact fun _ _ => trivial) : FilesAll s (Named claims admits) := fun _ _ _ _ _ _ _ => k ..
end
section
variable {provider : rooms.Provider} {s : rooms.Safeguard} {w : rooms.Weights} {budget : LinkBudget}
variable (provider s w) in
/-- Some tables fit the batch where it is proved. -/
def Provability (asked : Option rooms.Places) (l : List ClientRequest) : Prop := ∀ m ∈ provider.route s w asked l, ∃ C : rooms.Staff, C.troupe.Fits (w, s) m (l.map fun r => withClass ((provider.score w m.1 r).getD 0) r)
theorem fitting [Lifetime] : ∀ m l, provider.limits.admits m l → Provability provider s w m l := by rintro (_ | m) l a _ ⟨⟩; exact ⟨_, (Final.Rooms.Proof.picks provider s w m l a).1⟩
theorem keptFitting [Lifetime] {staff : rooms.Staff} (routine : Rooms.Routine staff s w) : ∀ m l, rooms.tryLimits.admits m l ∧ routine.Keeps m l → Provability staff.asAsked s w m l := by
  rintro (_ | m) l a _ ⟨⟩
  have := Rooms.Proof.fits_adopting routine (w, s); erw [if_pos rfl] at this
  exact ⟨Rooms.Proof.adopting routine, (congrFun₂ this ..).mpr (Rooms.Once.Proof.kept_fits routine _ l a.1 a.2)⟩
theorem roomTie {C : rooms.Staff} {score : ClientRequest → Option ℕ} {m l i r given} (fits : C.troupe.Fits (w, s) m (l.map fun r => withClass ((score r).getD 0) r)) (valid : ∀ c ∈ score r, (rooms.setup m.1).ValidOutput (w.at m.1) (c :: r.prompt) r.output)
    (e : r ∈ l[i]?) (k : Says (rooms.setup m.1) (w.at m.1) (s.at m.1) score r given) : let c := graded (rooms.setup m.1) m.2 (w.at m.1) (s.at m.1) score l; (if c.served r then c.bits i else none) = given.2 := by
  have lt := (List.getElem?_eq_some_iff.1 e).1.trans_le ((List.length_map _).ge.trans (fits.met []).1)
  refine graded_ties valid lt (fun c u b v => ?_) k
  have r := (Final.Rooms.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
  have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) lt
  have e' := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
  erw [Guarded.bare_full (S := C.troupe.S) s] at e'
  dsimp only at shown; rw [texts_eq, text_at e u] at shown
  cases (if_pos lt).symm.trans v
  letI := Lifetime.shortest
  exact Keyed.Rooms.Proof.right C (Eq.mp (congrFun₃ e' _ _ _).symm (shown ((Final.Rooms.Proof.relation_iff C w m.1 m.2 _ _).2 (valid _ u))))
theorem setTie {asked l m i r given} (a : Provability provider s w asked l) (ran : some m = provider.route s w asked l) (e : r ∈ l[i]?) (k : Says (rooms.setup m.1) (w.at m.1) (s.at m.1) (provider.score w m.1) r given) :
    ∃ c ∈ (OneSet.claims provider s w).revealed asked l i r, c.score = provider.score w m.1 r ∧ c.bits = given.2 :=
  let ⟨_, fits⟩ := a m ran.symm; ⟨_, congrArg (Option.map _) (congrArg (Option.map _) ran.symm), rfl, roomTie fits (fun c u => by have := List.find?_some u; exact of_decide_eq_true this) e k⟩
theorem tiesRooms {P T} (k : ∀ b r c g, T b r c g → Says (rooms.setup b.1.1) (w.at b.1.1) (s.at b.1.1) (provider.score w b.1.1) r g) :
    Ties (P := P) ((OneSet.claims provider s w).publishing P) (Provability provider s w) (fun _ file => batchIn file.1 file.2) (provider.score w ·.1.1) T := by
  rintro m l ⟨_ | y, _ | f | f⟩ a ran _ ⟨⟩ _ _ e _ _ t; exact setTie a ran e (k _ _ _ _ t)
theorem asRunBy {W S} {modes : Modes (rooms.Places × Tag) W S ℕ} {Y : Outer modes} {h Opens u hd} (k : provider.AsRunBy budget s w h Y Opens u) : OneSet.AsRunBy provider w budget Y Opens h (recorded u hd) :=
  let ⟨x, a, b, c, d, e⟩ := k; ⟨x, a, b, c, d, proved e⟩
theorem openRooms {W S} {modes : Modes (rooms.Places × Tag) W S ℕ} {Y : Outer modes} {h Opens u} (k : provider.AsRunBy budget s w h Y Opens u) :
    Openable fileInTurn batchIn (OneSet.TakenBy provider s w Y h u.commitment u.published) (Rooms.SlotTakenBy Y h u.commitment u.published) u :=
  let ⟨_, m, _, within, _, k⟩ := k; Openable.withLinks within (openable k m _ fun _ _ _ u _ _ => Bits.Proof.oneIn u)
theorem carriesRooms : Carries (OneSet.claims provider s w) (Provability provider s w) () openingAt seatInTurn (provider.OnceServed budget s w) (OneSet.Served provider s w budget) := .of fun h u _ _ _ _ hd k shows items =>
  ⟨⟨asRunBy k.1, k.2⟩, accepted ((Openable.asRun (openRooms k.1)).accepted Openable.seatsInTurn shows) items (tiesRooms fun _ _ _ _ => takesSays)⟩
theorem leakRooms (m members) : let l := members.map (·.1); let b : VerifiableInference.Batch _ := ⟨m, members⟩; let c := OneSet.batch provider s w m l; (provider.route s w m l).isSome = c.isSome ∧
    ∃ y, provider.leak s w b = .pure ((provider.route s w m l, b.corrupted.map fun r => c.bind (·.score r), c.map fun c => (b.corrupted.map c.served, Provider.numbers b)), y) ∧ ∀ slot, bitsInTurn y slot = c.map (·.bits slot) := by
  obtain _ | m := m; · exact ⟨rfl, _, rfl, fun _ => rfl⟩
  exact ⟨rfl, _, congrArg (fun l => PMF.pure ((_, _, some (l, _)), _)) (List.map_map ..), fun slot => congrArg some ((range_at ..).trans (by simp only [graded, List.map_map]; rfl))⟩
theorem tellsRooms : Tells (OneSet.claims provider s w) (inTurnsReads (fun _ d => d.isSome) fun _ => Prod.mk) (servedSlots ·.2.2) bitsInTurn (provider.leak s w) := tellsInTurns (told := fun a : _ × _ × _ => a.2.2) (fun _ _ _ => rfl) leakRooms
end
section
variable {n} {kinds : Fin n → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} {provider : ∀ kit, (sets kit).Provider} {s : ∀ kit, (sets kit).Safeguard} {w : ∀ kit, (sets kit).Weights} {P : Type}
theorem tiesSets {T} (k : ∀ (b : Σ kit, (sets kit).Places × (keyedBatches Unit).BatchFile) r c g, T b r c g → Says ((sets _).setup b.2.1.1) ((w _).at b.2.1.1) ((s _).at b.2.1.1) ((provider _).score (w _) b.2.1.1) r g) :
    Ties (claimsOfSets provider s w P) (fun m => Provability (provider _) (s _) (w _) m.2) (fun _ file => (batchIn file.1.2 file.2).map (⟨file.1.1, ·⟩)) (fun b => (provider _).score (w _) b.2.1.1) T := by
  rintro ⟨i, m⟩ l ⟨⟨j, _ | y⟩, _ | f | f⟩ a ran _ ⟨⟩ _ _ e _ _ t
  obtain ⟨rfl, ran⟩ := Sigma.mk.inj ran; exact setTie a (eq_of_heq ran) e (k _ _ _ _ t)
theorem acceptedAt {W S : Fin n → Type} {modes : ∀ kit, Modes ((sets kit).Places × Tag) (W kit) (S kit) ℕ} {Y : ∀ kit, Outer (modes kit)} {budget : Fin n → LinkBudget} {Opens : Fin n → Commitment × Commitment → Prop} {files : Fin n → Commitment × List ProofFiles} {h view hd} {below : ServiceView (inTurns (Σ kit, Option (sets kit).Places) P ((Σ kit, Option (sets kit).Places) × (keyedTurns Unit).BatchFile))}
    (k : ∀ kit, (provider kit).AsRunBy (budget kit) (s kit) (w kit) h (Y kit) (Opens kit) (ServiceView.only (I := keyedTurns Unit) (KL.asRun { below with published := files }) kit)) (shows : Bits.Shows () openingAt seatInTurn below view)
    (items : Items (claimsOfSets provider s w P) (fun m => Provability (provider _) (s _) (w _) m.2) view hd) : AcceptedAt provider s w Y h files hd :=
  accepted (Openable.accepted Openable.seatsInTurn (Openable.asRun (v := { below with published := files }) (Openable.all (v := KL.asRun { below with published := files }) fun kit => openRooms (k kit)) :) shows) items (tiesSets fun _ _ _ _ => takesSays)
theorem tellsSets : Tells (claimsOfSets provider s w P) (inTurnsReads (fun _ d => d.2.isSome) fun _ => Prod.mk) (servedSlots ·.2.2) bitsInTurn
    fun batch => ((provider batch.mode.1).leak (s _) (w _) ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2) :=
  tellsInTurns (claims := claimsOfSets provider s w P) (told := fun a : _ × _ × _ => a.2.2) (fun _ _ _ => rfl) fun m members => let ⟨a, y, e, b⟩ := leakRooms (provider := provider m.1) m.2 members; ⟨a, y, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), b⟩
end
theorem routes {I : Interface} {s : Service I} {route} {claims : Claims (naming I) I.Mode} {admits} (k : ∀ m l f, f.1 = route m l → claims.Names (claims.declared m l) f := by exact fun _ _ _ => id) :
    FilesAll (routed route s) (Named claims admits) := (FilesAll.routed route).mono fun m l f e _ => k m l f e
end Carry
end TwoParty
