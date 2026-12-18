-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Services.Rings

/-! Further seals and ties, at the start and at any turn; and setups beside common roots. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Final.Ring (Rules rowsHeld)
open Final.Ring.Again (laterInterface laterAsRun routeLater)
open _root_.TwoParty.Ring (Ran keyPrice)
namespace Again
variable {J : Final.Ring} (G : J.Again) (x : J.circle.Secrets) (hash : Hash)
def claims : Claims G.interface (Ran J) := Ring.claimsOn x _
/-- As under roots: one commitment for each seal. -/
def Served (r : Record G.interface) : Prop := Ring.Served x hash { r with published := (r.published.1.1, r.published.2) }
omit G
/-- A further tie reveals nothing but that it happens. -/
def claimsLater : Claims (laterInterface J) (laterAsRun J).Mode := ⟨routeLater x, fun ran file => file.1 = ran, fun asked requests => asked.getLeft?.bind ((Ring.claims x).batch · requests)⟩
/-- Without the further ties all is served and accepted as under roots. -/
def ServedLater (r : Record (laterInterface J)) : Prop := let files := r.published.1.1
  (Ring.ServedUnder x hash ⟨r.commitment, r.published.1, r.asRun.turns.filterMap fun y => y.1.getLeft?.map (·, y.2), []⟩ r.published.2 ∧
    ∀ shown ∈ r.turns, shown.2.1.1.map (fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) id = shown.1) ∧
  Accepted (Z := Σ i, (J.site i).rooms.Places × (keyedBatches Unit).BatchFile) fileInTurn (fun _ file => file.1.getLeft?.bind fun ran => (batchIn ran.2 file.2).map (⟨ran.1, ·⟩)) (fun batch => (J.site _).provider.score (x.own _).1 batch.2.1.1)
    (fun batch => OneSet.TakenBy (J.site _).provider (x.own _).2 (x.own _).1 (J.site _).rooms.outer hash (files batch.1).1 (files batch.1).2 batch.2) (fun batch => Rooms.SlotTakenBy (J.site _).rooms.outer hash (files batch.1).1 (files batch.1).2 batch.2) r.handed
end Again
namespace Setups
variable {N : Type} {J : Final.Joint} (x : J.Holding)
/-- Each turn has the values of its setup. -/
def claims : Claims J.onceInterface Unit := ⟨fun _ _ => (), fun _ _ => True, fun mode => (OneSetup.claimsWithLinks (x.staff mode.1) (x.own _).2 (x.own _).1).batch mode.2⟩
/-- Each setup serves on its own files, each bond passes, and the setup's verifier accepts requests as for a setup. -/
def Served (hash : Hash) (r : Record J.onceInterface) : Prop := let files := r.published.1.1
  ((∀ i, ServedLinked (J.setup i).outer (OneSetup.Formed _) (fun _ => scored ((x.staff i).score (x.own i).1)) hash (Provider.Opens (x.own i).2 (x.own i).1 hash) (J.budget i)
    (Record.only (I := keyedTurns Unit) (M := fun i => Option (J.setup i).Places) ⟨r.commitment, files, r.turns, []⟩ i)) ∧ J.BondsPassOnce hash r.published) ∧
  Accepted (Z := Σ i, (J.setup i).Places × (keyedBatches Unit).BatchFile) fileInTurn (fun mode file => (batchIn mode.2 file).map (⟨mode.1, ·⟩)) (fun batch => (x.staff batch.1).score (x.own _).1)
    (fun batch => OneSetup.TakenBy (x.staff _) (x.own _).2 (x.own _).1 (J.setup _).outer hash (files batch.1).1 (files batch.1).2 batch.2) (fun batch => Provider.SlotTakenBy (J.setup _).outer hash (files batch.1).1 (files batch.1).2 batch.2) r.handed
/-- Completeness and zero knowledge for this holding, and for drawn ones with its values. -/
def ServesBy [Lifetime] (simulator : BitsSimulator J.onceInterface N Unit) : Prop := let error := Lifetime.square / 2 ^ 168
  Serves x.onceService.handsBitsInTurns J.limits (claims x) (Served x) simulator (error + Lifetime.turns / 2 ^ 166) ∧
  ∀ count (drawn : Fin (count + 1) → J.Holding) keys, (∀ c, claims (drawn c) = claims x) →
    Serves (Final.Joint.onceDrawnBy drawn keys).handsBitsInTurns J.limits (claims x) (fun hash r => ∃ c, Served (drawn c) hash r) simulator (error + keyPrice keys + Lifetime.turns / 2 ^ 166)
end Setups

/-! ## Proofs -/
namespace Carry
section
variable {J : Final.Ring} (G : J.Again) (x : J.circle.Secrets) [Lifetime]
theorem carriesAgain : Carries (Again.claims G x) J.circle.limits.admits () openingAt seatInTurn (G.Served x) (Again.Served G x) := Carries.mono (I := G.interface) (admits := RingFits x) (.of fun h u _ _ _ _ hd k shows items =>
  ⟨⟨servedUnder k.1, k.2⟩, acceptedAt (P := G.interface.Published) k.1.1.1 shows items⟩) (ringFits x)
omit [Lifetime] in
theorem tellsAgain : Tells (Again.claims G x) (ringReads J) (servedSlots ·.2.2) bitsInTurn (Circle.leak x) := tellsRing x
omit [Lifetime] in
theorem againFiles {tagged admits} : FilesAll (G.across x tagged) (Named (Again.claims G x) admits) := routes (I := G.interfaceAsRun)
omit G
omit [Lifetime] in
theorem laterFiles {tagged admits} : FilesAll (Final.Ring.Again.overLater x tagged) (Named (Again.claimsLater x) admits) := routes (I := laterAsRun J)
theorem carriesLater : Carries (Again.claimsLater x) (J.circle.limits.retied _).admits () openingAt seatInTurn (Final.Ring.Again.ServedLater x) (Again.ServedLater x) := .of fun h u b p q r hd k shows items => by
  refine ⟨⟨servedUnder k.1, k.2⟩, accepted ?_ items ?_⟩
  · rintro t m ⟨y | y, f⟩ l e z c; swap; · cases c
    let v := KL.asRun (I := (laterAsRun J).withBits SlotOpening) ⟨u.commitment, u.published, b, p, q, r⟩
    obtain ⟨j, a, d⟩ := passedAt (view := v) (v := ServiceView.untied (I := J.onceInterfaceAsRun.withBits SlotOpening) v) _ (·.1.isLeft) (fun | (.inl _, _), _ | (.inr _, _), _ => rfl) rfl
      (t := t) (y := (.inl y, f, l)) (List.getElem?_map.trans (congrArg _ (List.getElem?_map.trans (congrArg _ e)))) rfl
    exact (Openable.accepted (P := J.onceInterfaceAsRun.Published) (below := (KL.asRun u).untied) Openable.seatsInTurn (Openable.all (v := ServiceView.without (I := (keyedTurns Unit).all fun i => Option (J.site i).rooms.Places) { (KL.asRun u).untied with published := u.published.1 }) fun i => openRooms (k.1.1.1 i) :)
      (Bits.Shows.untied (I := J.onceInterfaceAsRun) (Bits.Shows.asRun (I := laterAsRun J) shows)) j _ _ _ a z c).imp_right fun w slot o n => w slot o (List.mem_filterMap.2 ⟨_, n, congrArg (Option.map _) d⟩)
  · rintro (m | m) l ⟨y | y, f⟩ a ran z c; rotate_left; iterate 2 cases ran
    · cases c
    exact fun i r e client g t => tiesSets (provider := fun i => (J.site i).provider) (s := fun i => (x.own i).2) (w := fun i => (x.own i).1) (P := Unit) (fun _ _ _ _ => id) m l (y, f) (ringFits x m l a) (Sum.inl.inj ran) z c i r e client g (takesSays t)
variable (J) in
abbrev laterReads : Reads (laterAsRun J).Mode (laterAsRun J).Mode ((laterAsRun J).Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (Option ℕ)) := inTurnsReads (fun _ d => d.elim (·.2.isSome) fun _ => false) fun _ => Prod.mk
omit [Lifetime] in
theorem tellsLater : Tells (Again.claimsLater x) (laterReads J) (servedSlots ·.2.2) bitsInTurn (Final.Ring.Again.leakLater x) :=
  tellsInTurns (claims := Again.claimsLater x) (told := fun a : _ × _ × _ => a.2.2) (fun _ _ _ => rfl) fun
    | .inl m, members => let ⟨a, y, e, b⟩ := leakRooms (provider := (J.site m.1).provider) (s := (x.own _).2) (w := (x.own _).1) m.2 members
      ⟨a, y, (congrArg (PMF.map _) ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))).trans (PMF.pure_map ..), b⟩
    | .inr _, _ => ⟨rfl, _, rfl, fun _ => rfl⟩
end
variable {N : Type} {J : Final.Joint} (x : J.Holding)
variable (J) in
abbrev setupsReads : Reads J.interface.Mode Unit (List (Option ℕ) × Option (List Bool × List ℕ)) (Option (Option ℕ)) := inTurnsReads (fun m _ => m.2.isSome) fun _ _ => id
theorem tellsSetups : Tells (Setups.claims x) (setupsReads J) (servedSlots ·.2) bitsInTurn x.leak := fun m => tellsLinked (provider := x.staff m.1) (s := (x.own _).2) (w := (x.own _).1) m.2
theorem sameLeak {y : J.Holding} (e : Setups.claims y = Setups.claims x) : y.leak = x.leak := funext fun ⟨m, l⟩ => by
  obtain ⟨a, u, v, -⟩ := tellsSetups y m l; obtain ⟨b, u', v', -⟩ := tellsSetups x m l
  rw [e] at u v; have c s := (v s).trans (v' s).symm
  obtain rfl : a = b := by
    cases a <;> cases b; exacts [rfl, (nomatch c 0), (nomatch c 0), congrArg some (List.ext_getElem? fun s => Option.some.inj (c s))]
  exact u.trans u'.symm
variable [Lifetime]
theorem carriesSetups : Carries (Setups.claims x) J.limits.admits () openingAt seatInTurn x.OnceServed (Setups.Served x) := .of fun h u _ _ _ _ hd k shows items => by
  refine ⟨⟨fun i => linkedOnce (k.1 i), k.2⟩, accepted (Openable.accepted Openable.seatsInTurn (Openable.all (v := ServiceView.without (I := (keyedTurns Unit).all fun i => Option (J.setup i).Places) { u with published := u.published.1 }) fun i => openLinked (k.1 i) :) shows) items ?_⟩
  rintro ⟨i, _ | m⟩ l (_ | f | f) a - _ ⟨⟩ _ _ e _ _ t; exact ⟨_, rfl, rfl, setupTie (provider := x.staff i) a e (takesSays t)⟩
theorem carriesDrawn {n} {drawn : Fin n → J.Holding} (same : ∀ c, Setups.claims (drawn c) = Setups.claims x) :
    Carries (Setups.claims x) J.limits.admits () openingAt seatInTurn (fun h v => ∃ c, (drawn c).OnceServed h v) fun h r => ∃ c, Setups.Served (drawn c) h r :=
  fun h u v hd ⟨c, k⟩ shows items => ⟨c, carriesSetups _ h u v hd k shows (same c ▸ items)⟩
theorem setupsServe {formed standIn} (k : x.ServesWithBitsBy formed standIn) : Setups.ServesBy x (bitsSimulator (I := J.onceInterface) (setupsReads J) (servedSlots ·.2) (standIn.bitsSimulator formed) Lifetime.turns N) :=
  ⟨serves k.1 (tellsSetups x) (carriesSetups x) (FilesAll.files unnamed), fun n d keys same => serves (k.2 n d keys fun c => sameLeak x (same c)) (tellsSetups x) (carriesDrawn x same) (FilesAll.files unnamed)⟩
end Carry
open TwoParty.Carry

/-! ## The statements -/
namespace Again
variable (N : Type) {J : Final.Ring} {G : J.Again} (formed : J.FormedOnce) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn ∧ G.Tied (rowsHeld standIn)) [Lifetime]
include formed quiet stands
/-- **Further seals and ties at the start.** -/
theorem serves (room : G.HasRoom) : ∃ simulator : BitsSimulator G.interface N (Ran J), ∀ other (x : (J.runBy other).circle.Secrets),
    let Serves (service : Service G.interface) error := Serves service.handsBitsInTurns J.circle.limits (claims (G.runBy other) x :) (Served (G.runBy other) x :) simulator (error + Lifetime.turns / 2 ^ 166)
    (∀ rules : Rules x, G.Tied rules.held → Serves ((G.runBy other).service rules) G.error) ∧
    ∀ count (rules : Fin (count + 1) → Rules x) keys, (∀ c, G.Tied (rules c).held) → Serves ((G.runBy other).drawnBy rules keys :) (G.error + keyPrice keys) :=
  ⟨bitsSimulator (I := G.interface) (ringReads J) (servedSlots ·.2.2) (G.opens formed standIn).simulator Lifetime.turns N, fun o x => have k := Final.Ring.Again.servesWithBits (x := x) formed quiet stands room
    ⟨fun r t => Carry.serves (k.1 r t) (tellsAgain (G.runBy o) x :) (carriesAgain (G.runBy o) x :) ((againFiles (G.runBy o) x).files.underRule _),
      fun n r keys t => Carry.serves (k.2 n r keys t) (tellsAgain (G.runBy o) x :) (carriesAgain (G.runBy o) x :) (.keyed (fun _ => (againFiles (G.runBy o) x).files) keys)⟩⟩
theorem lookAlike (room : G.HasRoom) {other other'} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets} (rules : Rules x) (rules' : Rules x') (tied : G.Tied rules.held ∧ G.Tied rules'.held) :
    let error := G.error + Lifetime.turns / 2 ^ 166
    Alike (I := G.interface) (Service.handsBitsInTurns ((G.runBy other).service rules)) (Service.handsBitsInTurns ((G.runBy other').service rules')) J.circle.limits (claims (G.runBy other) x :) (claims (G.runBy other') x' :) N (error + error) :=
  let ⟨_, k⟩ := serves N formed quiet stands room; Hides.lookAlike ((k _ x).1 rules tied.1).2 ((k _ x').1 rules' tied.2).2
theorem servesWithHeldWork (room : G.HasRoom) (W : Type) : ∃ simulator : ℕ → BitsSimulator (Withheld.holding G.interface W) N (Option (Ran J)), ∀ other (x : (J.runBy other).circle.Secrets) count (rules : Fin (count + 1) → Rules x),
    (∀ c, G.Tied (rules c).held) → ServesWithHeldWork (I := G.interface) (Served (G.runBy other) x :) () openingAt seatInTurn J.circle.limits (claims (G.runBy other) x :) simulator (fun c => (G.runBy other).unruled (rules c)) G.error :=
  (heldByOne (I := G.interface) N W (ringReads J) (G.opens formed standIn) J.circle.limits).imp fun _ k o x _ r t =>
    k (Final.Ring.Again.withheldWithBits formed quiet stands room r t) (by exact tellsAgain (G.runBy o) x) (by exact carriesAgain (G.runBy o) x) fun _ => by exact againFiles (G.runBy o) x
/-- **Further ties at any turn.** -/
theorem servesLater (room : G.RoomLater) : ∃ simulator : BitsSimulator (laterInterface J) N (laterAsRun J).Mode, ∀ other (x : (J.runBy other).circle.Secrets),
    let Serves (service : Service (laterInterface J)) error := Serves service.handsBitsInTurns (J.circle.limits.retied _) (claimsLater x :) (ServedLater x :) simulator (error + Lifetime.turns / 2 ^ 166)
    (∀ rules : Rules x, G.Tied rules.held → Serves (((G.runBy other).unruledLater rules).underRule endRule) G.errorLater) ∧
    ∀ count (rules : Fin (count + 1) → Rules x) keys, (∀ c, G.Tied (rules c).held) → Serves ((G.runBy other).drawnLater rules keys :) (G.errorLater + keyPrice keys) :=
  ⟨bitsSimulator (I := laterInterface J) (laterReads J) (servedSlots ·.2.2) (G.opensLater formed standIn).simulator Lifetime.turns N, fun o x => have k := Final.Ring.Again.servesLaterWithBits (x := x) formed quiet stands room
    ⟨fun r t => Carry.serves (k.1 r t) (tellsLater x :) (carriesLater x :) ((laterFiles x).files.underRule _), fun n r keys t => Carry.serves (k.2 n r keys t) (tellsLater x :) (carriesLater x :) (.keyed (fun _ => (laterFiles x).files) keys)⟩⟩
end Again
namespace Setups
variable (N : Type) [Lifetime]
/-- **Setups under common roots**, with rules of one's own, fixed or drawn, and with held work. -/
theorem serveUnderRoots {J : Final.Joint} (formed : J.FormedOnce) (renews : J.Renews) (room : J.HasRoom) (standIn : J.Holding) : (∃ simulator : BitsSimulator J.onceInterface N Unit, ∀ x : J.Holding, ServesBy x simulator) ∧
    ∀ W : Type, ∃ simulator : ℕ → BitsSimulator (Withheld.holding J.onceInterface W) N (Option Unit), ∀ (x : J.Holding) count (drawn : Fin (count + 1) → J.Holding), (∀ c, claims (drawn c) = claims x) →
      ServesWithHeldWork (fun hash r => ∃ c, Served (drawn c) hash r) () openingAt seatInTurn J.limits (claims x) simulator (fun c => (drawn c).onceUnruled) (Lifetime.square / 2 ^ 168) :=
  ⟨⟨_, fun x => setupsServe x (servesUnderRootsWithBits formed renews room standIn x)⟩, fun _ => ⟨_, fun x _ d same =>
    servesWithHeldWork (most := Lifetime.turns) (tellsSetups x) (withheldUnderRootsWithBits formed renews room standIn x d fun c => sameLeak x (same c)) (carriesDrawn x same) fun _ => unnamed⟩⟩
/-- **Behind the programs' yeses.** -/
theorem serveBesideRoots {last} (setup : Fin (last + 1) → Setup) (formed : (∀ i, (setup i).FormedOnce) ∧ ∀ i j, PublicFiles.OneIndex (setup i) (setup j)) (plans : _ → Scrolls) (report : _ → Klp.Report)
    (runs : ∀ i, (report i).yes ∧ ∃ pin texts statement tokens veil, (setup i).Read pin texts statement tokens ∧
      Klp.checks (setup i).certificates (setup i).oneTimeNames (setup i).batchNames (plans i) veil statement tokens pin texts = some (report i))
    (twins : Twins (last + 1)) {rooms} (yes : twins.Checked setup plans rooms) (some : yes.Level ∨ ∀ i, Nonempty (setup i).Weights) (budget : _ → LinkBudget)
    (within : ∀ i, (budget i).links ≤ min (report i).links (2 ^ 15) ∧ (budget i).batches ≤ min (report i).serves (yes.served i)) :
    ∃ provider tie same, ((∀ i, (provider i).plans = plans i) ∧ ∀ e, (tie e).root = twins.root e ∧ (tie e).plans = twins.plans e) ∧
    let J : Final.Joint := ⟨_, twins.roots, twins.count, setup, provider, budget, twins.memberOf, twins.rootOf, fun _ => false, tie, twins.maker, twins.makes, same⟩
    (yes.Level → Nonempty J.Holding ∧ ∀ (weights : (setup 0).Weights) (safeguard : ∀ i, (setup i).Safeguard), ∃ x : J.Holding, ∀ i, (x.own i).1.1 = weights.1 ∧ (x.own i).2 = safeguard i) ∧
    (Nonempty J.Holding → ∃ simulator : BitsSimulator J.onceInterface N Unit, ∀ x : J.Holding, ServesBy x simulator) :=
  let ⟨a, b, c, d, e, k⟩ := setupsServeBesideRootsWithBits setup formed plans report runs twins yes some budget within
  ⟨a, b, c, d, e, fun ⟨y⟩ => ⟨_, fun x => setupsServe x (k y x)⟩⟩
end Setups
end TwoParty
