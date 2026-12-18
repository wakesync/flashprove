-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsCompiled
import KL.FinalBitsLater
import KL.FinalBitsListed
import KL.FinalBitsMore
import KL.FinalBitsOneTable
import KL.FinalBitsReturns
import Proofs.Services.Routed

/-! Several sets of length keys on one commitment to the weights. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
section
variable {n} {kinds : Fin n → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (provider : ∀ kit, (sets kit).Provider) (safeguard : ∀ kit, (sets kit).Safeguard) (weights : ∀ kit, (sets kit).Weights)
/-- As AcceptedAt, at any score, if the files take the request's temperature. -/
def AcceptedAtAnyScore (hash : Hash) (files : Fin n → Commitment × List ProofFiles) {M} (handed : List (Handed (inTurns M Unit ((Σ kit, Option (sets kit).Places) × (keyedTurns Unit).BatchFile)))) : Prop :=
  AcceptedAt provider safeguard weights (fun kit => (sets kit).outer) hash files handed ∧ ∀ x ∈ handed, x.2.1.isLeft → ∀ batch ∈ batchIn x.1.2.1.1.2 x.1.2.1.2, ∀ member ∈ x.1.2.2, ∀ own ∈ fileInTurn member.2,
    ∃ given ∈ x.2.2, (provider _).AcceptedBy (safeguard _) (weights _) hash (files x.1.2.1.1.1).1 (files x.1.2.1.1.1).2 batch member.1 own.2 given
end
namespace Sets
open Beside
variable {J : Beside} (x : J.Secrets)
/-- Set, key and places that prove the batch are declared. -/
def claimsOn (P : Type) := claimsOfSets (fun kit => (J.site kit).provider) (fun kit => (x kit).2) (fun kit => (x kit).1) P
abbrev claims : Claims J.keyedInterface J.interface.Mode := claimsOn x _
abbrev sealedClaims : Claims (J.keyedInterface.also J.Seal) J.interface.Mode := claimsOn x _
abbrev begunClaims : Claims J.keyedInterfaceBegun (Option J.interface.Mode) := (claims x).coming _ _
/-- Each set serves as alone, under one commitment for each master, and its verifier accepts. -/
def ServedBy {W S : _ → Type} {modes : ∀ kit, Modes ((J.sets kit).Places × Tag) (W kit) (S kit) ℕ} (Y : ∀ kit, Outer (modes kit)) (Opens : Fin (J.last + 1) → Commitment × Commitment → Prop) (hash : Hash) (r : Record J.keyedInterface) : Prop :=
  (((∀ kit, OneSet.AsRunBy (J.site kit).provider (x kit).1 (J.site kit).budget (Y kit) (Opens kit) hash (Record.only (I := keyedTurns Unit) r.asRun kit)) ∧ OneId r.published) ∧
    ∀ shown ∈ r.turns, ⟨shown.2.1.1.1, (J.member _).standsFor shown.2.1.1.2⟩ = shown.1) ∧
  TwoParty.AcceptedAt (fun kit => (J.site kit).provider) (fun kit => (x kit).2) (fun kit => (x kit).1) Y hash r.published r.handed
def Served (hash : Hash) := ServedBy x (fun kit => (J.sets kit).outer) (fun kit => Provider.Opens (setup := (J.sets kit).setup 0) (x kit).2 (x kit).1 hash) hash
/-- The same under the bytes that are published. -/
def ServedSealed (sealer : RandomizedOracleAlgorithm J.Seal) : Hash → Record (J.keyedInterface.also J.Seal) → Prop := TwoParty.UnderTheSeal (sealer.underRule endRule) fun bytes hash =>
  ServedBy x (fun kit => (J.sets kit).outerUnder (bytes.1 kit)) (fun kit => ((J.sets kit).sealed (bytes.1 kit) 0).Opens (x kit).2 (x kit).1 hash) hash
/-- The same on some first files of all sets, among them those that were shown. -/
def ServedBegun : Hash → Record J.keyedInterfaceBegun → Prop := ServedAsTheyCome (I := J.keyedInterface) (Served x) fun published _ kit => published kit
abbrev price [Lifetime] {I : Interface} (keys : Option (KeyPlan I.Call)) : ℝ≥0∞ := if keys.isSome then Lifetime.square / 2 ^ 195 else 0
end Sets

/-! ## Proofs -/
namespace Carry
open Beside
variable {J : Beside} (x : J.Secrets)
abbrev FittingIn (m : J.interface.Mode) := Provability (J.site m.1).provider (x _).2 (x _).1 m.2
theorem fittingIn [Lifetime] (m l) (a : J.limits.admits m l) : FittingIn x m l := fitting _ _ a
theorem keptIn [Lifetime] (asked : J.WhereAsked) (routines : Routines x) (m l) (a : J.tryLimits.admits m l ∧ routines.Keeps m l) : FittingIn x m l :=
  (congrArg (Provability · _ _ m.2 l) (asked m.1)).mpr (keptFitting (routines m.1) _ _ a)
theorem carriesSets : Carries (Sets.claims x) (FittingIn x) () openingAt seatInTurn (OnceServed x) (Sets.Served x) := .of fun h u _ _ _ _ _ k shows items =>
  ⟨⟨⟨fun kit => asRunBy (k.1.1 kit), k.1.2⟩, k.2⟩, acceptedAt k.1.1 shows items⟩
theorem servedSealed {bytes h u hd} (k : OnceServedUnder x bytes h u) (a : TwoParty.AcceptedAt (fun kit => (J.site kit).provider) (fun kit => (x kit).2) (fun kit => (x kit).1) (fun kit => (J.sets kit).outerUnder (bytes.1 kit)) h u.published hd) :
    Sets.ServedBy x (fun kit => (J.sets kit).outerUnder (bytes.1 kit)) (fun kit => ((J.sets kit).sealed (bytes.1 kit) 0).Opens (x kit).2 (x kit).1 h) h (recorded u hd) := ⟨⟨⟨fun kit => asRunBy (k.1.1 kit), k.1.2⟩, k.2⟩, a⟩
attribute [local irreducible] Sets.ServedBy in
theorem carriesSealedSets (sealer : RandomizedOracleAlgorithm J.Seal) : Carries (Sets.sealedClaims x) (FittingIn x) () openingAt seatInTurn (Final.UnderTheSeal (I := J.keyedInterface) (sealer.underRule endRule) (OnceServedUnder x)) (Sets.ServedSealed x sealer) :=
  .of fun h u _ _ _ _ hd k shows items => by
    have a := acceptedAt (files := u.published.1) k.2.1.1 shows items
    exact And.intro k.1 (servedSealed x (hd := hd) k.2 a)
abbrev setReads (J : Beside) := inTurnsReads (M := J.interface.Mode) (fun _ (d : J.interface.Mode) => d.2.isSome) fun _ => Prod.mk
theorem tellsOn (P) : Tells (Sets.claimsOn x P) (setReads J) (servedSlots ·.2.2) bitsInTurn (leak x) := tellsSets
theorem namedOn {P s admits} : FilesAll (routed (I := inTurns J.interface.Mode P (keyedTurns Unit).BatchFile) (route x) s) (Named (Sets.claimsOn x P) admits) := routes
theorem namedBegun (r : Routines x) {admits} : FilesAll r.onceUnruledBegun (Named (Sets.begunClaims x) admits) :=
  (FilesAll.begun (I := keyedFace)).mono fun | .inl _, _, _, u, _, g, e => let ⟨_, rfl, v⟩ := u g e; ⟨_, rfl, v⟩ | .inr _, _, _, u, _, g, e => nomatch u g e
theorem testsIn [Lifetime] (r : Routines x) (even : ∀ kit, (r kit).Even) {I : Interface} {s : Service { I with Mode := J.interface.Mode }} : Tries s (inFull _ r.test) J.tryLimits.admits r.Keeps :=
  inFull_tries fun h m l a => Rooms.Once.Proof.tests (r m.1) (even _) h _ l a
theorem anyScore {n} {kinds : Fin n → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} {provider : ∀ kit, (sets kit).Provider} {s w h files M hd} (all : ∀ kit room, ((sets kit).setup room).ListsAll)
    (k : AcceptedAt provider s w (fun kit => (sets kit).outer) h files (M := M) hd) : AcceptedAtAnyScore provider s w h files hd := by
  refine ⟨k, ?_⟩
  rintro ⟨y, c | c, o⟩ m ⟨⟩ b e member a own d
  obtain ⟨given, u, v, -⟩ := k _ m ⟨_, b⟩ (congrArg (Option.map _) e) member a own d
  exact ⟨given, u, fun cool => v.1.accepts (Bits.Proof.allowed (all _ _) cool)⟩
theorem shownIn {kinds} {rooms : Rooms kinds} (p : rooms.Provider) (s w m members slot) : bitsInTurn (p.verdictsIn s w ⟨some m, members⟩) slot = some ((OneSet.claims p s w).bits (some m) (members.map (·.1)) slot) :=
  congrArg some ((range_at ..).trans (by simp only [Claims.bits, OneSet.claims, OneSet.batch, Rooms.Provider.route, Option.map_some, Option.bind_some, graded, List.map_map]; rfl))
theorem laterIn [Lifetime] {others : J.Others} (x : J.Secrets) {P N S s ε} :
    let provider (batch : VerifiableInference.Batch J.interface.Mode) := ((J.runBy others).site batch.mode.1).provider; let there (batch : VerifiableInference.Batch J.interface.Mode) : VerifiableInference.Batch _ := ⟨batch.mode.2, batch.members⟩
    ZeroKnowledgeLaterWithBits (I := inTurns J.interface.Mode P (J.interface.Mode × (keyedTurns Unit).BatchFile)) (N := J.interface.Mode) S s (fun batch => ⟨_, (provider batch).picked (x _).2 (x _).1 (there batch)⟩)
      (fun batch => bitsInTurn ((provider batch).verdictsIn (x _).2 (x _).1 (there batch))) (fun batch => (provider batch).scoreIn (x _).2 (x _).1 (there batch)) Option.isSome J.limits ε →
    HidesLaterBy s J.limits (Sets.claimsOn (J := J.runBy others) x P :) (simulator S.byAsk ⟨fun _ d _ => d, fun m d _ v _ => v.map ((setReads J).bit m d)
      (·.map fun x => (x.1, x.2.bind (·.score), if (x.2.bind (·.score)).isSome then some ((setReads J).bit m d (x.2.bind (·.bits))) else none))⟩ Lifetime.turns N) ε := fun k => by
  refine hidesLaterBy k (fun _ d => d) (setReads J).bit (·.bind (·.score)) ?_
  rintro ⟨i, _ | m⟩ members _ _ -; · exact ⟨rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, nofun⟩⟩
  exact ⟨rfl, shownIn _ _ _ m members, fun _ _ _ => ⟨rfl, id⟩⟩
abbrev face (J : Beside) (P : Type) := inTurns J.interface.Mode P (J.interface.Mode × (keyedTurns Unit).BatchFile)
abbrev Told (J : Beside) := J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)
abbrev sealedOpens (formed : J.FormedOnce) (standIn : J.StandIn) (sealer) := opensBehind (Beside.Proof.formedOfOnce formed) (makingAfter sealer) (fun y => stamped y.1 y.2) stampsUnder (fun y p => (p, y.1)) standIn.tables standIn.secrets
theorem namedKeying {P X first bytes z} {kept : X → _ → P} {provers admits} : FilesAll (I := face J P) (keyingBehind first bytes z kept x provers) (Named (Sets.claimsOn x P) admits) := namedOn x
section
variable [Lifetime] {P N : Type} {S : ServiceSimulator (face J P) (Told J) (Option (List ℕ))} (opens : SealedInTurns S (·.2.2)) (others : J.Others) {Old : Hash → ServiceView (face J P) → Prop} {New : Hash → Record (face J P) → Prop}
abbrev setSimulator (N : Type) : BitsSimulator (face J P) N J.interface.Mode := Carry.bitsSimulator (I := face J P) (A := Told J) (setReads J) (servedSlots ·.2.2) opens.simulator Lifetime.turns N
theorem tellsBy : Tells (I := face J P) (A := Told J) (Sets.claimsOn (J := J.runBy others) x P :) (setReads J) (servedSlots ·.2.2) bitsInTurn (leak (J := J.runBy others) x :) := tellsOn (J := J.runBy others) x P
variable (carries : Carries (I := face J P) (Sets.claimsOn (J := J.runBy others) x P :) (FittingIn (J := J.runBy others) x :) () openingAt seatInTurn Old New)
include carries
theorem carriesBy : Carries (I := face J P) (Sets.claimsOn (J := J.runBy others) x P :) J.limits.admits () openingAt seatInTurn Old New := carries.mono (fittingIn (J := J.runBy others) x)
theorem stepSets {s T ε} (old : ServesWithBits (I := face J P) () openingAt seatInTurn s J.limits Old T opens.simulator (Beside.bitsLeak (J := J.runBy others) x :) ε)
    (files : Files s (Named (Sets.claimsOn (J := J.runBy others) x P :) J.limits.admits)) : Serves s.handsBitsInTurns J.limits (Sets.claimsOn (J := J.runBy others) x P :) New (setSimulator opens N) ε :=
  serves old (tellsBy x others) (carriesBy x others carries) files
end
end Carry
open Carry
attribute [local irreducible] Serves ServesWithBits Carry.Tells Carry.Carries

/-! ## The statements -/
namespace Sets
open Beside
variable [Lifetime] {J : Beside} (N : Type) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn)
include formed room standIn
/-- **Completeness and zero knowledge**, with routines or tables, fixed or drawn. -/
theorem serve : ∃ simulator : BitsSimulator J.keyedInterface N J.interface.Mode, ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others
    let Serves (service : Service J.keyedInterface) error := Serves (Service.handsBitsInTurns service) J.limits (claims (J := K) x :) (Served (J := K) x :) simulator (error + Lifetime.turns / 2 ^ 166)
    let unruled (tables : K.Tables) := onceKeying (J := K) x (taggedBesideUnder tables · x)
    ((∀ routines : Routines (J := K) x, routines.Fit → Serves routines.onceService J.onceError) ∧ ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruled) (J.onceError + price keys)) ∧
    (∀ tables : K.Tables, Tied tables x → Serves ((unruled tables).underRule endRule) J.onceError) ∧ ∀ count (tables : Fin (count + 1) → K.Tables), (∀ c, Tied (tables c) x) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (tables c)) (J.onceError + price keys) :=
  ⟨setSimulator (standIn.opens formed) N, fun others x => have k := routinesServeWithBits (others := others) (x := x) formed room standIn; have d := (serveWithBits (others := others) (x := x) formed room standIn).1
    have c {s T ε} := stepSets (N := N) x (standIn.opens formed) others (carriesSets (J := J.runBy others) x) (s := s) (T := T) (ε := ε)
    have f {X a b c d e} := (namedKeying (J := J.runBy others) x (X := X) (first := a) (bytes := b) (z := c) (kept := d) (provers := e) (admits := J.limits.admits)).files
    ⟨⟨fun r p => c (k.1 r p) (f.underRule _), fun n r p keys => c (k.2 n r p keys) (.keyed (fun _ => f) keys)⟩, fun r p => c (d.1 r p) (f.underRule _), fun n r p keys => c (d.2 n r p keys) (.keyed (fun _ => f) keys)⟩⟩
/-- **For sealed files.** Whatever makes the bytes within 2^32 queries. -/
theorem serveSealedFiles (sealer : RandomizedOracleAlgorithm J.Seal) (few : sealer.QueryBound (2 ^ 32)) : ∃ simulator : BitsSimulator (J.keyedInterface.also J.Seal) N J.interface.Mode, ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others
    let Serves (service : Service (J.keyedInterface.also J.Seal)) error := Serves (Service.handsBitsInTurns service) J.limits (sealedClaims (J := K) x :) (ServedSealed (J := K) x sealer :) simulator (error + Lifetime.turns / 2 ^ 166)
    let unruled (tables : K.Tables) := sealedOnceKeying (J := K) x sealer (taggedBesideUnder tables · x)
    ((∀ routines : Routines (J := K) x, routines.Fit → Serves (routines.sealedOnceService sealer) J.onceError) ∧ ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).sealedOnceUnruled sealer) (J.onceError + price keys)) ∧
    (∀ tables : K.Tables, Tied tables x → Serves ((unruled tables).underRule endRule) J.onceError) ∧ ∀ count (tables : Fin (count + 1) → K.Tables), (∀ c, Tied (tables c) x) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (tables c)) (J.onceError + price keys) :=
  ⟨setSimulator (sealedOpens formed standIn sealer) N, fun others x => have k := routinesServeSealedFilesWithBits (others := others) (x := x) formed room standIn sealer few; have d := (serveWithBits (others := others) (x := x) formed room standIn).2 sealer few
    have c {s T ε} := stepSets (N := N) x (sealedOpens formed standIn sealer) others (carriesSealedSets (J := J.runBy others) x sealer) (s := s) (T := T) (ε := ε)
    have f {X a b c d e} := (namedKeying (J := J.runBy others) x (X := X) (first := a) (bytes := b) (z := c) (kept := d) (provers := e) (admits := J.limits.admits)).files
    ⟨⟨fun r p => c (k.1 r p) (f.underRule _), fun n r p keys => c (k.2 n r p keys) (.keyed (fun _ => f) keys)⟩, fun r p => c (d.1 r p) (f.underRule _), fun n r p keys => c (d.2 n r p keys) (.keyed (fun _ => f) keys)⟩⟩
/-- **Sets begun at any turn.** -/
theorem serveBegun : ∃ simulator : BitsSimulator J.keyedInterfaceBegun N (Option J.interface.Mode), ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others
    let Serves (service : Service J.keyedInterfaceBegun) error := Serves (Service.handsBitsInTurns service) (J.limits.begun _) (begunClaims (J := K) x :) (ServedBegun (J := K) x :) simulator (error + Lifetime.turns / 2 ^ 166)
    (∀ routines : Routines (J := K) x, routines.Fit → Serves routines.onceServiceBegun J.onceError) ∧ ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruledBegun) (J.onceError + price keys) :=
  ⟨_, fun others x => have k := servesBegunWithBits (others := others) (x := x) formed room standIn
    have c {s T ε} k f := serves (I := J.keyedInterfaceBegun) (N := N) (s := s) (T := T) (ε := ε) (limits := J.limits.begun _) (g := Reads.passed (I := J.keyedInterface) (setReads J) Sum.getLeft?) (count := Lifetime.turns) (S := bitsSimulatorBegun formed standIn) k
      (tellsBy x others).coming (Carries.begun (I := keyedFace) (carriesBy x others (carriesSets (J := J.runBy others) x))) f
    ⟨fun r p => c (k.1 r p) ((namedBegun _ r).files.underRule _), fun n r p keys => c (k.2 n r p keys) (.keyed (fun i => (namedBegun _ (r i)).files) keys)⟩⟩
/-- **On one table**, begun at once or at any turn, for all routines whose picks fit. -/
theorem serveOnOneTable (plain : J.Plain) : ∃ (simulator : BitsSimulator J.keyedInterface N J.interface.Mode) (simulator' : BitsSimulator J.keyedInterfaceBegun N (Option J.interface.Mode)), ∀ (others : J.Others) (x : J.Secrets), OneTable x →
    let K := J.runBy others; let Picks (routines : Routines (J := K) x) := ∀ kit, (K.site kit).provider.PicksBy (routines kit)
    let AtOnce (service : Service J.keyedInterface) error := Serves (Service.handsBitsInTurns service) J.limits (claims (J := K) x :) (Served (J := K) x :) simulator (error + Lifetime.turns / 2 ^ 166)
    let Later (service : Service J.keyedInterfaceBegun) error := Serves (Service.handsBitsInTurns service) (J.limits.begun _) (begunClaims (J := K) x :) (ServedBegun (J := K) x :) simulator' (error + Lifetime.turns / 2 ^ 166)
    (∀ routines, Picks routines → AtOnce routines.onceService J.onceError ∧ Later routines.onceServiceBegun J.onceError) ∧ ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, Picks (routines c)) →
      (∀ keys, AtOnce (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruled) (J.onceError + price keys)) ∧
      ∀ keys, Later (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruledBegun) (J.onceError + price keys) :=
  let ⟨S, a⟩ := serve N formed room standIn; let ⟨S', b⟩ := serveBegun N formed room standIn
  ⟨S, S', fun others x one => have fit {r : Routines (J := J.runBy others) x} := Plain.fit (J := J.runBy others) plain one (routines := r)
    ⟨fun r k => ⟨(a others x).1.1 r (fit k), (b others x).1 r (fit k)⟩, fun n r k => ⟨(a others x).1.2 n r fun c => fit (k c), (b others x).2 n r fun c => fit (k c)⟩⟩⟩
/-- **Alike** at equal instances. Where each batch is proved as asked, a turn declares only what was asked. -/
theorem routinesLookAlike {others others' : J.Others} {x x' : J.Secrets} {routines : Routines (J := J.runBy others) x} {routines' : Routines (J := J.runBy others') x'} (fit : routines.Fit ∧ routines'.Fit) :
    let error := J.onceError + Lifetime.turns / 2 ^ 166; let claims' := claims (J := J.runBy others') x'; let claims := claims (J := J.runBy others) x
    Alike (I := J.keyedInterface) (Service.handsBitsInTurns routines.onceService) (Service.handsBitsInTurns routines'.onceService) J.limits claims claims' N (error + error) ∧
    (AsAsked others ∧ AsAsked others' → ∀ asked requests, claims.declared asked requests = asked ∧ claims'.declared asked requests = asked) :=
  let ⟨_, k⟩ := serve N formed room standIn
  ⟨servesAlike ((k _ x).1.1 _ fit.1) ((k _ x').1.1 _ fit.2), fun a => fun
    | ⟨_, none⟩, _ => ⟨rfl, rfl⟩ | ⟨i, some _⟩, _ => ⟨congrArg (fun p => (⟨i, some p⟩ : J.interface.Mode)) (a.1 i ..), congrArg (fun p => (⟨i, some p⟩ : J.interface.Mode)) (a.2 i ..)⟩⟩
/-- **The class of shapes** (a lone setup is one set with one key). -/
theorem shapesLookAlike (one : Final.Sets.OneFrame J.sets) {depth dial} (isClass : ((J.sets 0).files 0).layout.lineup = .menu depth dial) (unfixed : ((J.sets 0).setup 0).Unfixed 0) :
    Listed ((J.sets 0).setup 0) depth dial ∧ (Final.Sets.OneModel J.sets ∧ ∀ weights : (J.sets 0).Weights, ∃ all : J.Weights, all.1 0 = weights) ∧
    ∀ (others others' : J.Others) (x x' : J.Secrets) (routines : Routines (J := J.runBy others) x) (routines' : Routines (J := J.runBy others') x'), routines.Fit ∧ routines'.Fit →
      let error := J.onceError + Lifetime.turns / 2 ^ 166; let claims' := claims (J := J.runBy others') x'; let claims := claims (J := J.runBy others) x
      Alike (I := J.keyedInterface) (Service.handsBitsInTurns routines.onceService) (Service.handsBitsInTurns routines'.onceService) J.limits claims claims' N (error + error) ∧
      (AsAsked others ∧ AsAsked others' → ∀ asked requests, claims.declared asked requests = asked ∧ claims'.declared asked requests = asked) :=
  have k := shapesLookAlikeWithBits formed room standIn one isClass unfixed; ⟨k.1, k.2.1, fun _ _ _ _ _ _ => routinesLookAlike N formed room standIn⟩
/-- **Completeness where all scores are listed.** -/
theorem acceptWhereAllListed (all : ∀ kit room, ((J.sets kit).setup room).ListsAll) {others : J.Others} {x : J.Secrets} (routines : Routines (J := J.runBy others) x) (fit : routines.Fit) :
    Completes (I := J.keyedInterface) (Service.handsBitsInTurns routines.onceService) J.limits (claims (J := J.runBy others) x :) N fun hash r =>
      AcceptedAtAnyScore (fun kit => ((J.runBy others).site kit).provider) (fun kit => (x kit).2) (fun kit => (x kit).1) hash r.published r.handed := by
  obtain ⟨_, k⟩ := serve N formed room standIn
  have := (k others x).1.1 routines fit; unfold TwoParty.Serves at this
  exact fun h n c s v m => (this.1 h n c s v m).imp_right fun a => anyScore all a.2
end Sets
end TwoParty
