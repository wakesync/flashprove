-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsLater
import KL.FinalBitsListed
import KL.FinalBitsMore
import KL.FinalBitsReturns
import Proofs.Services.Rooms

/-! A set of length keys: sealed files, tries, held work, returns, requests shown later, and look-alikes. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
variable {kinds} {rooms : Rooms kinds}
namespace OneSet
variable (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (budget : LinkBudget)
/-- Served, under these bytes. -/
def ServedUnder (bytes : rooms.Seal) (hash : Hash) := ServedBy provider safeguard weights budget (rooms.outerUnder bytes) ((rooms.sealed bytes 0).Opens safeguard weights hash) hash
/-- Each served request whose temperature the files take is accepted, and each slot. -/
def AllAccepted (hash : Hash) (r : Record rooms.keyedInterface) : Prop :=
  Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (provider.score weights ·.1.1) (provider.AcceptedBy safeguard weights hash r.commitment r.published) (Rooms.SlotTakenBy rooms.outer hash r.commitment r.published) r.handed
end OneSet

/-! ## Proofs -/
namespace Carry
variable {provider : rooms.Provider} {s : rooms.Safeguard} {w : rooms.Weights} {budget : LinkBudget}
theorem setServedBy {W S} {modes : Modes (rooms.Places × Tag) W S ℕ} {Y : Outer modes} {h Opens u v hd} (k : provider.AsRunBy budget s w h Y Opens (asRun u) ∧ ∀ shown ∈ u.batches, shown.2.1.1.map provider.standsFor = shown.1)
    (shows : Bits.Shows (I := rooms.keyedInterface) () openingAt seatInTurn u v) (items : Items (OneSet.claims provider s w) (Provability provider s w) v hd) : OneSet.ServedBy provider s w budget Y Opens h (recorded u hd) :=
  ⟨⟨asRunBy k.1, k.2⟩, accepted ((Openable.asRun (openRooms k.1)).accepted Openable.seatsInTurn shows) items (tiesRooms fun _ _ _ _ => takesSays)⟩
theorem carriesSealedRooms {sealer} : Carries (I := rooms.keyedInterface.also rooms.Seal) ((OneSet.claims provider s w).publishing _) (Provability provider s w) () openingAt seatInTurn
    (Final.UnderTheSeal sealer (provider.OnceServedUnder · budget s w)) (UnderTheSeal sealer (OneSet.ServedUnder provider s w budget)) := fun h u v hd k shows items =>
  ⟨k.1, setServedBy (u := u.without) (v := { v with published := v.published.1 }) (hd := hd) k.2 ⟨congrArg (fun z => (z.1, z.2.1)) shows.1, shows.2⟩ items⟩
theorem acceptedMore {M F K Z : Type} {file : K → Option (ℕ × Bytes)} {pick : M → F → Option Z} {score T T' slot hd} (k : Accepted file pick score T slot hd) (imp : ∀ z m c o, T z m c o → T' z m c o) : Accepted file pick score T' slot hd := by
  rintro ⟨y, c | c, o⟩ x batch p; exacts [fun m a own b => (k _ x batch p m a own b).imp fun _ => .imp_right (.imp_left (imp _ _ _ _)), k _ x batch p]
theorem laterInRooms (m) (members : List (ClientRequest × Bool)) : let l := members.map (·.1); let c := OneSet.claims provider s w; let d := c.declared m l; let b : VerifiableInference.Batch _ := ⟨m, members⟩
    provider.picked s w b = d ∧ (∀ slot, bitsInTurn (provider.verdictsIn s w b) slot = d.map fun _ => c.bits m l slot) ∧
      ∀ i, ∀ r ∈ l[i]?, provider.scoreIn s w b r = (c.revealed m l i r).bind (·.score) ∧ ((provider.scoreIn s w b r).isSome → (c.revealed m l i r).any (·.served)) := by
  obtain _ | m := m; · exact ⟨rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, id⟩⟩
  exact ⟨rfl, fun slot => congrArg some ((range_at ..).trans (by simp only [OneSet.claims, Claims.bits, OneSet.batch, Rooms.Provider.route, Option.map_some, Option.bind_some, graded, List.map_map]; rfl)), fun _ _ _ => ⟨rfl, id⟩⟩
theorem laterRooms [Lifetime] {P N : Type} (S) : let I : Interface := { rooms.keyedInterface with Published := P }; ∃ T, ∀ {provider : rooms.Provider} {s w z ε},
    ZeroKnowledgeLaterWithBits (I := I) S z (provider.picked s w) (fun batch => bitsInTurn (provider.verdictsIn s w batch)) (provider.scoreIn s w) Option.isSome provider.limits ε →
    HidesLaterBy (I := I) (N := N) z provider.limits ((OneSet.claims provider s w).publishing P) T ε :=
  ⟨_, fun k => hidesLaterBy (count := Lifetime.turns) k (fun _ d => d) (fun _ d v => d.map fun _ => v) (·.bind (·.score)) fun m l _ => laterInRooms m l⟩
theorem fullTries [Lifetime] {staff : rooms.Staff} (r : Rooms.Routine staff s w) (even : r.Even) {keeps} (e : r.Keeps = keeps) :
    FilesAll (byTries (r.asAsked budget) (inFull _ r.test)) (Named ((OneSet.claims staff.asAsked s w).tried keeps) (rooms.tryLimits.admits ·.1)) :=
  e ▸ FilesAll.tried (s := r.asAsked budget) routes (inFull_tries (Rooms.Once.Proof.tests r even))
end Carry
open Carry

/-! ## The statements -/
namespace OneSet
variable [Lifetime] (N : Type) (formed : rooms.FormedOnce)
include formed
section
variable (other : rooms.Staff) (budget : LinkBudget)
/-- **Completeness and zero knowledge for sealed files**, also where requests are shown later. Whatever makes the bytes within 2^32 queries. -/
theorem routinesServeSealedFiles (sealer : RandomizedOracleAlgorithm rooms.Seal) (few : sealer.QueryBound (2 ^ 32)) : ∃ simulator later, ∀ provider : rooms.Provider, other.plans = provider.plans → provider.Renews budget → ∀ safeguard weights,
    let claims := (claims provider safeguard weights).publishing _
    let Serves (service : Service (rooms.keyedInterface.also rooms.Seal)) error := let service := Service.handsBitsInTurns service
      Serves (I := rooms.keyedInterface.also rooms.Seal) (N := N) service provider.limits claims (UnderTheSeal (sealer.underRule endRule) (ServedUnder provider safeguard weights budget)) simulator (error + Lifetime.turns / 2 ^ 166) ∧
      HidesLaterBy (I := rooms.keyedInterface.also rooms.Seal) (N := N) service provider.limits claims later (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Rooms.Routine provider.toStaff safeguard weights, provider.PicksBy routine → Serves ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) error) ∧
    ∀ count (routines : Fin (count + 1) → Rooms.Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) →
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  let ⟨T, l⟩ := laterRooms (N := N) (other.showingBehind formed (rooms.stampingAfter sealer) showsBytes budget)
  ⟨_, T, fun provider same renews s w => have k := Rooms.Once.sealed_routinesServeWithBits formed provider other same budget renews (safeguard := s) (weights := w) sealer few
    have j := Rooms.Once.zeroKnowledgeLaterWithBitsForSealedFiles formed provider other same budget renews (safeguard := s) (weights := w) sealer few
    ⟨fun r p => ⟨serves (count := Lifetime.turns) (k.1 r p) (tellsRooms :) (carriesSealedRooms.mono fitting) ((FilesAll.files routes).underRule _),
        l (j.1 r p)⟩,
      fun n r keys p => ⟨serves (k.2 n r keys p) (tellsRooms :) (carriesSealedRooms.mono fitting) (.keyed (fun _ => by exact FilesAll.files (routes (I := (keyedTurns rooms.Places).also rooms.Seal))) keys), l (j.2 n r keys p)⟩⟩⟩
/-- **Zero knowledge where requests are shown later.** -/
theorem hidesLater : ∃ simulator, ∀ provider : rooms.Provider, other.plans = provider.plans → provider.Renews budget → ∀ safeguard weights,
    let Hides (service : Service rooms.keyedInterface) error := HidesLaterBy (N := N) service.handsBitsInTurns provider.limits (claims provider safeguard weights) simulator (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Rooms.Routine provider.toStaff safeguard weights, provider.PicksBy routine → Hides (provider.onceService routine budget) error) ∧
    ∀ count (routines : Fin (count + 1) → Rooms.Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) →
      Hides (provider.onceDrawn routines budget keys) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  let ⟨T, l⟩ := laterRooms (N := N) (other.showingBehind formed rooms.stamping (fun _ => id) budget)
  ⟨T, fun provider same renews s w => have j := Rooms.Once.zeroKnowledgeLaterWithBits formed provider other same budget renews (safeguard := s) (weights := w)
    ⟨fun r p => l (j.1 r p),
      fun n r keys p => l (j.2 n r keys p)⟩⟩
/-- **Zero knowledge where all seals and tags are shown at the start.** -/
theorem hidesWithSealsShown : let shown := Recast.telling rooms.keyedInterface (allSeals rooms.indexing rooms.outer.make)
    ∃ simulator, ∀ provider : rooms.Provider, other.plans = provider.plans → provider.Renews budget → ∀ safeguard weights (routine : Rooms.Routine provider.toStaff safeguard weights), provider.PicksBy routine →
      HidesBy (N := N) (Service.handsBitsInTurns (((provider.onceRenewing routine budget).recast shown).underRule endRule)) { provider.limits with queries := 2 ^ 64 - 2 ^ 54 } ((claims provider safeguard weights).publishing _) simulator
        (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166) :=
  ⟨_, fun provider same renews _ _ r p => hidesBy (count := Lifetime.turns) (Rooms.Once.zeroKnowledgeWithBits_sealsShown formed provider other same renews r p) (tellsRooms :)⟩
/-- **Completeness and zero knowledge survive returns to earlier states**, where no slot is opened later; **and held work.** -/
theorem servesAfterReturnsAndWithHeldWork (W : Type) : ∃ simulator waiting, ∀ provider : rooms.Provider, other.plans = provider.plans → provider.Renews budget → ∀ safeguard weights count
    (routines : Fin (count + 1) → Rooms.Routine provider.toStaff safeguard weights), (∀ i, provider.PicksBy (routines i)) →
    let claims := claims provider safeguard weights; let Served := Served provider safeguard weights budget; let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ back keys, Serves (N := N) (Service.underRule endRule <| fromKeys keys <| drawnService fun i => putBack (Service.handsBitsInTurns (provider.onceRenewing (routines i) budget)) (provider.bitsMarks (routines i) budget) back)
      { provider.limits with parts := 0 } claims Served simulator (error + Lifetime.turns / 2 ^ 166 + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) ∧
    ServesWithHeldWork (N := N) (W := W) Served () openingAt seatInTurn provider.limits claims waiting (fun c => provider.onceRenewing (routines c) budget) error :=
  ⟨_, _, fun provider same renews s w _ r p => ⟨fun back keys => have k := Rooms.Once.restoredWithBits formed provider other same budget renews r p back keys
      ⟨Carries.completes (limits := { provider.limits with parts := 0 }) (carriesRooms.mono fitting) k.1 (.keyed (fun _ => (FilesAll.withBits (I := rooms.keyedInterface) routes).putBack.files) keys), hidesBy (count := Lifetime.turns) k.2 tellsRooms⟩,
    servesWithHeldWork (most := Lifetime.turns) tellsRooms (Rooms.Once.withheldWithBits formed provider other same renews r p) (carriesRooms.mono fitting) fun _ => routes⟩⟩
/-- **With tries of programs that may refuse a batch**, also with held work. -/
theorem triesServe (W : Type) : ∃ simulator waiting, ∀ staff : rooms.Staff, other.plans = staff.plans → staff.Renews budget → ∀ safeguard weights,
    let claims := claims staff.asAsked safeguard weights; let Served := Served staff.asAsked safeguard weights budget; let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    let First (asked : Option rooms.Places) := ∃ places ∈ asked, staff.first places.1
    (∀ routine : Rooms.Routine staff safeguard weights,
      let Serves service error := ServesByTries (N := N) Served () openingAt seatInTurn rooms.tryLimits claims First routine.Keeps simulator service (error + Lifetime.turns / 2 ^ 166)
      (∀ attempt, Tries (routine.asAsked budget) attempt rooms.tryLimits.admits routine.Keeps → Serves ((byTries _ attempt).underRule endRule) error) ∧
      (routine.Even → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries (routine.asAsked budget) (inFull _ routine.test)) (error + Lifetime.square / 2 ^ 195))) ∧
    ∀ count (routines : Fin (count + 1) → Rooms.Routine staff safeguard weights), (∀ c, (routines c).Keeps = (routines 0).Keeps) →
      let Serves (attempt : ∀ c, Attempt ((routines c).asAsked budget)) := ServesWithHeldWork (I := trying rooms.keyedInterface) (N := N) (W := W) (ServedByTries Served First) () openingAt (·.bind seatInTurn) (triedLimits rooms.tryLimits)
        (claims.tried (routines 0).Keeps) waiting (fun c => byTries ((routines c).asAsked budget) (attempt c)) error
      (∀ attempt, (∀ c, Tries _ (attempt c) rooms.tryLimits.admits (routines 0).Keeps ∧ (byTries _ (attempt c)).AsksAtMost (2 ^ 72) (2 ^ 55) 0) → Serves attempt) ∧ ((∀ c, (routines c).Even) → Serves fun c => inFull _ (routines c).test) :=
  ⟨_, _, fun staff same renews s w => ⟨fun r => have k := Rooms.Once.triesServeWithBits formed other same renews r; have c := (carriesRooms (budget := budget)).mono (keptFitting r)
      ⟨fun a t => servesByTries (count := Lifetime.turns) tellsRooms (k.1 a t) c ((FilesAll.tried routes t).files.underRule _),
        fun even keys => servesByTries tellsRooms (k.2 even keys) c (((fullTries r even rfl).files.fromKeys _).underRule _)⟩,
    fun _ r alike => have k := Rooms.Once.triesWithheldWithBits formed other same renews r alike; have c := (carriesRooms (budget := budget)).mono (keptFitting (r 0))
      ⟨fun a t => servesWithHeldWork (most := Lifetime.turns) (tellsRooms.tried _) (k.1 a t) c.tried fun i => FilesAll.tried routes (t i).1,
        fun even => servesWithHeldWork (tellsRooms.tried _) (k.2 even) c.tried fun i => fullTries _ (even i) (alike i)⟩⟩⟩
end
/-- **Completeness where all scores are listed.** -/
theorem acceptsWhereAllListed (all : ∀ room, (rooms.setup room).ListsAll) (provider : rooms.Provider) (budget) (renews : provider.Renews budget) {safeguard weights}
    (routine : Rooms.Routine provider.toStaff safeguard weights) (picks : provider.PicksBy routine) :
    Completes (Service.handsBitsInTurns (provider.onceService routine budget)) provider.limits (claims provider safeguard weights) N (AllAccepted provider safeguard weights) :=
  let ⟨_, k⟩ := routinesServe N formed provider.toStaff budget
  fun h n j z v m => (((k provider rfl renews _ _).1 routine picks).1 h n j z v m).imp_right fun u => acceptedMore u.2 fun _ _ _ _ t cool => t.1.accepts (Bits.Proof.allowed (all _) cool)
/-- **At equal instances secrets look alike**, with routines that are fixed or drawn. -/
theorem lookAlike (provider other : rooms.Provider) (same : other.plans = provider.plans ∧ other.first = provider.first) (budget) (renews : provider.Renews budget) {safeguard safeguard' weights weights'} :
    let Alike (service service' : Service rooms.keyedInterface) error := Alike service.handsBitsInTurns service'.handsBitsInTurns provider.limits (claims provider safeguard weights) (claims other safeguard' weights') N error
    let error (keyed : Bool) := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + (if keyed then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166
    (∀ (routine : Rooms.Routine provider.toStaff safeguard weights) (routine' : Rooms.Routine other.toStaff safeguard' weights'), provider.PicksBy routine ∧ other.PicksBy routine' →
      Alike (provider.onceService routine budget) (other.onceService routine' budget) (error false + error false)) ∧
    ∀ count count' (routines : Fin (count + 1) → Rooms.Routine provider.toStaff safeguard weights) (routines' : Fin (count' + 1) → Rooms.Routine other.toStaff safeguard' weights') keys keys', (∀ i, provider.PicksBy (routines i)) ∧ (∀ i, other.PicksBy (routines' i)) →
      Alike (provider.onceDrawn routines budget keys) (other.onceDrawn routines' budget keys') (error keys.isSome + error keys'.isSome) := by
  obtain ⟨_, k⟩ := routinesServe N formed other.toStaff budget; obtain ⟨a, b⟩ := Rooms.Proof.alike same
  have u := k provider same.1 renews safeguard weights; have v := k other rfl (b ▸ renews) safeguard' weights'; rw [a] at v
  exact ⟨fun r r' p => by simpa only [Bool.false_eq_true, if_false, add_zero] using (u.1 r p.1).2.alike (v.1 r' p.2).2, fun _ _ r r' _ _ p => (u.2 _ r _ p.1).2.alike (v.2 _ r' _ p.2).2⟩
/-- **Where each batch is proved under the key asked for**, nothing else is declared: a verifier with no request of its own and no later call sees places and renewals. -/
theorem lookAlikeAsAsked (staff other : rooms.Staff) (same : other.plans = staff.plans ∧ other.first = staff.first) (budget) (renews : staff.Renews budget) {safeguard safeguard' weights weights'}
    (routine : Rooms.Routine staff safeguard weights) (routine' : Rooms.Routine other safeguard' weights') : let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166
    let own := claims staff.asAsked safeguard weights; let own' := claims other.asAsked safeguard' weights'
    Alike (Service.handsBitsInTurns (staff.asAsked.onceService routine budget)) (Service.handsBitsInTurns (other.asAsked.onceService routine' budget)) staff.asAsked.limits own own' N (error + error) ∧
    ∀ asked requests, own.declared asked requests = asked ∧ own'.declared asked requests = asked :=
  ⟨by simpa only [Bool.false_eq_true, if_false, add_zero] using (lookAlike N formed staff.asAsked other.asAsked same budget renews).1 routine routine' ⟨fun _ _ _ => .inl rfl, fun _ _ _ => .inl rfl⟩, fun | none, _ | some _, _ => ⟨rfl, rfl⟩⟩
/-- **The class of shapes**, seen from any total key, where each batch is proved under the key asked for. -/
theorem shapesLookAlike (staff : rooms.Staff) (room : rooms.Room) (total : ¬staff.first room) {depth dial} (isClass : (rooms.files room).layout.lineup = .menu depth dial) (unfixed : (rooms.setup room).Unfixed 0) :
    Listed (rooms.setup room) depth dial ∧ ∀ other : rooms.Staff, other.plans = staff.plans ∧ other.first = staff.first → ∀ budget, staff.Renews budget →
      ∀ safeguard safeguard' weights weights' (routine : Rooms.Routine staff safeguard weights) (routine' : Rooms.Routine other safeguard' weights'), let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166
        let own := claims staff.asAsked safeguard weights; let own' := claims other.asAsked safeguard' weights'
        Alike (Service.handsBitsInTurns (staff.asAsked.onceService routine budget)) (Service.handsBitsInTurns (other.asAsked.onceService routine' budget)) staff.asAsked.limits own own' N (error + error) ∧
        ∀ asked requests, own.declared asked requests = asked ∧ own'.declared asked requests = asked :=
  ⟨(Rooms.Once.shapesLookAlikeWithBits formed staff room total isClass unfixed).1, fun other same budget renews _ _ _ _ => lookAlikeAsAsked N formed staff other same budget renews⟩
end OneSet
end TwoParty
