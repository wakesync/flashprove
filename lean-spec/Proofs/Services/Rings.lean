-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsLater
import KL.FinalBitsListed
import KL.FinalBitsMore
import KL.FinalBitsOneTable
import Proofs.Services.RingBase

/-! Sets under roots: secret or published, begun at once or at any turn, with tries, held work and requests that are shown later. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Final.Ring (Rules onceShows FilesOnce)
namespace Ring
variable {N : Type} {J : Final.Ring} (x : J.circle.Secrets) [Lifetime]
abbrev Ran (J : Final.Ring) : Type := J.circle.interface.Mode
abbrev claimsBegun : Claims J.onceInterfaceBegun (Option (Ran J)) := (claims x).coming _ _
/-- The price of draws from keys. -/
abbrev keyPrice {K : Type 1} (keys : Option K) : ℝ≥0∞ := if keys.isSome then Lifetime.square / 2 ^ 195 else 0
def ServesBy (simulator : BitsSimulator J.onceInterface N (Ran J)) (service : Service J.onceInterface) (error : ℝ≥0∞) : Prop :=
  Serves service.handsBitsInTurns J.circle.limits (claims x) (Served x) simulator (error + Lifetime.turns / 2 ^ 166)
def ServesBegunBy (simulator : BitsSimulator J.onceInterfaceBegun N (Option (Ran J))) (service : Service J.onceInterfaceBegun) (error : ℝ≥0∞) : Prop :=
  Serves service.handsBitsInTurns J.limitsBegun (claimsBegun x) (ServedAsTheyCome (Served x) onceShows) simulator (error + Lifetime.turns / 2 ^ 166)
/-- Completeness and zero knowledge with rules of one's own, fixed or drawn. -/
def RulesServe (simulator : BitsSimulator J.onceInterface N (Ran J)) (error : ℝ≥0∞) : Prop :=
  (∀ rules : Rules x, ServesBy x simulator rules.onceService error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, ServesBy x simulator (Final.Ring.onceDrawnBy rules keys) (error + keyPrice keys)
def RulesServeBegun (simulator : BitsSimulator J.onceInterfaceBegun N (Option (Ran J))) (error : ℝ≥0∞) : Prop :=
  (∀ rules : Rules x, ServesBegunBy x simulator rules.onceServiceBegun error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, ServesBegunBy x simulator (Final.Ring.onceDrawnBegunBy rules keys) (error + keyPrice keys)
def RulesServeUnder (P : J.Published) (simulator : BitsSimulator J.onceInterface N (Ran J)) (error : ℝ≥0∞) : Prop :=
  (∀ rules : Rules x, ServesBy x simulator (rules.onceServiceUnder P) error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, ServesBy x simulator (Final.Ring.onceDrawnUnder P rules keys) (error + keyPrice keys)
/-- Zero knowledge where requests are shown later. -/
def RulesHideLater (simulator : LaterSimulator J.onceInterface N (Ran J)) (error : ℝ≥0∞) : Prop :=
  let Hides (service : Service J.onceInterface) error := HidesLaterBy service.handsBitsInTurns J.circle.limits (claims x) simulator (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
  (∀ rules : Rules x, Hides rules.onceService error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Hides (Final.Ring.onceDrawnBy rules keys) (error + keyPrice keys)
def RulesHideLaterBegun (simulator : LaterSimulator J.onceInterfaceBegun N (Option (Ran J))) (error : ℝ≥0∞) : Prop :=
  let Hides (service : Service J.onceInterfaceBegun) error := HidesLaterBy service.handsBitsInTurns J.limitsBegun (claimsBegun x) simulator (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
  (∀ rules : Rules x, Hides rules.onceServiceBegun error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Hides (Final.Ring.onceDrawnBegunBy rules keys) (error + keyPrice keys)
variable {x} in
/-- With tries of programs that may refuse a batch. -/
def TriesServe (rules : Rules x) (simulator : BitsSimulator (trying J.onceInterface) N (Option (Ran J))) : Prop :=
  let Serves service error := ServesByTries (Served x) () openingAt seatInTurn J.tryLimits (claims x) J.First rules.Keeps simulator service (error + Lifetime.turns / 2 ^ 166)
  (∀ attempt, Tries rules.onceUnruled attempt J.tryLimits.admits rules.Keeps → Serves ((byTries _ attempt).underRule endRule) J.error) ∧
  (rules.Even → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries rules.onceUnruled (inFull _ rules.test)) (J.error + Lifetime.square / 2 ^ 195))
omit [Lifetime] in
/-- Each served request is accepted whose temperature the files take. -/
def AllAccepted (hash : Hash) (r : Record J.onceInterface) : Prop := let files := r.published.1.1
  Accepted (Z := Σ i, (J.site i).rooms.Places × (keyedBatches Unit).BatchFile) fileInTurn (fun _ file => (batchIn file.1.2 file.2).map (⟨file.1.1, ·⟩)) (fun batch => (J.site _).provider.score (x.own _).1 batch.2.1.1)
    (fun batch => (J.site _).provider.AcceptedBy (x.own _).2 (x.own _).1 hash (files batch.1).1 (files batch.1).2 batch.2) (fun batch => Rooms.SlotTakenBy (J.site _).rooms.outer hash (files batch.1).1 (files batch.1).2 batch.2) r.handed
end Ring

/-! ## Proofs -/
namespace Carry
variable {N : Type} {J : Final.Ring} (x : J.circle.Secrets) [Lifetime]
omit [Lifetime] in
theorem ringFiles {tagged admits} : FilesAll (Final.Ring.onceOver x tagged) (Named (Ring.claims x) admits) := routes (I := J.onceInterfaceAsRun)
omit [Lifetime] in
theorem begunFiles {T held admits} : FilesAll (Final.Ring.onceBegunOn x T held) (Named (Ring.claimsBegun x) admits) := by
  refine (FilesAll.coming (I := J.onceInterface) (P := fun m l f => f.1 = Circle.route x m l) ?_).mono ?_
  · rintro _ ⟨_, _, _, _⟩ _ _ _ u; obtain ⟨_, -, u⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_then u; rfl
  · rintro (m | m) l f u - g e <;> obtain ⟨_, ⟨⟩, v⟩ := u g e; exact ⟨_, rfl, v⟩
abbrev PerSlot {I : Interface} {A C : Type} (S : ServiceSimulator (I.withBits SlotOpening) A (ℕ → C)) : Prop := ∀ σ t a b, S.part σ t a b = S.part σ t a fun _ => b a
variable (N) in
abbrev ringSimulator (S) := bitsSimulator (I := J.onceInterface) (ringReads J) (servedSlots ·.2.2) S Lifetime.turns N
variable (N) in
abbrev begunSimulator (S) := bitsSimulator (I := J.onceInterfaceBegun) (Reads.passed (I := J.onceInterface) (ringReads J) Sum.getLeft?) (slotsIf (servedSlots ·.2.2)) S Lifetime.turns N
variable {S : ServiceSimulator (J.onceInterface.withBits SlotOpening) _ _} (per : PerSlot S) {ε : ℝ≥0∞}
abbrev OldServes (S service) (error : ℝ≥0∞) := ServesWithBits (I := J.onceInterface) () openingAt seatInTurn service J.circle.limits (Final.Ring.OnceServed x) (Final.Ring.Accepted x) S (Final.Ring.bitsLeak x) (error + Lifetime.turns / 2 ^ 166)
include per in
theorem rulesServe (k : (∀ rules : Rules x, OldServes x S rules.onceService ε) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, OldServes x S (Final.Ring.onceDrawnBy rules keys) (ε + Ring.keyPrice keys)) : Ring.RulesServe x (ringSimulator N S) ε :=
  ⟨fun r => serves (k.1 r) (tellsRing x) (carriesRing x) ((ringFiles x).files.underRule _) rfl per, fun n r keys => serves (k.2 n r keys) (tellsRing x) (carriesRing x) (.keyed (fun _ => (ringFiles x).files) keys) rfl per⟩
include per in
theorem rulesServeUnder {P} (k : (∀ rules : Rules x, OldServes x S (rules.onceServiceUnder P) ε) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, OldServes x S (Final.Ring.onceDrawnUnder P rules keys) (ε + Ring.keyPrice keys)) : Ring.RulesServeUnder x P (ringSimulator N S) ε :=
  ⟨fun r => serves (k.1 r) (tellsRing x) (carriesRing x) ((ringFiles x).files.underRule _) rfl per, fun n r keys => serves (k.2 n r keys) (tellsRing x) (carriesRing x) (.keyed (fun _ => (ringFiles x).files) keys) rfl per⟩
theorem rulesServeBegun {S T} (per : PerSlot S) : let Old service (error : ℝ≥0∞) := ServesWithBits (I := J.onceInterfaceBegun) () openingAt seatInTurn service J.limitsBegun (Final.Ring.OnceServedBegun x) T S (bitsLeakBegun (Circle.leak x)) (error + Lifetime.turns / 2 ^ 166)
    ((∀ rules : Rules x, Old rules.onceServiceBegun ε) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Old (Final.Ring.onceDrawnBegunBy rules keys) (ε + Ring.keyPrice keys)) → Ring.RulesServeBegun x (begunSimulator N S) ε := fun k =>
  ⟨fun r => serves (k.1 r) (tellsRing x).coming (carriesRing x).came ((begunFiles x).files.underRule _) rfl per, fun n r keys => serves (k.2 n r keys) (tellsRing x).coming (carriesRing x).came (.keyed (fun _ => (begunFiles x).files) keys) rfl per⟩
variable {x} in
theorem triesServe (asked : J.WhereAsked) {rules : Rules x} {S} {opens : SealedInTurns S (·.2.2)} (k : Final.Ring.TriesServeWithBits rules opens) :
    Ring.TriesServe rules (bitsSimulator (I := trying J.onceInterface) (Reads.passed (I := J.onceInterface) (ringReads J) (some ·.1)) (slotsIf (servedSlots ·.2.2)) opens.tried.simulator Lifetime.turns N) :=
  have c : Carries (Ring.claims x) (fun m l => J.tryLimits.admits m l ∧ rules.Keeps m l) () openingAt seatInTurn (Final.Ring.OnceServed x) (Ring.Served x) := (carriesRingFits x).mono fun m l a => (congrArg (Provability · _ _ m.2 l) (asked m.1)).mpr (keptFitting (rules.routine m.1) _ _ a)
  ⟨fun a t => servesByTries (tellsRing x) (k.1 a t) c (((ringFiles x).tried t).files.underRule _), fun even keys => servesByTries (tellsRing x) (k.2 even keys) c
    ((((ringFiles x).tried (inFull_tries fun h m l a => Rooms.Once.Proof.tests (rules.routine m.1) (even _) h m.2 l a)).files.fromKeys _).underRule _)⟩
omit [Lifetime] in
theorem laterRing (m : Ring.Ran J) (members : List (ClientRequest × Bool)) : let l := members.map (·.1); let d := (Ring.claims x).declared m l; let b : VerifiableInference.Batch _ := ⟨m, members⟩
    Final.Ring.picked x b = d ∧ (∀ slot, bitsInTurn (Final.Ring.verdictsIn x b) slot = (ringReads J).bit m d ((Ring.claims x).bits m l slot)) ∧
      ∀ i r, Final.Ring.scoreIn x b r = ((Ring.claims x).revealed m l i r).bind (·.score) ∧ ((Final.Ring.scoreIn x b r).isSome → ((Ring.claims x).revealed m l i r).any (·.served)) := by
  obtain ⟨i, _ | m⟩ := m; · exact ⟨rfl, fun _ => rfl, fun _ _ => ⟨rfl, nofun⟩⟩
  exact ⟨rfl, fun slot => congrArg some ((range_at ..).trans (by simp only [Claims.bits, Ring.claims, Ring.claimsOn, claimsOfSets, OneSet.batch, Rooms.Provider.route, Option.map_some, Option.bind_some, graded, List.map_map]; rfl)), fun _ _ => ⟨rfl, id⟩⟩
omit [Lifetime] in
theorem heldByOne {I : Interface} {A B C D : Type} (N W : Type) (g : Reads I.Mode D A C) {served : A → List ℕ} {bit : B → ℕ → C} {S : ServiceSimulator I A B} {ask piece seat ok} (opens : Bits.Sealed S ask piece seat ok served bit (2 ^ 24)) (limits : Limits I.Mode) :
    ∃ simulator : ℕ → BitsSimulator (Withheld.holding I W) N (Option D), ∀ {Old T leak n} {services : Fin (n + 1) → Service I} {ε}, WithheldWithBits served bit opens limits Old T leak services ε → ∀ {claims New}, Tells claims g served bit leak →
      Carries claims limits.admits ask piece seat Old New → (∀ c, FilesAll (services c) (Named claims limits.admits)) → ServesWithHeldWork New ask piece seat limits claims simulator services ε :=
  ⟨_, fun old _ _ tells carries files => servesWithHeldWork tells old carries files⟩
def laterReading {I : Interface} {D M C E : Type} (passes : E → Bool) (first : I.Mode → D → M) (bit : I.Mode → D → Option ℕ → C) (value : Option Revealed → E) :
    Reading (I.withBits SlotOpening).later D Unit (Option ℕ ⊕ Option (ClientRequest × Option Revealed)) M (ℕ ⊕ ℕ → C ⊕ Option (ClientRequest × E × Option C)) :=
  ⟨fun m d _ => first m d, fun m d _ v _ => v.map (bit m d) (·.map fun x => (x.1, value x.2, if passes (value x.2) then some (bit m d (x.2.bind (·.bits))) else none))⟩
omit [Lifetime] in
theorem laterBy {I : Interface} {D M C E : Type} (claims : Claims I D) {S s now bits own passes} {limits : Limits I.Mode} {ε} (first : I.Mode → D → M) (bit : I.Mode → D → Option ℕ → C) (value : Option Revealed → E)
    (k : ∀ m (members : List (ClientRequest × Bool)), let l := members.map (·.1); let d := claims.declared m l; now ⟨m, members⟩ = first m d ∧ (∀ slot, bits ⟨m, members⟩ slot = bit m d (claims.bits m l slot)) ∧
      ∀ i r, own ⟨m, members⟩ r = value (claims.revealed m l i r) ∧ (passes (own ⟨m, members⟩ r) → (claims.revealed m l i r).any (·.served))) (old : ZeroKnowledgeLaterWithBits S s now bits own passes limits ε) :
    HidesLaterBy s limits claims (simulator S.byAsk (laterReading passes first bit value) limits.batches N) ε := hidesLaterBy old first bit value fun m l _ => (k m l).imp_right (·.imp_right fun u i r _ => u i r)
theorem rulesHideLater {S} : let Old (service : Service J.onceInterface) (error : ℝ≥0∞) := ZeroKnowledgeLaterWithBits S service.handsBitsInTurns (Final.Ring.picked x) (fun batch => bitsInTurn (Final.Ring.verdictsIn x batch)) (Final.Ring.scoreIn x) Option.isSome J.circle.limits (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    ((∀ rules : Rules x, Old rules.onceService ε) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Old (Final.Ring.onceDrawnBy rules keys) (ε + Ring.keyPrice keys)) →
    Ring.RulesHideLater x (simulator S.byAsk (laterReading (I := J.onceInterface) Option.isSome (fun _ => id) (ringReads J).bit (·.bind (·.score))) Lifetime.turns N) ε := fun k =>
  ⟨fun r => laterBy (Ring.claims x) (fun _ => id) _ _ (by exact laterRing x) (k.1 r), fun n r keys => laterBy (Ring.claims x) (fun _ => id) _ _ (by exact laterRing x) (k.2 n r keys)⟩
theorem rulesHideLaterBegun {S} :
    let Old (service : Service J.onceInterfaceBegun) (error : ℝ≥0∞) := ZeroKnowledgeLaterWithBits S (service.withBits () openingAt seatInTurn) (onTurns (Final.Ring.picked x)) (fun batch slot => (onTurns (Final.Ring.verdictsIn x) batch).map (bitsInTurn · slot))
      (fun batch member => (onTurns (Final.Ring.scoreIn x · member) batch).join) Option.isSome J.limitsBegun (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
    ((∀ rules : Rules x, Old rules.onceServiceBegun ε) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Old (Final.Ring.onceDrawnBegunBy rules keys) (ε + Ring.keyPrice keys)) →
    Ring.RulesHideLaterBegun x (simulator S.byAsk (laterReading (I := J.onceInterfaceBegun) Option.isSome (fun _ => id) (Reads.passed (I := J.onceInterface) (ringReads J) Sum.getLeft?).bit (·.bind (·.score))) Lifetime.turns N) ε := fun k => by
  refine ⟨fun r => laterBy (Ring.claimsBegun x) (fun _ => id) _ _ ?_ (k.1 r), fun n r keys => laterBy (Ring.claimsBegun x) (fun _ => id) _ _ ?_ (k.2 n r keys)⟩
  all_goals
  rintro (m | m) members
  · have := laterRing x m members; exact ⟨rfl, fun s => congrArg some (this.2.1 s), this.2.2⟩
  · exact ⟨rfl, fun _ => rfl, fun _ _ => ⟨rfl, nofun⟩⟩
omit [Lifetime] in
theorem ringAllAccepted (all : ∀ i room, ((J.site i).rooms.setup room).ListsAll) {h r} (k : Ring.Served x h r) : Ring.AllAccepted x h r := by
  rintro ⟨y, c | c, o⟩ m batch p <;> have := k.2 _ m batch p; swap; · exact this
  exact fun member a own b => (this member a own b).imp fun _ => .imp_right (.imp_left fun t cool => t.1.accepts (Bits.Proof.allowed (all _ _) cool))
omit [Lifetime] in
theorem ringAsked (asked : ∀ i, (J.site i).AsAsked) : ∀ m l, (Ring.claims x).declared m l = m
  | ⟨_, none⟩, _ => rfl
  | ⟨i, some m⟩, l => congrArg (fun y => (⟨i, some y⟩ : Ring.Ran J)) (asked i _ _ m l)
end Carry
end TwoParty
