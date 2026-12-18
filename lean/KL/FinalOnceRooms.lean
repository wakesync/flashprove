-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceRooms.lean: statements 4 to 6 over rooms, for files as served and the verifier under keys for batches and for the one-time files. After KL/FinalKeyedRooms. -/
import KL.FinalOnceServe
import KL.OnceAsRun
noncomputable section
namespace KL.Troupe
open FlashProve FlashProve.Compiler VerifiableInference
variable {I : Type} (C : Troupe HashCore.F128.p128 I) (N : Names C.Mode)
theorem liesUnder (J first blank budget y limits) : HoldsInEveryRun (Cards.Rooms.unruledUnder C J first blank budget N y) limits fun _ => Keyed.Lies :=
  Keyed.lies (honest := Cards.Rooms.sideUnder C first blank N) (later := Cards.Rooms.renewalsUnder C J first blank N)
    ⟨fun _ _ _ _ _ _ => ⟨Spun.on_files rfl rfl rfl, fun _ _ => Spun.on_files rfl rfl rfl⟩, rfl, fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩ budget limits
theorem onFirstUnder (first blank trees y h m r tape texts names) : let P := C.dressedUnder first blank trees N; OnFiles ((P.release P.first y r).evaluate h).2 ((P.prove m y r tape texts names).evaluate h 0).1 := by
  unfold dressedUnder; exact Spun.on_files rfl rfl rfl
end KL.Troupe
namespace KL.Final.Rooms
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open scoped ENNReal Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
section
variable (step : Stamping rooms.Seal rooms.Places) {P : Type} (kept : step.Made → List ProofFiles → P)
/-- **What a provider adds** behind the first step: the openings of the one-time indexes in the first files, the seals of all rooms at the start, and in each batch the tag, the openings of its room's index and the packed seals. -/
abbrev addingBehind := Sealing.behind rooms.named ℕ (fun made => rooms.sealingUnder (step.bytes made)) (rooms.indexingUnder <| step.bytes ·) step.stamp kept
abbrev addingBehindLinked := Sealing.behindLinked rooms.named ℕ (fun made => rooms.sealingUnder (step.bytes made)) (rooms.indexingUnder <| step.bytes ·) step.stamp kept
/-- The simulator runs the first step and adds the same, on its own answers. -/
def Staff.simulatorBehind (staff : rooms.Staff) (budget : LinkBudget) : ServiceSimulator { rooms.keyedInterface with Published := P } (Option rooms.Places × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := { keyedTurns rooms.Places with Published := P }) (((addingBehindLinked step kept).simulator
    (ServiceSimulator.after (I := turnsAt staff.tagged.Mode) step.run fun made => Cards.Rooms.simulatorUnder staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (step.bytes made)))).grading
    { write := fun _ score => withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }, Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl })
/-- The first step, then the provers of all rooms under its bytes. The start shows what is kept of the step's result. -/
def Provider.renewingBehind (provider : rooms.Provider) {safeguard weights} (routine : Routine provider.toStaff safeguard weights) (budget : LinkBudget) : Service { rooms.keyedInterface with Published := P } :=
  routed (I := { keyedTurns rooms.Places with Published := P }) (provider.route safeguard weights)
    (((Service.after step.run fun made => routine.bareUnder (step.bytes made) budget).recast (addingBehindLinked step kept)).grading (Cards.Rooms.scores provider.troupe provider.firstClass weights))
variable (staff : rooms.Staff) (seat : List Token × List Token → rooms.Places)
def Staff.argumentBehind (safeguard : rooms.Weights → rooms.Safeguard) (routines : ∀ weights, Routine staff (safeguard weights) weights) (verifier : Commitment → List Token × List Token → rooms.KeyedProof → OracleAlgorithm 256 Bool) :=
  rooms.outer.argument (Ix := rooms.Weights) (T := staff.tagged.best.dressedTypes) (protocol := fun made => staff.tagged.best.firstUnder (rooms.namesTagged (step.bytes made))) (Tape := fun _ => staff.tagged.S.Reel staff.tagged.H × Salts) (Q := staff.tagged.Secrets) (R := ℕ)
    (fun made => rooms.sealingUnder (step.bytes made)) (rooms.indexingUnder <| step.bytes ·) step.stamp rooms.named seat step.run
    (fun made weights => (routines weights).tagged.best.dressedUnder staff.someTagged (weights, safeguard weights) (2 ^ 26) (rooms.namesTagged (step.bytes made))) (fun weights => (weights, safeguard weights)) endRule verifier
def Staff.argumentSimulatorBehind := rooms.outer.argumentSimulator (T := staff.tagged.best.dressedTypes) (fun made => rooms.sealingUnder (step.bytes made)) (rooms.indexingUnder <| step.bytes ·) step.stamp rooms.named seat
  (ServiceSimulator.after step.run fun made table => (staff.aloneUnder (step.bytes made)).simulator table)
end
def Staff.onceSimulator (staff : rooms.Staff) (budget : LinkBudget) : ServiceSimulator rooms.keyedInterface (Option rooms.Places × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  staff.simulatorBehind rooms.stamping (fun _ => id) budget
namespace Provider
variable (provider : rooms.Provider)
section
variable {safeguard : rooms.Safeguard} {weights : rooms.Weights}
def onceRenewing (routine : Routine provider.toStaff safeguard weights) (budget : LinkBudget) : Service rooms.keyedInterface := provider.renewingBehind rooms.stamping (fun _ => id) routine budget
/-- **The service under keys**, which first makes the indexes of the one-time programs, and the one that draws its routine before. -/
def onceService (routine : Routine provider.toStaff safeguard weights) (budget : LinkBudget) : Service rooms.keyedInterface := (provider.onceRenewing routine budget).underRule endRule
def onceDrawn {count} (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) (budget : LinkBudget) (keys : Option (KeyPlan rooms.keyedInterface.Call)) : Service rooms.keyedInterface :=
  Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.onceRenewing (routines i) budget
end
variable (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (hash : Hash)
/-- All batches pass the verifier under keys and its bit check at the rooms that ran, and each room that ran stands for the room that was asked. -/
def OnceServed (asked : ServiceView rooms.keyedInterface) : Prop :=
  provider.AsRunBy budget safeguard weights hash rooms.outer (Final.Provider.Opens (setup := rooms.setup 0) safeguard weights hash) (asRun asked) ∧ ∀ shown ∈ asked.batches, shown.2.1.1.map provider.standsFor = shown.1
end Provider
namespace Staff
variable (staff : rooms.Staff) (seat : List Token × List Token → rooms.Places)
/-- **The argument**: safeguard and routine follow the weights; the text picks a total room. -/
def onceArgument (safeguard : rooms.Weights → rooms.Safeguard) (routines : ∀ weights, Routine staff (safeguard weights) weights) :=
  staff.argumentBehind rooms.stamping seat safeguard routines fun commitment text proof => (rooms.onceVerify commitment text.1 text.2 proof).asExperimentStep.toCommitAndProve
def onceArgumentSimulator := staff.argumentSimulatorBehind rooms.stamping seat
end Staff

/-! ## Proofs -/

namespace Once.Proof
open Final.Keyed.Proof Rooms.Proof Rooms.Keyed.Proof
section
variable (formed : rooms.Formed) {step : Stamping rooms.Seal rooms.Places} {P : Type} (kept : step.Made → List ProofFiles → P) {A B : step.Made → Type} {modes : ∀ z, Modes (rooms.Places × Tag) (A z) (B z) ℕ} {Y : ∀ z, Outer (modes z)}
  (bridge : ∀ h, ∀ z ∈ (step.run.run h).support, (Y z).Bridges (rooms.sealingUnder (step.bytes z)) (step.stamp z) h) {more} (few : step.run.QueryBound more) (once : ∀ z cs files, ((step.stamp z).paste cs files).asExperimentStep.QueryBound (2 ^ 49))
theorem lies (staff : rooms.Staff) (bytes budget x limits) : HoldsInEveryRun (staff.bareUnder bytes budget x) limits fun _ => Keyed.Lies := staff.tagged.liesUnder _ _ _ _ _ _ _
include formed
include once in
theorem adds (z) : ((rooms.sealingUnder (step.bytes z)).stamped (rooms.indexingUnder (step.bytes z)) rooms.named ℕ (step.stamp z)).Asks (2 ^ 53 + 2 ^ 49) (5 * 2 ^ 47 + 4) := Sealing.stamped_asks (addsAll _ formed) (once z)
theorem bare (staff : rooms.Staff) (bytes budget x turns queries bitChecks) : let N := rooms.namesTagged bytes; let C := staff.tagged.best
    (HoldsInEveryRun (staff.bareUnder bytes budget x) (Limits.withLinks ⟨staff.tagged.Fits x, turns, queries, bitChecks⟩) fun h view => SearchesFind h → (C.named N).Shows staff.links staff.someTagged staff.blank (fun _ => True) (2 ^ 26) x budget h view) ∧
    (staff.bareUnder bytes budget x).AsksAtMost staff.troupe.S.toPair.sizes.start (staff.troupe.S.toPair.sizes.start + 2 ^ 53 + (Spun.atLink staff.troupe.S).toPair.sizes.start) 0 :=
  have r := steady formed staff
  Cards.Rooms.foundUnder (C := staff.tagged) (first := staff.someTagged) (blank := staff.blank) (budget := budget) (rooms.namesTagged bytes) (Final.Proof.facts (rooms.setup 0)).2.1.some r.1 r.2 (staffWork staff)
    (fun i => (Rooms.Proof.own staff i ▸ (vouched i).passes : (staff.troupe.room i).passes)) turns queries bitChecks x
include bridge in
attribute [local irreducible] HoldsInEveryRun in
theorem added (staff : rooms.Staff) (budget x turns queries bitChecks) : HoldsInEveryRun ((Service.after step.run fun z => staff.bareUnder (step.bytes z) budget x).recast (addingBehindLinked step kept)) (Limits.withLinks ⟨staff.troupe.Fits x, turns, queries, bitChecks⟩) fun h v => SearchesFind h →
    ∃ z ∈ (step.run.run h).support, ∃ w : ServiceView (keyedTurns rooms.Places), (Y z).Serves (staff.troupe.relation x.1) (staff.troupe.right x) (fun m => (staff.troupe.room m.1).slots) h budget
      ((staff.tagged.best.named (rooms.namesTagged (step.bytes z))).Opens staff.someTagged x h) w ∧ v = { w with published := kept z w.published } := by
  let N z := rooms.namesTagged (step.bytes z); let C := staff.tagged
  have each z := (bare formed staff (step.bytes z) budget x turns queries bitChecks).1.both (lies staff (step.bytes z) budget x _)
  have k := Outer.holdsLinked (T := C.dressedTypes) (G := rooms.Safeguard) (protocol := fun z => (C.best.named (N z)).firstAt) (Tape := fun _ => C.S.Reel C.H × Salts) (Q := C.Secrets) (honest := fun z => Cards.Rooms.sideUnder C staff.someTagged staff.blank (N z)) (later := fun z => Cards.Rooms.renewalsUnder C staff.links staff.someTagged staff.blank (N z))
    (x₀ := x) (Good := SearchesFind) (right' := C.best.right x) (Opens := fun z => (C.best.named (N z)).Opens staff.someTagged x) (X := fun z => rooms.sealingUnder (step.bytes z)) (N := fun z => rooms.indexingUnder (step.bytes z))
    (named := rooms.named) (a' := C.Fits x) (a := staff.troupe.Fits x) (kept := kept) (relation := staff.troupe.relation x.1) (right := staff.troupe.right x) (slots := fun m => (staff.troupe.room m.1).slots)
    (fun z => linkedUnder (step.bytes z) staff _ _) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun z => honestAll (step.bytes z) formed) bridge (fun _ _ _ => (fits formed staff ..).2) each
  exact k
section
variable (provider : rooms.Provider) {budget : LinkBudget} {s : rooms.Safeguard} {w : rooms.Weights} (routine : Routine provider.toStaff s w) (picks : provider.PicksBy routine)
include bridge picks in
theorem servesBehind [Lifetime] : HoldsInEveryRun (provider.renewingBehind step kept routine budget) provider.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → (∃ z ∈ (step.run.run h).support, ∃ p, view.published = kept z p ∧
    provider.AsRunBy budget s w hash (Y z) ((rooms.sealed (step.bytes z) 0).Opens s w hash) { asRun (I := { keyedTurns rooms.Places with Published := P }) view with published := p }) ∧ ∀ shown ∈ view.batches, shown.2.1.1.map provider.standsFor = shown.1 := by
  let labels := Cards.Rooms.scores provider.troupe provider.firstClass w; let T := adopting routine
  let inner : Limits (Option rooms.Places) := Limits.withLinks ⟨T.troupe.Fits (w, s), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
  have k := Routing.holds (I := { keyedTurns rooms.Places with Published := P }) (limits := { inner with admits m l := inner.admits m (l.map (labels.tag m)) }) (keeps provider routine picks)
    (HoldsInEveryRun.onRequests (change := labels.tag) (added formed kept bridge T budget (w, s) Lifetime.turns (2 ^ 64) (2 ^ 64)) fun _ _ => id)
  simp only [Provider.renewingBehind, adoptedUnder]
  rintro run _ view seen finds hash rfl
  refine (k run _ view seen).imp_left fun y => ?_
  obtain ⟨z, u, v, y, e⟩ := y finds
  have e' : v = _ := congrArg (fun x : ServiceView { keyedTurns rooms.Places with Published := P } => ({ x with published := v.published } : ServiceView (keyedTurns rooms.Places))) e.symm
  refine ⟨z, u, v.published, congrArg (·.published) e, provider.asRunBy (fun _ _ => opens_under provider.toStaff _) ?_⟩
  generalize v.published = p at e'; subst e'; exact y
include few once
theorem asksBehind (le : more ≤ 2 ^ 43) : (provider.renewingBehind step kept routine budget).AsksAtMost (2 ^ 54) (2 ^ 55) 0 := by
  let T := adopting routine; obtain ⟨-, -, a, b⟩ := Rooms.Proof.steady T
  have k := Recast.asks (Sealing.behindLinked_asks kept (adds formed once))
    (Service.AsksAtMost.after few fun z => (bare formed T (step.bytes z) budget (w, s) 0 0 0).2)
  simp only [Provider.renewingBehind, adoptedUnder]
  exact routed_asks (I := { keyedTurns rooms.Places with Published := P }) (Guarded.asks_change k _) (by omega) (by omega)
include picks in
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hidesBehind [Lifetime] (renews : provider.Renews budget) (standIn : rooms.Staff) (same : standIn.plans = provider.plans) :
    ZeroKnowledgeBy (standIn.simulatorBehind step kept budget) (provider.renewingBehind step kept routine budget) (provider.leak s w) provider.limits
      (linkBound budget.links Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + more) (2 ^ 51)) := by
  let labels := Cards.Rooms.scores provider.troupe provider.firstClass w; let staff := adopting routine
  let inner : Limits (Option rooms.Places) := Limits.withLinks ⟨staff.troupe.Fits (w, s), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
  have k := Sealed.hides few fun z => acrossUnder (step.bytes z) formed staff standIn same renews Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) (2 ^ 64) (w, s) more
  have a := Outer.hidesLinked (named := rooms.named) (kept := kept) (a := staff.troupe.Fits (w, s)) (told := staff.troupe.best.tells (w, s)) (adds formed once)
    (fun m _ l y => (fits formed staff _ m.1 m.2 _ l).2 y) (fun m _ l => Troupe.tells_tagged (C := staff.troupe) _ m.1 m.2 _ l) k
  have b := Routing.hides (I := { keyedTurns rooms.Places with Published := P }) (limits := { inner with admits m l := inner.admits m (l.map (labels.tag m)) }) (keeps provider routine picks)
    (Grading.zeroKnowledge (I := { keyedTurns rooms.Places with Published := P }) labels (limits := inner) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) a)
  simp only [Provider.renewingBehind, adoptedUnder]; rw [← leak_eq]
  exact b
end
end
theorem opensOwn {made s w h cs} (k : (rooms.sealed (rooms.stamping.bytes made) 0).Opens s w h cs) : Final.Provider.Opens (setup := rooms.setup 0) s w h cs := (opens_stamped h rooms.own made ..).1 k
variable (formed : rooms.FormedOnce)
include formed
theorem bridged (h) : ∀ z ∈ (rooms.stamping.run.run h).support, rooms.outer.Bridges (rooms.sealingUnder (rooms.stamping.bytes z)) (rooms.stamping.stamp z) h := fun z u => by
  obtain rfl : z = _ := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ u); exact Rooms.bridged formed h
variable (provider : rooms.Provider) {budget : LinkBudget} {s : rooms.Safeguard} {w : rooms.Weights} (routine : Routine provider.toStaff s w)
omit formed routine in
theorem asRunOwn {made hash view} (k : provider.AsRunBy budget s w hash rooms.outer ((rooms.sealed (rooms.stamping.bytes made) 0).Opens s w hash) view) : provider.AsRunBy budget s w hash rooms.outer (Final.Provider.Opens (setup := rooms.setup 0) s w hash) view :=
  let ⟨first, m, a, b⟩ := k; ⟨first, m, opensOwn (rooms := rooms) (made := made) a, b⟩
theorem serves [Lifetime] (picks : provider.PicksBy routine) : HoldsInEveryRun (provider.onceRenewing routine budget) provider.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → provider.OnceServed budget s w hash view := by
  have k := servesBehind (step := rooms.stamping) (Y := fun _ => rooms.outer) (budget := budget) formed.1 (fun _ => id) (bridged formed) provider routine picks
  intro run h view seen finds hash e
  obtain ⟨⟨_, -, p, e, a⟩, c⟩ := k run h view seen finds hash e
  obtain ⟨_, _, _, _, _, _⟩ := view; cases e
  exact ⟨asRunOwn provider a, c⟩
theorem asks : (provider.onceRenewing routine budget).AsksAtMost (2 ^ 54) (2 ^ 55) 0 := asksBehind formed.1 _ (cheap formed).1 (cheap formed).2 provider routine (by norm_num)
theorem hides [Lifetime] (picks : provider.PicksBy routine) (renews : provider.Renews budget) (standIn : rooms.Staff) (same : standIn.plans = provider.plans) : ZeroKnowledgeBy (standIn.onceSimulator budget) (provider.onceRenewing routine budget) (provider.leak s w) provider.limits
    (linkBound budget.links Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + 2 ^ 42) (2 ^ 51)) := hidesBehind formed.1 _ (cheap formed).1 (cheap formed).2 provider routine picks renews standIn same
end Once.Proof

/-! ## The statements -/

namespace Once
variable (formed : rooms.FormedOnce)
include formed
/-- **4 and 5 under keys**, with a routine that is fixed or drawn, by the simulator of any staff on the same plans. Leak and error are those under the batches' keys alone. -/
theorem routinesServe [Lifetime] (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) (budget) (renews : provider.Renews budget) {safeguard weights} :
    let Serves service error := HoldsInEveryRun service provider.limits (provider.OnceServed budget safeguard weights) ∧ ZeroKnowledgeBy (other.onceSimulator budget) service (provider.leak safeguard weights) provider.limits error
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine → Serves (provider.onceService routine budget) error) ∧
    ∀ count (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) →
      Serves (provider.onceDrawn routines budget keys) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have small := Final.Keyed.Proof.smallLinked (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + 2 ^ 42) renews.2.1 le_rfl (by omega) (.inr rfl)
  exact ⟨fun routine picks => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.serves formed provider routine picks) (fun _ _ _ => id) run h view seen h rfl,
      ((Proof.hides formed provider routine picks renews other same).underRule endRule_rare).mono' small⟩,
    fun _ routines keys picks => ⟨keyed_holds keys (fun _ _ _ => id) fun i => Proof.serves formed provider _ (picks i),
      undrawn (keyed_hides keys (fun i => ⟨Proof.asks formed provider _, Proof.hides formed provider _ (picks i) renews other same⟩) small (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 54) (b := 2 ^ 55) (by omega) (by omega)))⟩⟩
end Once
end KL.Final.Rooms
