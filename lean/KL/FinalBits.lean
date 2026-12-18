-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBits.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for the provider that hands each served client the opening of its bits, for a setup, rooms, kits and kits under roots, also on sealed files. -/
import KL.FinalBitsServed
import KL.FinalOnceSealed
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside}

/-! ## A setup -/
namespace Provider
variable (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights)
/-- **The leak**: scores and numbers of the corrupted clients, the bits at the slots of those that are served, and the bits of a slot when it is asked. -/
def bitsLeak := VerifiableInference.bitsLeak (fun told => servedSlots (some (told.1.map Option.isSome, told.2))) bitsAt (provider.leakWithBits safeguard weights)
def bitsLeakWithLinks := VerifiableInference.bitsLeak (servedSlots ·.2) bitsInTurn (provider.leakWithLinks safeguard weights)
section
variable {modes : Modes (setup.Places × Tag) setup.Weights setup.Safeguard ℕ} (Y : Outer modes) (hash : Hash) (commitment : Commitment) (published : List ProofFiles)
abbrev TakenBy := Y.Takes (fun _ => setup.allows) (fun _ => provider.score weights) (fun _ => setup.IsVerdict weights safeguard) hash commitment published
omit provider in
abbrev SlotTakenBy := Y.TakesSlot (fun _ => setup.schedules.slots) hash commitment published
end
variable (hash : Hash)
/-- The verifier accepts each served request with its score and bits, and each asked slot as a committed request. -/
def Accepted (view : ServiceView ((keyedBatches setup.Places).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileOf (fun places file => some (places, file)) (provider.TakenBy safeguard weights setup.outer hash view.commitment view.published) (SlotTakenBy setup.outer hash view.commitment view.published) view
def AcceptedWithLinks (view : ServiceView ((keyedTurns setup.Places).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileInTurn batchIn (provider.TakenBy safeguard weights setup.outer hash view.commitment view.published) (SlotTakenBy setup.outer hash view.commitment view.published) view
/-- The same under the bytes that are published. -/
def AcceptedSealed (view : ServiceView (((keyedBatches setup.Places).also Seal).withBits SlotOpening)) : Prop := let Y := setup.outerUnder view.published.2
  VerifiableInference.Accepted fileOf (fun places file => some (places, file)) (provider.TakenBy safeguard weights Y hash view.commitment view.published.1) (SlotTakenBy Y hash view.commitment view.published.1) view
def AcceptedSealedWithLinks (view : ServiceView (((keyedTurns setup.Places).also Seal).withBits SlotOpening)) : Prop := let Y := setup.outerUnder view.published.2
  VerifiableInference.Accepted fileInTurn batchIn (provider.TakenBy safeguard weights Y hash view.commitment view.published.1) (SlotTakenBy Y hash view.commitment view.published.1) view
variable (formed : setup.FormedOnce)
/-- **The simulators**: those of the service below, which open a slot when they are told its bits. -/
def bitsSimulator := (provider.opensBehind formed.1 setup.stamping fun _ => id).simulator
def bitsSimulatorWithLinks (budget) := (provider.opensWithLinksBehind formed.1 setup.stamping (fun _ => id) budget).simulator
def sealedBitsSimulator (sealer) := (provider.opensBehind formed.1 (setup.stampingAfter sealer) showsBytes).simulator
def sealedBitsSimulatorWithLinks (sealer budget) := (provider.opensWithLinksBehind formed.1 (setup.stampingAfter sealer) showsBytes budget).simulator
end Provider

/-! ## Rooms -/
namespace Rooms
section
variable (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights)
def Provider.bitsLeak := VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn (provider.leak safeguard weights)
variable {W S : Type} {modes : Modes (rooms.Places × Tag) W S ℕ} (Y : Outer modes) (hash : Hash) (commitment : Commitment) (published : List ProofFiles)
abbrev Provider.TakenBy := Y.Takes (fun places => (rooms.setup places.1).allows) (provider.score weights ·.1) (fun places => (rooms.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1)) hash commitment published
abbrev SlotTakenBy := Y.TakesSlot (fun places => (rooms.files places.1).schedules.slots) hash commitment published
/-- At the room that ran. -/
def Provider.Accepted (view : ServiceView (rooms.keyedInterface.withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (provider.TakenBy safeguard weights rooms.outer hash view.commitment view.published) (SlotTakenBy rooms.outer hash view.commitment view.published) view
def Provider.AcceptedSealed (view : ServiceView ((rooms.keyedInterface.also rooms.Seal).withBits SlotOpening)) : Prop := let Y := rooms.outerUnder view.published.2
  VerifiableInference.Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (provider.TakenBy safeguard weights Y hash view.commitment view.published.1) (SlotTakenBy Y hash view.commitment view.published.1) view
end
def Staff.bitsSimulator (staff : rooms.Staff) (formed : rooms.FormedOnce) (budget) := (staff.opensBehind formed.1 rooms.stamping (fun _ => id) budget).simulator
def Staff.sealedBitsSimulator (staff : rooms.Staff) (formed : rooms.FormedOnce) (sealer budget) := (staff.opensBehind formed.1 (rooms.stampingAfter sealer) showsBytes budget).simulator
end Rooms

/-! ## Kits -/
/-- Each batch at the kit and room that ran, by this kit's verifier and files. -/
def AcceptedAt {n} {kinds : Fin n → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (provider : ∀ kit, (sets kit).Provider) (safeguard : ∀ kit, (sets kit).Safeguard) (weights : ∀ kit, (sets kit).Weights)
    {W S : Fin n → Type} {modes : ∀ kit, Modes ((sets kit).Places × Tag) (W kit) (S kit) ℕ} (Y : ∀ kit, Outer (modes kit)) (hash : Hash) (files : Fin n → Commitment × List ProofFiles) {M P}
    (view : ServiceView ((inTurns M P ((Σ kit, Option (sets kit).Places) × (keyedTurns Unit).BatchFile)).withBits SlotOpening)) : Prop :=
  Accepted (Z := Σ kit, (sets kit).Places × (keyedBatches Unit).BatchFile) fileInTurn (fun _ file => (batchIn file.1.2 file.2).map (⟨file.1.1, ·⟩))
    (fun batch => (provider _).TakenBy (safeguard _) (weights _) (Y _) hash (files batch.1).1 (files batch.1).2 batch.2) (fun batch => Rooms.SlotTakenBy (Y _) hash (files batch.1).1 (files batch.1).2 batch.2) view
namespace Beside
variable (x : J.Secrets) (hash : Hash)
def bitsLeak := VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn (leak x)
def Accepted (view : ServiceView (J.keyedInterface.withBits SlotOpening)) : Prop := AcceptedAt (fun kit => (J.site kit).provider) (fun kit => (x kit).2) (fun kit => (x kit).1) (fun kit => (J.sets kit).outer) hash view.published view
def AcceptedSealed (view : ServiceView ((J.keyedInterface.also J.Seal).withBits SlotOpening)) : Prop :=
  AcceptedAt (fun kit => (J.site kit).provider) (fun kit => (x kit).2) (fun kit => (x kit).1) (fun kit => (J.sets kit).outerUnder (view.published.2.1 kit)) hash view.published.1 view
variable (formed : J.FormedOnce) (tables : J.Tables)
def bitsSimulator := (opensBehind (Proof.formedOfOnce formed) J.making.asExperimentStep (stamped J.own) J.ownStamps (fun _ => id) tables x).simulator
def sealedBitsSimulator (sealer) := (opensBehind (Proof.formedOfOnce formed) (makingAfter sealer) (fun y => stamped y.1 y.2) stampsUnder (fun y p => (p, y.1)) tables x).simulator
end Beside
namespace Ring
variable {J : Ring} (x : J.circle.Secrets)
def bitsLeak := VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn (Circle.leak x)
def Accepted (hash : Hash) (view : ServiceView (J.onceInterface.withBits SlotOpening)) : Prop := AcceptedAt (fun i => (J.site i).provider) (fun i => (x.own i).2) (fun i => (x.own i).1) (fun i => (J.site i).rooms.outer) hash view.published.1.1 view
def bitsSimulator (formed : J.FormedOnce) := (opensOnce formed x).simulator
end Ring

/-! ## Proofs -/
namespace Bits.Proof
section
variable (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights)
theorem fineAlone (b) : ∀ told ∈ (provider.leakWithBits safeguard weights b).support, told.1.2.Pairwise (· ≤ ·) := fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ numbers b
theorem fineLinked : ∀ b, ∀ told ∈ (provider.leakWithLinks safeguard weights b).support, InOrder told.1.2
  | ⟨none, _⟩, _, m => (PMF.mem_support_pure_iff ..).1 m ▸ nofun
  | ⟨some _, _⟩, _, m => (PMF.mem_support_pure_iff ..).1 m ▸ by rintro _ ⟨⟩; exact numbers _
theorem fewAlone : provider.limits.batches ≤ 2 ^ 30 ∧ provider.limits.queries ≤ 2 ^ 64 ∧ 2 ^ 30 ≤ provider.limits.parts := ⟨(min_le_right ..).trans (by norm_num), le_rfl, show 2 ^ 30 ≤ 2 ^ 64 by norm_num⟩
theorem priceAlone : (provider.limits.batches / 2 ^ 166 : ℝ≥0∞) ≤ 1 / 2 ^ 151 := by
  have : provider.limits.batches ≤ 2 ^ 15 := (min_le_right ..).trans (by norm_num)
  calc _ ≤ ((2 ^ 15 : ℕ) / 2 ^ 166 : ℝ≥0∞) := by gcongr
    _ = _ := by rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]; simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; norm_num
variable {provider safeguard weights}
theorem oneAt {member s a b} (u : s ∈ provider.score weights member) (x : setup.IsVerdict weights safeguard (s :: member.prompt) member.output a) (y : setup.IsVerdict weights safeguard (s :: member.prompt) member.output b) : a = b :=
  (Final.Proof.oneVerdict setup weights safeguard (by have := List.find?_some u; exact (of_decide_eq_true this).1)).unique x y
theorem openable {hash first view} (k : provider.OnceBatches safeguard weights hash first view) (m : first ∈ view.published.head?) :
    Openable fileOf (fun m f => some (m, f)) (provider.TakenBy safeguard weights setup.outer hash view.commitment view.published) (Provider.SlotTakenBy setup.outer hash view.commitment view.published) view := by
  rintro turn places file l e _ ⟨⟩ all p
  obtain ⟨evidence, reports, parts, each, members⟩ := k turn places file l e
  cases parts _ p
  refine ⟨?_, fun slot lt => let ⟨_, bits, u⟩ := each slot lt; let ⟨o, v, w⟩ := u.committed; ⟨first, m, o, v, bits, w⟩⟩
  rintro member ⟨slot, _ | client⟩ a _ ⟨⟩
  have g := members member slot _ a
  split at g; swap; · cases g
  obtain ⟨_, ⟨⟩, s, u, -, check, -, bits, -, right, own, opens, _, named, is⟩ := g
  cases oneAt u right is
  obtain ⟨o, v, w⟩ := Outer.takes check own opens fun _ => setup.allows
  exact ⟨(o, reports[slot]?), congrArg (Option.map _) v, first, m, s, u, bits.2, named, right, w⟩
theorem takenAlone (hash below view) (k : provider.OnceServed safeguard weights hash below) (shows : Bits.Shows () openingAt seatOf below view) : provider.Accepted safeguard weights hash view := by
  obtain ⟨first, m, -, -, k⟩ := k; obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [Provider.Accepted, a, b]; exact (openable k m).accepted Openable.seatsAlone shows
theorem takenLinked {budget} (hash below view) (k : provider.OnceServedWithLinks budget safeguard weights hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : provider.AcceptedWithLinks safeguard weights hash view := by
  obtain ⟨first, m, -, within, -, k⟩ := k; obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [Provider.AcceptedWithLinks, a, b]; exact (Openable.withLinks within (openable k m)).accepted Openable.seatsInTurn shows
theorem takenSealed {sealer} (hash below view) (k : UnderTheSeal (I := keyedBatches setup.Places) sealer (provider.OnceServedUnder · safeguard weights) hash below) (shows : Bits.Shows () openingAt seatOf below view) : provider.AcceptedSealed safeguard weights hash view := by
  obtain ⟨-, first, m, -, -, k⟩ := k; obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [Provider.AcceptedSealed, a, b]; exact Openable.accepted Openable.seatsAlone (k.openable m _ fun _ _ _ u _ _ => oneAt u) shows
theorem takenSealedLinked {sealer budget} (hash below view) (k : UnderTheSeal (I := keyedTurns setup.Places) sealer (provider.OnceServedWithLinksUnder budget · safeguard weights) hash below) (shows : Bits.Shows () openingAt seatInTurn below view) :
    provider.AcceptedSealedWithLinks safeguard weights hash view := by
  obtain ⟨-, first, m, -, within, -, k⟩ := k; obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [Provider.AcceptedSealedWithLinks, a, b]; exact Openable.accepted Openable.seatsInTurn (Openable.withLinks (v := below.without) within (k.openable m _ fun _ _ _ u _ _ => oneAt u)) shows
end
section
variable {provider : rooms.Provider} {budget : LinkBudget} {safeguard : rooms.Safeguard} {weights : rooms.Weights}
theorem fineRooms (b) : ∀ told ∈ (provider.leak safeguard weights b).support, InOrder told.1.2.2 := fun _ m => by
  rw [provider.leak_inParts] at m; cases (PMF.mem_support_pure_iff ..).1 m
  intro _ e; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact numbers _
theorem oneIn {room member s a b} (u : s ∈ provider.score weights room member) (x : (rooms.setup room).IsVerdict (weights.at room) (safeguard.at room) (s :: member.prompt) member.output a)
    (y : (rooms.setup room).IsVerdict (weights.at room) (safeguard.at room) (s :: member.prompt) member.output b) : a = b := (Final.Proof.oneVerdict _ _ _ (by have := List.find?_some u; exact (of_decide_eq_true this).1)).unique x y
theorem asRunBy {W S} {modes : Modes (rooms.Places × Tag) W S ℕ} {Y : Outer modes} {hash Opens view} (k : provider.AsRunBy budget safeguard weights hash Y Opens view) :
    Openable fileInTurn batchIn (provider.TakenBy safeguard weights Y hash view.commitment view.published) (Rooms.SlotTakenBy Y hash view.commitment view.published) view :=
  let ⟨_, m, _, within, _, k⟩ := k; Openable.withLinks within (k.openable m _ fun _ _ _ u _ _ => oneIn u)
theorem takenRooms (hash below view) (k : provider.OnceServed budget safeguard weights hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : provider.Accepted safeguard weights hash view := by
  obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [Rooms.Provider.Accepted, a, b]; exact (Openable.asRun (asRunBy k.1)).accepted Openable.seatsInTurn shows
theorem takenSealedRooms {sealer} (hash below view) (k : UnderTheSeal (I := rooms.keyedInterface) sealer (provider.OnceServedUnder · budget safeguard weights) hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : provider.AcceptedSealed safeguard weights hash view := by
  obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [Rooms.Provider.AcceptedSealed, a, b]; exact Openable.accepted Openable.seatsInTurn (Openable.asRun (v := below.without) (asRunBy k.2.1)) shows
end
theorem fineKits (x : J.Secrets) (b) : ∀ told ∈ (Beside.leak x b).support, InOrder told.1.2.2 := fun _ m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ fineRooms _ y m
theorem fineRing {J : Ring} (x : J.circle.Secrets) (b) : ∀ told ∈ (Circle.leak x b).support, InOrder told.1.2.2 := fun _ m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ fineRooms _ y m
theorem takenKits {x : J.Secrets} (hash below view) (k : Beside.OnceServed x hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : Beside.Accepted x hash view := by
  rw [Beside.Accepted, (Prod.mk.inj shows.1).2]; exact Openable.accepted Openable.seatsInTurn (Openable.asRun (Openable.all (v := asRun below) fun kit => asRunBy (k.1.1 kit))) shows
theorem takenSealedKits {x : J.Secrets} {sealer} (hash below view) (k : UnderTheSeal (I := J.keyedInterface) sealer (Beside.OnceServedUnder x) hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : Beside.AcceptedSealed x hash view := by
  rw [Beside.AcceptedSealed, (Prod.mk.inj shows.1).2]; exact Openable.accepted Openable.seatsInTurn (Openable.asRun (v := below.without) (Openable.all (v := asRun below.without) fun kit => asRunBy (k.2.1.1 kit))) shows
theorem takenRing {J : Ring} {x : J.circle.Secrets} (hash below view) (k : Ring.OnceServed x hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : Ring.Accepted x hash view := by
  rw [Ring.Accepted, (Prod.mk.inj shows.1).2]; exact Openable.accepted Openable.seatsInTurn (Openable.asRun (v := below) (Openable.all (v := ServiceView.without (I := (keyedTurns Unit).all fun i => Option (J.site i).rooms.Places) { asRun below with published := below.published.1 }) fun kit => asRunBy (k.1.1.1 kit))) shows
theorem _root_.VerifiableInference.ServesWithBits.mono {I A C ask piece seat service limits Served Taken simulator leak ε ε'} (k : @ServesWithBits I A C ask piece seat service limits Served Taken simulator leak ε) (le : ε ≤ ε') :
    ServesWithBits ask piece seat service limits Served Taken simulator leak ε' := ⟨k.1, k.2.mono' le⟩
end Bits.Proof
open Bits.Proof

/-! ## The statements -/
namespace Once
variable [Lifetime] (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) (safeguard : setup.Safeguard) (weights : setup.Weights)
include samePlans
/-- **4 and 5 with bits**, on one copy and with links. -/
theorem servesWithBits (routine : Routine setup provider.plans safeguard weights) :
    ServesWithBits () openingAt seatOf (provider.onceService routine) provider.limits (provider.OnceServed safeguard weights) (provider.Accepted safeguard weights)
      (standIn.bitsSimulator formed) (provider.bitsLeak safeguard weights) (keyedHidingError setup + 1 / 2 ^ 151) ∧
    ∀ budget, provider.Renews budget → ServesWithBits () openingAt seatInTurn (provider.onceServiceWithLinks routine budget) provider.limitsWithLinks (provider.OnceServedWithLinks budget safeguard weights) (provider.AcceptedWithLinks safeguard weights)
      (standIn.bitsSimulatorWithLinks formed budget) (provider.bitsLeakWithLinks safeguard weights) (keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166) :=
  have a := completeness formed provider safeguard weights routine; have b := zeroKnowledge formed standIn provider samePlans safeguard weights routine
  ⟨(serves _ (fineAlone provider safeguard weights) takenAlone ⟨a.1, b.1.2⟩ (fewAlone provider)).mono (add_le_add le_rfl (priceAlone provider)),
    fun budget renews => serves _ (fineLinked provider safeguard weights) takenLinked ⟨a.2 budget renews, (b.2 budget renews).1⟩ turns⟩
/-- **With a drawn routine and draws from keys.** -/
theorem drawnServesWithBits {count} (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) :
    (∀ keys, ServesWithBits () openingAt seatOf (provider.onceDrawn routines id keys) provider.limits (provider.OnceServed safeguard weights) (provider.Accepted safeguard weights)
      (standIn.bitsSimulator formed) (provider.bitsLeak safeguard weights) (keyedHidingError setup + (if keys.isSome then 1 / 2 ^ 165 else 0) + 1 / 2 ^ 151)) ∧
    ∀ budget, provider.Renews budget → ∀ keys, ServesWithBits () openingAt seatInTurn (provider.onceDrawnWithLinks routines budget keys) provider.limitsWithLinks (provider.OnceServedWithLinks budget safeguard weights) (provider.AcceptedWithLinks safeguard weights)
      (standIn.bitsSimulatorWithLinks formed budget) (provider.bitsLeakWithLinks safeguard weights) (keyedHidingErrorWithLinks setup + (if keys.isSome then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166) :=
  have k := drawn formed standIn provider samePlans routines
  ⟨fun keys => (serves _ (fineAlone provider safeguard weights) takenAlone (k.1 keys) (fewAlone provider)).mono (add_le_add le_rfl (priceAlone provider)),
    fun budget renews keys => serves _ (fineLinked provider safeguard weights) takenLinked (k.2 budget renews keys) turns⟩
/-- **For sealed files.** Whatever makes the bytes within 2^32 queries. -/
theorem servesSealedFilesWithBits (sealer : RandomizedOracleAlgorithm Seal) (few : sealer.QueryBound (2 ^ 32)) :
    let Alone service error := ServesWithBits (I := (keyedBatches setup.Places).also Seal) () openingAt seatOf service provider.limits (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedUnder · safeguard weights)) (provider.AcceptedSealed safeguard weights)
      (standIn.sealedBitsSimulator formed sealer) (provider.bitsLeak safeguard weights) (keyedHidingError setup + error + 1 / 2 ^ 151)
    let Linked budget service error := ServesWithBits (I := (keyedTurns setup.Places).also Seal) () openingAt seatInTurn service provider.limitsWithLinks (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedWithLinksUnder budget · safeguard weights))
      (provider.AcceptedSealedWithLinks safeguard weights) (standIn.sealedBitsSimulatorWithLinks formed sealer budget) (provider.bitsLeakWithLinks safeguard weights) (keyedHidingErrorWithLinks setup + error + Lifetime.turns / 2 ^ 166)
    (∀ routine : Routine setup provider.plans safeguard weights, Alone ((provider.sealedOnceAlone sealer routine).underRule endRule) 0 ∧ ∀ budget, provider.Renews budget → Linked budget ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) 0) ∧
    ∀ count (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights),
      (∀ keys, Alone (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceAlone sealer (routines i)) (if keys.isSome then 1 / 2 ^ 165 else 0)) ∧
      ∀ budget, provider.Renews budget → ∀ keys, Linked budget (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)) (if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨fun routine => have a := completenessForSealedFiles formed provider sealer routine; have b := zeroKnowledgeForSealedFiles formed provider standIn samePlans sealer few routine
    ⟨(serves _ (fineAlone provider safeguard weights) takenSealed ⟨a.1, b.1.2⟩ (fewAlone provider)).mono (add_le_add le_self_add (priceAlone provider)),
      fun budget renews => (serves _ (fineLinked provider safeguard weights) takenSealedLinked ⟨a.2 budget renews, b.2 budget renews⟩ turns).mono (add_le_add le_self_add le_rfl)⟩,
    fun _ routines => ⟨fun keys => (serves _ (fineAlone provider safeguard weights) takenSealed (sealed_drawnRoutine_servesOnce formed provider standIn samePlans sealer few routines keys) (fewAlone provider)).mono (add_le_add le_rfl (priceAlone provider)),
      fun budget renews keys => serves _ (fineLinked provider safeguard weights) takenSealedLinked (sealed_drawnRoutine_serves formed provider standIn samePlans sealer few routines budget renews keys) turns⟩⟩
end Once
/-- **For rooms**, with a routine that is fixed or drawn. -/
theorem Rooms.Once.routinesServeWithBits [Lifetime] (formed : rooms.FormedOnce) (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) (budget) (renews : provider.Renews budget) {safeguard weights} :
    let Serves service error := ServesWithBits () openingAt seatInTurn service provider.limits (provider.OnceServed budget safeguard weights) (provider.Accepted safeguard weights) (other.bitsSimulator formed budget) (provider.bitsLeak safeguard weights) (error + Lifetime.turns / 2 ^ 166)
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine → Serves (provider.onceService routine budget) error) ∧
    ∀ count (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) →
      Serves (provider.onceDrawn routines budget keys) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := routinesServe formed provider other same budget renews (safeguard := safeguard) (weights := weights)
  ⟨fun routine picks => serves _ fineRooms takenRooms (k.1 routine picks) turns, fun n routines keys picks => serves _ fineRooms takenRooms (k.2 n routines keys picks) turns⟩
/-- **For sealed rooms.** -/
theorem Rooms.Once.sealed_routinesServeWithBits [Lifetime] (formed : rooms.FormedOnce) (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) (budget) (renews : provider.Renews budget) {safeguard weights}
    (sealer : RandomizedOracleAlgorithm rooms.Seal) (few : sealer.QueryBound (2 ^ 32)) :
    let Serves service error := ServesWithBits (I := rooms.keyedInterface.also rooms.Seal) () openingAt seatInTurn service provider.limits (UnderTheSeal (sealer.underRule endRule) (provider.OnceServedUnder · budget safeguard weights))
      (provider.AcceptedSealed safeguard weights) (other.sealedBitsSimulator formed sealer budget) (provider.bitsLeak safeguard weights) (error + Lifetime.turns / 2 ^ 166)
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine → Serves ((provider.sealedOnceRenewing sealer budget routine).underRule endRule) error) ∧
    ∀ count (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) keys, (∀ i, provider.PicksBy (routines i)) →
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun i => provider.sealedOnceRenewing sealer budget (routines i)) (error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := sealed_routinesServe formed provider other same budget renews (safeguard := safeguard) (weights := weights) sealer few
  ⟨fun routine picks => serves _ fineRooms takenSealedRooms (k.1 routine picks) turns, fun n routines keys picks => serves _ fineRooms takenSealedRooms (k.2 n routines keys picks) turns⟩
namespace Beside
variable [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets}
include room
/-- **For kits on one commitment to the weights.** -/
theorem routinesServeWithBits :
    let Serves service error := ServesWithBits (I := J.keyedInterface) () openingAt seatInTurn service J.limits (OnceServed (J := J.runBy others) x) (Accepted (J := J.runBy others) x)
      (bitsSimulator standIn.secrets formed standIn.tables) (bitsLeak (J := J.runBy others) x) (error + Lifetime.turns / 2 ^ 166)
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Serves routines.onceService J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruled) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := onceRoutinesServe (others := others) (x := x) formed room standIn
  ⟨fun routines fit => serves _ (fineKits (J := J.runBy others) x) (takenKits (J := J.runBy others)) (k.1 routines fit) turns, fun n routines fit keys => serves _ (fineKits (J := J.runBy others) x) (takenKits (J := J.runBy others)) (k.2 n routines fit keys) turns⟩
/-- **For sealed kits.** -/
theorem routinesServeSealedFilesWithBits (sealer : RandomizedOracleAlgorithm J.Seal) (few : sealer.QueryBound (2 ^ 32)) :
    let Serves service error := ServesWithBits (I := J.keyedInterface.also J.Seal) () openingAt seatInTurn service J.limits (UnderTheSeal (sealer.underRule endRule) (OnceServedUnder (J := J.runBy others) x)) (AcceptedSealed (J := J.runBy others) x)
      (sealedBitsSimulator standIn.secrets formed standIn.tables sealer) (bitsLeak (J := J.runBy others) x) (error + Lifetime.turns / 2 ^ 166)
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Serves (routines.sealedOnceService sealer) J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).sealedOnceUnruled sealer) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := onceRoutinesServeSealedFiles (others := others) (x := x) formed room standIn sealer few
  ⟨fun routines fit => serves _ (fineKits (J := J.runBy others) x) (takenSealedKits (J := J.runBy others)) (k.1 routines fit) turns, fun n routines fit keys => serves _ (fineKits (J := J.runBy others) x) (takenSealedKits (J := J.runBy others)) (k.2 n routines fit keys) turns⟩
end Beside
/-- **For kits under roots**, with rules of one's own, fixed or drawn. -/
theorem Ring.rulesServeWithBits {J : Ring} [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets} :
    let Serves service error := ServesWithBits (I := J.onceInterface) () Compiler.openingAt seatInTurn service J.circle.limits (Ring.OnceServed x :) (Ring.Accepted x :) (Ring.bitsSimulator standIn formed) (Ring.bitsLeak x :) (error + Lifetime.turns / 2 ^ 166)
    (∀ rules : Ring.Rules x, Serves rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Ring.Rules x) keys, Serves (Ring.onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := Ring.rulesServeOnce (x := x) formed room quiet stands
  ⟨fun rules => serves _ (fineRing x) (takenRing (x := x)) (k.1 rules) turns, fun n rules keys => serves _ (fineRing x) (takenRing (x := x)) (k.2 n rules keys) turns⟩
end KL.Final
