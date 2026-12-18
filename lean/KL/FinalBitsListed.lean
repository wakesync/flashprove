-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsListed.lean: lemmas in the older game of a service (KL/FinalOlder). 4 with bits where the files list all scores: the verifier accepts each served request whose temperature they take. -/
import KL.FinalBits
noncomputable section
open scoped Classical
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference OnRequest
variable {Mode W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (allows : Mode → List Token → Bool) (score : Mode → ClientRequest → Option ℕ) (Right : Mode → List Token → List Token → ℕ → Prop)
  (hash : Hash) (commitment : Commitment) (published : List ProofFiles) (batch : Mode × (sealedProofs Mode Tag ℕ).BatchFile)
/-- **The verifier accepts the request** with its score and with the bits that are named beside the opening, and these are right. -/
def Accepts (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop := ∃ first ∈ published.head?, ∃ scoreClass ∈ score batch.1 member, ∃ bits ∈ given.2, let prompt := scoreClass :: member.prompt
  Right batch.1 prompt member.output bits ∧ (((Y.verifier allows).underRule endRule).verify (commitment, first.safeguardCommitment) ⟨prompt, member.output, bits⟩
    (Y.inner.proofOf first batch.1 batch.2.1 { batch.2.2.1 with client }, given.1)).evaluate hash = true
variable {Y allows score Right hash commitment published batch}
theorem Takes.accepts {member client given} (k : Y.Takes allows score Right hash commitment published batch member client given) (listed : ∀ scoreClass ∈ score batch.1 member, allows batch.1 (scoreClass :: member.prompt)) :
    Y.Accepts allows score Right hash commitment published batch member client given := let ⟨first, a, s, b, bits, c, right, yes⟩ := k; ⟨first, a, s, b, bits, c, right, yes (listed s b)⟩
end KL.Paths.Outer
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
/-- The files list all 42 scores. -/
def PublicFiles.ListsAll (files : PublicFiles) : Prop := ∀ score < 42, files.schedules.scores.testBit score
/-- The files take the request's temperature. -/
def PublicFiles.TakesTemperature (files : PublicFiles) (member : ClientRequest) : Prop := (Ends.request (0 :: member.prompt) member.output).temperature ≤ files.schedules.hottest
theorem Bits.Proof.allowed {files : PublicFiles} (all : files.ListsAll) {member} (cool : files.TakesTemperature member) {n} {p : ℕ → Bool} : ∀ score ∈ ((List.range 42).rotate n).find? p, files.allows (score :: member.prompt) := fun score m =>
  Bool.and_eq_true_iff.2 ⟨all score (List.mem_range.1 (List.mem_rotate.1 (List.mem_of_find?_eq_some m))), decide_eq_true cool⟩
theorem Bits.Proof.acceptedIf {M P F K Z : Type} {file : K → Option (ℕ × Bytes)} {pick : M → F → Option Z} {T T' slot view} (k : Accepted (P := P) file pick T slot view) (imp : ∀ z m c o, T z m c o → T' z m c o) : Accepted file pick T' slot view :=
  fun turn mode shared packages e batch p => (k turn mode shared packages e batch p).imp_left fun u member package opening m own o => let ⟨g, a, b⟩ := u member package opening m own o; ⟨g, a, imp _ _ _ _ b⟩
open Bits.Proof
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside}

/-! ## What is accepted: each served request whose temperature the files take, and each asked slot -/
namespace Provider
variable (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) (hash : Hash)
abbrev AcceptedBy (commitment : Commitment) (published : List ProofFiles) (batch : setup.Places × (keyedBatches Unit).BatchFile) (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop := setup.TakesTemperature member →
  setup.outer.Accepts (fun _ => setup.allows) (fun _ => provider.score weights) (fun _ => setup.IsVerdict weights safeguard) hash commitment published batch member client given
def AllAccepted (view : ServiceView ((keyedBatches setup.Places).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileOf (fun places file => some (places, file)) (provider.AcceptedBy safeguard weights hash view.commitment view.published) (SlotTakenBy setup.outer hash view.commitment view.published) view
def AllAcceptedWithLinks (view : ServiceView ((keyedTurns setup.Places).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileInTurn batchIn (provider.AcceptedBy safeguard weights hash view.commitment view.published) (SlotTakenBy setup.outer hash view.commitment view.published) view
end Provider
namespace Rooms.Provider
variable (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (hash : Hash)
abbrev AcceptedBy (commitment : Commitment) (published : List ProofFiles) (batch : rooms.Places × (keyedBatches Unit).BatchFile) (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop := (rooms.setup batch.1.1).TakesTemperature member →
  rooms.outer.Accepts (fun places => (rooms.setup places.1).allows) (provider.score weights ·.1) (fun places => (rooms.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1)) hash commitment published batch member client given
/-- At the room that ran. -/
def AllAccepted (view : ServiceView (rooms.keyedInterface.withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (provider.AcceptedBy safeguard weights hash view.commitment view.published) (SlotTakenBy rooms.outer hash view.commitment view.published) view
end Rooms.Provider
/-- Each batch at the kit and room that ran, by this kit's verifier and files. -/
def AllAcceptedAt {n} {kinds : Fin n → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (provider : ∀ kit, (sets kit).Provider) (safeguard : ∀ kit, (sets kit).Safeguard) (weights : ∀ kit, (sets kit).Weights) (hash : Hash)
    (files : Fin n → Commitment × List ProofFiles) {M P} (view : ServiceView ((inTurns M P ((Σ kit, Option (sets kit).Places) × (keyedTurns Unit).BatchFile)).withBits SlotOpening)) : Prop :=
  Accepted (Z := Σ kit, (sets kit).Places × (keyedBatches Unit).BatchFile) fileInTurn (fun _ file => (batchIn file.1.2 file.2).map (⟨file.1.1, ·⟩))
    (fun batch => (provider _).AcceptedBy (safeguard _) (weights _) hash (files batch.1).1 (files batch.1).2 batch.2) (fun batch => Rooms.SlotTakenBy (sets _).outer hash (files batch.1).1 (files batch.1).2 batch.2) view

/-! ## The statements -/
/-- **4 where all scores are listed**, on one copy and with links. -/
theorem Once.acceptsWhereAllListed [Lifetime] (formed : setup.FormedOnce) (all : setup.ListsAll) (provider : Provider setup) (safeguard weights) (routine : Routine setup provider.plans safeguard weights) :
    HoldsInEveryRun (provider.onceService routine).handsBits provider.limits (provider.AllAccepted safeguard weights) ∧
    ∀ budget, provider.Renews budget → HoldsInEveryRun (provider.onceServiceWithLinks routine budget).handsBitsInTurns provider.limitsWithLinks (provider.AllAcceptedWithLinks safeguard weights) :=
  have k := servesWithBits formed provider provider rfl safeguard weights routine
  ⟨fun run h view seen => acceptedIf (k.1.1 run h view seen).1 fun _ _ _ _ t cool => t.accepts (allowed all cool),
    fun budget renews run h view seen => acceptedIf ((k.2 budget renews).1 run h view seen).1 fun _ _ _ _ t cool => t.accepts (allowed all cool)⟩
/-- **For rooms.** -/
theorem Rooms.Once.acceptsWhereAllListed [Lifetime] (formed : rooms.FormedOnce) (all : ∀ room, (rooms.setup room).ListsAll) (provider : rooms.Provider) (budget) (renews : provider.Renews budget) {safeguard weights}
    (routine : Routine provider.toStaff safeguard weights) (picks : provider.PicksBy routine) : HoldsInEveryRun (Service.handsBitsInTurns (provider.onceService routine budget)) provider.limits (provider.AllAccepted safeguard weights) :=
  fun run h view seen => acceptedIf (((routinesServeWithBits formed provider provider.toStaff rfl budget renews).1 routine picks).1 run h view seen).1 fun _ _ _ _ t cool => t.accepts (allowed (all _) cool)
/-- **For kits on one commitment to the weights.** -/
theorem Beside.acceptsWhereAllListed [Lifetime] (formed : J.FormedOnce) (all : ∀ kit room, ((J.sets kit).setup room).ListsAll) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets}
    (routines : Routines (J := J.runBy others) x) (fit : routines.Fit) : HoldsInEveryRun (I := J.keyedInterface.withBits SlotOpening) (Service.handsBitsInTurns routines.onceService) J.limits fun hash view =>
      AllAcceptedAt (fun kit => ((J.runBy others).site kit).provider) (fun kit => (x kit).2) (fun kit => (x kit).1) hash view.published view :=
  fun run h view seen => acceptedIf (((routinesServeWithBits formed room standIn).1 routines fit).1 run h view seen).1 fun _ _ _ _ t cool => t.accepts (allowed (all _ _) cool)
/-- **For kits under roots.** -/
theorem Ring.acceptsWhereAllListed {J : Ring} [Lifetime] (formed : J.FormedOnce) (all : ∀ i room, ((J.site i).rooms.setup room).ListsAll) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn)
    {other : J.Other} {x : (J.runBy other).circle.Secrets} (rules : Ring.Rules x) : HoldsInEveryRun (I := J.onceInterface.withBits SlotOpening) (Service.handsBitsInTurns rules.onceService) J.circle.limits fun hash view =>
      AllAcceptedAt (fun i => ((J.runBy other).site i).provider) (fun i => (x.own i).2) (fun i => (x.own i).1) hash view.published.1.1 view :=
  fun run h view seen => acceptedIf (((rulesServeWithBits formed room quiet stands).1 rules).1 run h view seen).1 fun _ _ _ _ t cool => t.accepts (allowed (all _ _) cool)
end KL.Final
