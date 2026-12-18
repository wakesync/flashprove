-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsSealed.lean: the simulators of 5 under keys can open slot by slot, for a setup, rooms, kits and rings. After KL/FinalOnceShown. -/
import KL.BitsCores
import KL.FinalRingOnceShown
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve.Compiler
variable {M P F : Type}
/-- The opening of a slot, with the bits that the provider names beside it. -/
abbrev SlotOpening : Type := Bytes × Option ℕ
/-- Services on one copy and with links, before openings are handed out. -/
abbrev alone (M P F : Type) : Interface := ⟨M, P, F, ℕ × Option Bytes, Unit, ProofFiles × List Bytes × List ℕ⟩
abbrev inTurns (M P F : Type) : Interface := ⟨M, P, F, Option (ℕ × Option Bytes), Unit, ProofFiles × List Bytes × List ℕ⟩
/-- **The service with bits** (Service.withBits), on one copy and with links. -/
abbrev Service.handsBits (service : Service (alone M P F)) : Service ((alone M P F).withBits SlotOpening) := service.withBits () openingAt seatOf
abbrev Service.handsBitsInTurns (service : Service (inTurns M P F)) : Service ((inTurns M P F).withBits SlotOpening) := service.withBits () openingAt seatInTurn
end VerifiableInference
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference
abbrev SealedAlone {M P F A : Type} (S : ServiceSimulator (alone M P F) A (List ℕ)) (told : A → List Bool × List ℕ) := Sealed S () openingAt seatOf (fun a => (told a).2.Pairwise (· ≤ ·)) (fun a => servedSlots (some (told a))) bitsAt (2 ^ 24)
abbrev SealedInTurns {M P F A : Type} (S : ServiceSimulator (inTurns M P F) A (Option (List ℕ))) (told : A → Option (List Bool × List ℕ)) := Sealed S () openingAt seatInTurn (fun a => InOrder (told a)) (fun a => servedSlots (told a)) bitsInTurn (2 ^ 24)
/-- The price of handing out openings: t / 2^166 over t turns. -/
theorem bitsPrice {t : ℕ} (few : t ≤ 2 ^ 30) : ((2 ^ 64 + t * (2 ^ 24 + 2 ^ 24) : ℕ) * ((t * (2 ^ 24 + 2 ^ 24) : ℕ) * (1 / 256 ^ 32)) : ℝ≥0∞) ≤ t / 2 ^ 166 := by
  calc _ ≤ ((2 ^ 65 : ℕ) * ((t * 2 ^ 25 : ℕ) * (1 / 256 ^ 32)) : ℝ≥0∞) := by gcongr <;> omega
    _ = _ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; push_cast; ring
namespace Bits.Proof
open Keyed.Proof Once.Proof
theorem fewer {α : Type} : ∀ {a : RandomizedOracleAlgorithm α}, a.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) → a.AsksOnly (¬ HasUse [24, 26] ·)
  | .done _, _ => trivial
  | .query .., k => ⟨fun ⟨u, m, e⟩ => k.1 ⟨u, List.mem_append_right [6, 23] m, e⟩, fun d => fewer (k.2 d)⟩
  | .sample .., k => fun d => fewer (k d)
theorem always_step {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → β} (v : ∀ x, P x → Q (f x)) : ∀ {a : DeterministicOracleAlgorithm α}, a.asExperimentStep.Always P → (a.bind fun x => .done (f x)).asExperimentStep.Always Q
  | .done _, k => v _ k
  | .query .., k => fun d => always_step v (k d)
/-- The added programs leave the clients' packages as they are. -/
abbrev Spare {I : Interface} {M P F : Type} (R : Recast I M P F) : Prop := ∀ k m f, (R.file k m f).asExperimentStep.Always fun z => ∀ p, z.2 p = p
theorem spareStamped {Mode W S V M R} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (N named z) : Spare (X.stamped (M := M) N named R z) :=
  fun k m f => always_step (P := fun y => ∀ p, y.2 p = p) (a := (X.recast N named R).file k.1 m f) (fun _ k => k) (always_step (fun _ _ _ => rfl) (always_any _))
theorem Spare.withLinks {I : Interface} {M P F : Type} {R : Recast I M P F} (k : Spare R) (L) : Spare (R.withLinks L)
  | _, some _, some (.inl _) => always_step (fun _ k p => by cases p; exacts [rfl, congrArg some (k _)]) (k ..) | _, none, _ | _, some _, none | _, some _, some (.inr _) => fun _ => rfl
theorem leaves {I : Interface} {M P F X : Type} {R : Recast I M P F} {piece : I.Part → ℕ → Option X} {seat} (blind : Blind R) (spare : Spare R) (part : ∀ f p, piece (R.part f p) = piece p) : R.Leaves piece seat :=
  ⟨fun k m f => ⟨fewer (blind k m f), by
    have mono {α} {P Q : α → Prop} (v : ∀ x, P x → Q x) : ∀ {a : RandomizedOracleAlgorithm α}, a.Always P → a.Always Q := fun {a} => by
      induction a; exact v _; all_goals (rename_i ih; exact fun k d => ih d (k d))
    exact mono (fun _ e p => congrArg seat (e p)) (spare k m f)⟩, part⟩
theorem partKept : ∀ f p, openingAt (Beside.keyedPart f p) = openingAt p | some (.inl _), _ | some (.inr _), _ | none, _ => rfl
def classes {M P F} {S : ServiceSimulator (alone M P F) (List Bool × List ℕ) (List ℕ)} (g : SealedAlone S id) : SealedAlone (toldClasses S) fun a => (a.1.map Option.isSome, a.2) :=
  g.via (batch := (toldClasses S).batch) g.start fun _ _ _ => ⟨_, _, _, id, fun _ => (PMF.map_id _).symm, fun k => ⟨k, List.Subset.refl _⟩⟩
end Bits.Proof
open Bits.Proof Keyed.Proof Once.Proof
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside} {P : Type}
section
variable (formed : setup.Formed) (provider : Provider setup) (step : Stamping Seal setup.Places) (kept : step.Made → List ProofFiles → P)
theorem Provider.fewSlots (provider : Provider setup) : setup.kernel.slots ≤ 2 ^ 24 := (Klv.honest_plain (S := setup.kernel) (Final.Proof.planned provider) rfl rfl rfl).2.2.2.2.1
def Provider.opensBelow : SealedAlone ((Setup.addingBehind step kept).simulator (provider.bareSimulatorBehind step)) id :=
  Sealed.recast (Sealed.after fun made table => Bits.alone (provider.taggedUnder (step.bytes made) provider.tables setup.kernel.forest) (fun _ => provider.fewSlots) table) (R := Setup.addingBehind step kept) (leaves (blindBehind fun _ => blindStamped (blindUnder formed _) _) (fun k => by exact spareStamped _ _ _ _ k.2) fun _ _ => rfl)
def Provider.opensBehind : SealedAlone (provider.simulatorBehind step kept) fun a => (a.1.map Option.isSome, a.2) := classes (provider.opensBelow formed step kept)
def Provider.opensBelowWithLinks (budget) : SealedInTurns ((Setup.addingBehindLinked step kept).simulator (ServiceSimulator.after step.run fun made table =>
    ((provider.taggedUnder (step.bytes made) provider.tables provider.trees).linkingSimulator (provider.renewingUnder (step.bytes made) provider.tables provider.trees) table).within budget)) id :=
  Sealed.recast (Sealed.after fun made table => Bits.linked (provider.taggedUnder (step.bytes made) provider.tables provider.trees) _ table budget fun _ => provider.fewSlots) (R := Setup.addingBehindLinked step kept)
    (leaves (blindBehind fun _ => (blindStamped (blindUnder formed _) _).withLinks _) (fun k => (spareStamped _ _ _ _).withLinks _ k.2) fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl)
def Provider.opensWithLinksBehind (budget) : SealedInTurns (provider.simulatorWithLinksBehind step kept budget) (·.2) := (provider.opensBelowWithLinks formed step kept budget).graded _
end
section
variable (formed : rooms.Formed) (staff : rooms.Staff) (step : Stamping rooms.Seal rooms.Places) (kept : step.Made → List ProofFiles → P) (budget : LinkBudget)
theorem Rooms.Staff.fewSlots (room) : (staff.tagged.best.room room).slots ≤ 2 ^ 24 := (((Rooms.Proof.steady staff).1.1.1 [] staff.blank).small.2 room).1.1.2
def Rooms.Staff.opensBelowAlone : SealedAlone ((Rooms.addingBehind step kept).simulator (ServiceSimulator.after step.run fun made table => (staff.aloneUnder (step.bytes made)).simulator table)) id :=
  Sealed.recast (Sealed.after fun made table => Bits.alone (staff.aloneUnder (step.bytes made)) (fun m => staff.fewSlots m.1) table) (R := Rooms.addingBehind step kept) (leaves (blindBehind fun _ => blindStamped (blindRoomsUnder formed _) _) (fun k => by exact spareStamped _ _ _ _ k.2) fun _ _ => rfl)
def Rooms.Staff.opensBelow : SealedInTurns ((Rooms.addingBehindLinked step kept).simulator
    (ServiceSimulator.after (I := turnsAt staff.tagged.Mode) step.run fun made => Cards.Rooms.simulatorUnder staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (step.bytes made)))) id :=
  Sealed.recast (Sealed.after (I := turnsAt staff.tagged.Mode) fun made table => Bits.linked (Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesTagged (step.bytes made))) _ table budget fun m => staff.fewSlots m.1) (R := Rooms.addingBehindLinked step kept)
    (leaves (blindBehind fun _ => (blindStamped (blindRoomsUnder formed _) _).withLinks _) (fun k => (spareStamped _ _ _ _).withLinks _ k.2) fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl)
def Rooms.Staff.opensBehind : SealedInTurns (staff.simulatorBehind step kept budget) (·.2.2) := ((staff.opensBelow formed step kept budget).graded _).routed
end
theorem Bits.Proof.fleetSlots (F : Fleet HashCore.F128.p128) (blank) (few : ∀ i r, ((F.C i).best.room r).slots ≤ 2 ^ 24) (e) : ∀ m, (((F.sites blank).life e).Q m).slots ≤ 2 ^ 24 := by
  simp only [Fleet.sites]; generalize ((F.split e).2.1 != 0) = link
  cases link <;> exact fun m => few _ m.1
section
variable (formed : J.Formed) {X : Type} (first : RandomizedOracleAlgorithm X) (bytes : X → J.Seal) (z : X → J.Stamps) (kept : X → J.interface.Published → P) (tables : J.Tables) (standIn : J.Secrets)
def Beside.opensBelow : SealedInTurns ((Beside.behind bytes z kept).simulator (Beside.belowBehind first bytes tables standIn)) id :=
  (Sealed.after (I := J.taggedFace) fun y table => have few := fleetSlots (Beside.taggedFleetUnder tables (bytes y)) standIn fun i : Fin (J.last + 1) => (Beside.staff tables i).fewSlots
    ((sites _ few).sealedFrom (sites_start _ few) table).kept).recast (R := Beside.behind bytes z kept) (leaves (blindBehind fun _ => blindKits formed _ _) (fun k m => (spareStamped _ _ _ _).withLinks _ (k.2 m.1) m.2) partKept)
def Beside.opensBehind : SealedInTurns (Beside.simulatorBehind first bytes z kept tables standIn) (·.2.2) := ((Beside.opensBelow formed first bytes z kept tables standIn).graded _).routed
end
namespace Ring
variable {J : Ring}
def laidAt (t : J.Tags) (standIn : J.circle.Secrets) (more) : Laid (programAt t standIn more) () Compiler.openingAt seatInTurn InOrder servedSlots bitsInTurn (2 ^ 24) :=
  joint _ (fleetSlots (fleetAt t) standIn.own fun i : Fin J.n => (J.staff i).fewSlots) _ _
theorem laidAt_starts (t : J.Tags) (standIn : J.circle.Secrets) (more) : (laidAt t standIn more).Starts := joint_start ..
theorem spare (made : J.Made) : Spare (stamping made) := fun k m => (spareStamped _ _ _ _).withLinks _ (k m.1) m.2
def opensOver (formed : J.FormedOnce) {program : J.Tags → Star.Program J.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ))} (g : ∀ t, SealedInTurns (program t).simulator id) : SealedInTurns (simulatorOnce program) (·.2.2) :=
  (((Sealed.ahead (I := J.taggedFace) fun _ => (g _).kept).recast (R := J.addingOnce) (leaves (blindBehind (R := stamping) (Once.blind formed)) (fun k => spare k.1 k.2) partKept)).graded _).routed
def opensOnce (formed : J.FormedOnce) (standIn : J.circle.Secrets) : SealedInTurns (onceSimulator standIn) (·.2.2) := opensOver formed fun t => (laidAt t standIn _).sealed (laidAt_starts ..)
end Ring
end KL.Final
