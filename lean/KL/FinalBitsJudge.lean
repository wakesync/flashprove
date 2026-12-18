-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsJudge.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for a judge that hands each served client the opening of its bits. After KL/FinalBits. -/
import KL.FinalBitsAlike
import KL.FinalOnceJudgeServe
import KL.FinalRequestAny
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof Keyed.Proof Once.Proof
namespace Judge
variable {judge : Judge} (safeguard : judge.Safeguard) (weights : judge.Weights)
/-- **The leak**: which corrupted clients are served, their numbers and bits, and the bits of a slot when it is asked. -/
def bitsLeak := VerifiableInference.bitsLeak (fun told => servedSlots (some told)) bitsAt (Provider.leakWithBits safeguard weights)
def bitsLeakWithLinks := VerifiableInference.bitsLeak servedSlots bitsInTurn (leakWithLinks (Provider.leakWithBits safeguard weights))
variable (hash : Hash)
section
variable (commitment : Commitment) (published : List ProofFiles) (batch : Unit × (keyedBatches Unit).BatchFile)
/-- **The judge's verifier accepts the request with the bits that were named**, if the files allow its score and temperature, and the bits are right. -/
def Takes (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop := ∃ first ∈ published.head?, ∃ bits ∈ given.2, judge.IsReading weights safeguard member.prompt member.output ((), bits) ∧
  (judge.allows member.prompt → (judge.requestVerifier.verify (commitment, first.safeguardCommitment) ⟨member.prompt, member.output, bits⟩ (judge.outer.inner.proofOf first () batch.2.1 { batch.2.2.1 with client }, given.1)).evaluate hash = true)
abbrev TakesSlot (judge : Judge) := judge.outer.TakesSlot (fun _ => judge.schedules.slots) hash commitment published batch
end
/-- Each served request is accepted with its bits, and each asked slot as a committed request. -/
def Accepted (view : ServiceView ((keyedBatches Unit).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileOf (fun mode file => some (mode, file)) (Takes safeguard weights hash view.commitment view.published) (judge.TakesSlot hash view.commitment view.published) view
def AcceptedWithLinks (view : ServiceView ((keyedTurns Unit).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileInTurn batchIn (Takes safeguard weights hash view.commitment view.published) (judge.TakesSlot hash view.commitment view.published) view
namespace Provider
variable (provider : judge.Provider) (formed : judge.FormedOnce)
include provider in
theorem fewSlots : judge.schedules.slots ≤ 2 ^ 24 := (Klv.honest_plain (S := judge.kernel) (Bool.and_eq_true_iff.1 provider.accepted).1 rfl rfl rfl).2.2.2.2.1
def opensAlone : SealedAlone provider.onceSimulatorAlone id :=
  Sealed.recast (Sealed.after fun made table => Bits.alone (stampedProvers provider.plans provider.tables judge.kernel.forest made) (fun _ => provider.fewSlots) table) (R := judge.addingOnce)
    (leaves (blindBehind fun _ => blindStamped (fun _ _ _ => blind_then (blind_then (Proof.pasteAsksAt formed ..))) _) (fun k => by exact spareStamped _ _ _ _ k.2) fun _ _ => rfl)
def opensWithLinks (budget) : SealedInTurns (provider.onceSimulator budget) id :=
  Sealed.recast (Sealed.after fun made table => Bits.linked (stampedProvers provider.plans provider.tables provider.trees made) _ table budget fun _ => provider.fewSlots) (R := judge.addingOnceLinked)
    (leaves (blindBehind fun _ => (blindStamped (fun _ _ _ => blind_then (blind_then (Proof.pasteAsksAt formed ..))) _).withLinks _) (fun k => (spareStamped _ _ _ _).withLinks _ k.2) fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl)
/-- **The simulators**: those of the service below, which open a slot when they are told its bits. -/
def bitsSimulator := (provider.opensAlone formed).simulator
def bitsSimulatorWithLinks (budget) := (provider.opensWithLinks formed budget).simulator
end Provider
namespace Proof
theorem fineAlone (b) : ∀ told ∈ (Provider.leakWithBits safeguard weights b).support, told.1.2.Pairwise (· ≤ ·) := fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ numbers b
theorem fineLinked : ∀ b, ∀ told ∈ (leakWithLinks (Provider.leakWithBits safeguard weights) b).support, InOrder told.1
  | ⟨none, _⟩, _, m => (PMF.mem_support_pure_iff ..).1 m ▸ nofun
  | ⟨some _, _⟩, _, m => let ⟨y, u, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ by rintro _ ⟨⟩; exact fineAlone _ _ _ y u
variable {safeguard weights hash}
theorem oneReading {member : ClientRequest} {a b} (asked : judge.Asked member) (x : judge.IsReading weights safeguard member.prompt member.output a) (y : judge.IsReading weights safeguard member.prompt member.output b) : a.2 = b.2 := by
  obtain ⟨⟨-, -, long, room⟩, -⟩ := asked; obtain ⟨_, p, o⟩ := member
  replace long : judge.settings.length < p.length - 10 := long
  replace room : (p.drop 10).take judge.settings.length = _ := (List.take_append_of_le_length (by simp; omega)).symm.trans room
  have ten : (p.take 10).length = 10 := List.length_take_of_le (by omega)
  have e : p = judge.settings.asked judge.schedules (p.take 10 ++ (p.drop 10).drop judge.settings.length) := by
    rw [Says.Judging.asked, Behind.joined, List.take_left' ten, List.drop_left' ten, ← room, List.append_assoc, List.take_append_drop, List.take_append_drop]
  obtain ⟨-, _, u, _, v, -, _, w, c⟩ := (x _ (by simp; omega) e).2.2.2; obtain ⟨-, _, u', _, v', -, _, w', c'⟩ := (y _ (by simp; omega) e).2.2.2
  cases Option.mem_unique u u'; cases Option.mem_unique v v'; cases Option.mem_unique w w'; exact c.trans c'.symm
theorem openable {first} {view : ServiceView (keyedBatches Unit)} (k : Provider.OnceBatches safeguard weights hash first view) (m : first ∈ view.published.head?) :
    Openable fileOf (fun mode file => some (mode, file)) (Takes safeguard weights hash view.commitment view.published) (judge.TakesSlot hash view.commitment view.published) view := by
  rintro turn ⟨⟩ file l e _ ⟨⟩ all p
  obtain ⟨evidence, reports, parts, each, members⟩ := k turn file l e
  cases parts _ p
  refine ⟨?_, fun slot lt => let ⟨_, bits, u⟩ := each slot lt; let ⟨o, v, w⟩ := u.committed; ⟨first, m, o, v, bits, w⟩⟩
  rintro member ⟨slot, _ | client⟩ a _ ⟨⟩
  have g := members member slot _ a
  split at g; swap; · cases g
  obtain ⟨_, ⟨⟩, check, -, reading, -, right, own, opens, _, named, is⟩ := g
  cases oneReading ‹_› right is
  obtain ⟨o, v, w⟩ := Outer.takes check own opens fun _ => judge.allows
  exact ⟨(o, reports[slot]?), congrArg (Option.map _) v, first, m, reading.2, named, right, w⟩
theorem openableLinked {budget view} (k : Provider.OnceServed budget safeguard weights hash view) :
    Openable fileInTurn batchIn (Takes safeguard weights hash view.commitment view.published) (judge.TakesSlot hash view.commitment view.published) view :=
  let ⟨_, m, _, within, _, k⟩ := k; Openable.withLinks within (openable k m)
theorem takenAlone (hash below view) (k : Provider.OnceServedAlone safeguard weights hash below) (shows : Compiler.Bits.Shows () openingAt seatOf below view) : Accepted safeguard weights hash view := by
  obtain ⟨first, m, -, -, k⟩ := k; obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [Accepted, a, b]; exact (openable k m).accepted Openable.seatsAlone shows
theorem takenLinked {budget} (hash below view) (k : Provider.OnceServed budget safeguard weights hash below) (shows : Compiler.Bits.Shows () openingAt seatInTurn below view) : AcceptedWithLinks safeguard weights hash view := by
  obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [AcceptedWithLinks, a, b]; exact (openableLinked k).accepted Openable.seatsInTurn shows
theorem priceAlone (provider : judge.Provider) : (provider.limits.batches / 2 ^ 166 : ℝ≥0∞) ≤ 1 / 2 ^ 151 := by
  have : provider.limits.batches ≤ 2 ^ 15 := min_le_right ..
  calc _ ≤ ((2 ^ 15 : ℕ) / 2 ^ 166 : ℝ≥0∞) := by gcongr
    _ = _ := by rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]; simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; norm_num
end Proof
omit safeguard weights hash
variable (formed : judge.FormedOnce) (standIn : judge.Provider) {safeguard safeguard' : judge.Safeguard} {weights weights' : judge.Weights}
/-- **4 and 5 with bits for a judge**, with a fixed or drawn routine, by the simulator of any one provider on the plans. -/
theorem servesWithBits [Lifetime] {budget} (renews : standIn.Renews budget) :
    let Serves service error := ServesWithBits () openingAt seatInTurn service standIn.limitsWithLinks (Provider.OnceServed budget safeguard weights) (AcceptedWithLinks safeguard weights)
      (standIn.bitsSimulatorWithLinks formed budget) (bitsLeakWithLinks safeguard weights) (error + Lifetime.turns / 2 ^ 166)
    (∀ routine : Routine judge standIn.plans safeguard weights, Serves (routine.onceService budget) judge.keyedError) ∧
    ∀ count (routines : Fin (count + 1) → Routine judge standIn.plans safeguard weights) keys,
      Serves ((fromKeys keys (drawnService fun i => (routines i).onceRenewing budget)).underRule endRule) (judge.keyedError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := onceServes formed standIn (safeguard := safeguard) (weights := weights) renews
  ⟨fun routine => serves _ (Proof.fineLinked safeguard weights) Proof.takenLinked (k.1 routine) turns, fun n routines keys => serves _ (Proof.fineLinked safeguard weights) Proof.takenLinked (k.2 n routines keys) turns⟩
/-- **On one copy.** -/
theorem servesAloneWithBits (routine : Routine judge standIn.plans safeguard weights) :
    ServesWithBits () openingAt seatOf (routine.onceAlone.underRule endRule) standIn.limits (Provider.OnceServedAlone safeguard weights) (Accepted safeguard weights)
      (standIn.bitsSimulator formed) (bitsLeak safeguard weights) (judge.keyedErrorOnce + 1 / 2 ^ 151) :=
  have k := onceServesAlone formed standIn routine
  (serves _ (Proof.fineAlone safeguard weights) Proof.takenAlone ⟨k.1, k.2.2⟩ ⟨(min_le_right ..).trans (by norm_num), le_rfl, show 2 ^ 30 ≤ 2 ^ 64 by norm_num⟩).mono (add_le_add le_rfl (Proof.priceAlone standIn))
include formed in
/-- **Two judges on the same plans look alike** at equal leaks, on one copy and with links. -/
theorem lookAlikeWithBits [Lifetime] (routine : Routine judge standIn.plans safeguard weights) (other : Routine judge standIn.plans safeguard' weights') :
    (let error := judge.keyedErrorOnce + 1 / 2 ^ 151;
      AlikeWithBits (routine.onceAlone.underRule endRule).handsBits (other.onceAlone.underRule endRule).handsBits (bitsLeak safeguard weights) (bitsLeak safeguard' weights') standIn.limits (error + error)) ∧
    ∀ budget, standIn.Renews budget → let error := judge.keyedError + Lifetime.turns / 2 ^ 166
      AlikeWithBits (routine.onceService budget).handsBitsInTurns (other.onceService budget).handsBitsInTurns (bitsLeakWithLinks safeguard weights) (bitsLeakWithLinks safeguard' weights') standIn.limitsWithLinks (error + error) :=
  ⟨alikeOf (servesAloneWithBits formed standIn routine).2 (servesAloneWithBits formed standIn other).2, fun _ renews => alikeOf ((servesWithBits formed standIn renews).1 routine).2 ((servesWithBits formed standIn renews).1 other).2⟩
end Judge
end KL.Final
