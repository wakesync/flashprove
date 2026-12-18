-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.Lifts
import Proofs.Blind.Steps

/-! The simulators behind a first step can make packages later and open slot by slot. -/

set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Framing
open Statements Proofs.Prover Proofs.Late Proofs.Blind.Sharp
open FlashProve.Compiler (Later.Seated Later.Good Later.Fits Later.alone_good proofsOnly openingAt bitsAt bitsInTurn)
open Proofs.Bits (OpensBits UsualBits opening_cut)
open KL.Final (Afterwards.graded_good Afterwards.seated Afterwards.slots Afterwards.node Afterwards.tabled_good Afterwards.under_good keyedBatches keyedTurns turnsAt)
open KL.Final.Keyed.Proof (blindUnder blindRoomsUnder)
open KL.Paths (Sealing)
open VerifiableInference (Opening Recast)
variable {P : HolographicProtocol} {X Y Mode : Type}

abbrev PlainGood (sim : VerifiableInference.ServiceSimulator ((shownProofs Mode).also Y) (List Bool × List ℕ) (List ℕ)) : Prop :=
  OpensBits sim (fun _ (_ : Unit) c => (c, List.range c.length)) () openingAt bitsAt
abbrev LinkGood (sim : VerifiableInference.ServiceSimulator ((shownTurns Mode).also Y) (Option (List Bool × List ℕ)) (Option (List ℕ))) : Prop :=
  OpensBits sim (fun m (_ : Unit) c => Option.map (fun _ => (c, List.range c.length)) m) () openingAt bitsInTurn

section
variable (μ : P.BatchLayout → Mode) (π : Y → X)
theorem plain_opens {sim} (good : PlainGood (Y := Y) sim) : UsualBits (plainSimulator μ sim) := have ⟨_, good, k, f⟩ := good
  OpensBits.wrapped (sim := sim.grading Prover.classes) ((plainWrapper μ).under Y) ⟨_, Afterwards.graded_good good, k.graded _, f⟩ (fun _ => ()) (fun _ => id) (·.1) (fun _ => id)
    (by rintro _ _ ⟨⟩; exact ⟨tagged_blind _, Bits.tagged_blind _⟩) (fun m _ c _ => by simp only [told_parts, List.map_id, List.length_map]) opening_cut fun _ _ _ => rfl

theorem link_opens {sim} (good : LinkGood (Y := Y) sim) : UsualBits (linkSimulator μ sim) := have ⟨_, good, k, f⟩ := good
  OpensBits.wrapped (sim := sim.grading Prover.classes) ((linkWrapper μ).under Y) ⟨_, Afterwards.graded_good good, k.graded _, f⟩ (fun _ => ()) (fun _ => id) (·.1) (fun m c => m.map fun _ => c) Bits.turn_blind
    (fun m _ c _ => by simp only [told_parts, List.map_id, List.length_map]; cases m <;> rfl) opening_cut fun m _ _ => by cases m <;> rfl

theorem plainAfter_opens {sim} (good : PlainGood sim) : UsualBits (plainAfter μ π sim) := have ⟨_, good, k, f⟩ := good
  OpensBits.wrapped (sim := sim.grading Prover.classes) (above (plainWrapper μ) π) ⟨_, Afterwards.graded_good good, k.graded _, f⟩ (fun _ => ()) (fun _ => id) (·.1) (fun _ => id)
    (by rintro _ _ ⟨⟩; exact ⟨tagged_blind _, Bits.tagged_blind _⟩) (fun m _ c _ => by simp only [told_parts, List.map_id, List.length_map]) opening_cut fun _ _ _ => rfl

theorem linkAfter_opens {sim} (good : LinkGood sim) : UsualBits (linkAfter μ π sim) := have ⟨_, good, k, f⟩ := good
  OpensBits.wrapped (sim := sim.grading Prover.classes) (above (linkWrapper μ) π) ⟨_, Afterwards.graded_good good, k.graded _, f⟩ (fun _ => ()) (fun _ => id) (·.1) (fun m c => m.map fun _ => c) Bits.turn_blind
    (fun m _ c _ => by simp only [told_parts, List.map_id, List.length_map]; cases m <;> rfl) opening_cut fun m _ _ => by cases m <;> rfl
end

section
variable {T V : Type} {W G : Y → Type} {modes : ∀ y, FlashProve.Compiler.Modes (Mode × KL.Tag) (W y) (G y) V} {S : ∀ y, Sealing (modes y)} {N : Y → KL.Paths.Indexing Mode KL.Tag}
  {named : T ≃ Mode × KL.Tag} {more one} (blind : ∀ y, KL.Final.Keyed.Proof.Blind ((S y).recast (N y) named ℕ))
include blind
theorem good_adds {sim} (good : OpensBits (J := (proofsOnly T (List SrcFiles) ℕ).also Y) sim (fun _ (_ : Unit) c => (c, List.range c.length)) () openingAt bitsAt) :
    PlainGood ((eachAdds named S N more one).simulator sim) :=
  good.recast (eachAdds named S N more one) (fun k => blind _ k.2.1) (fun _ _ => rfl) fun _ _ => rfl
theorem good_linked {sim} (good : OpensBits (J := (turnsAt T).also Y) sim (fun m (_ : Unit) c => Option.map (fun _ => (c, List.range c.length)) m) () openingAt bitsInTurn) :
    LinkGood ((eachLinked named S N more one).simulator sim) :=
  good.recast (eachLinked named S N more one) (fun k => (blind _).withLinks _ k.2.1) (fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl) fun | _, none | _, some _ => rfl
end

section
variable {setup : KL.Final.Setup} (formed : setup.Formed) (provider : KL.Final.Provider setup) (E : Step KL.Final.Seal)

theorem named_seated (y r m) : let h := namedProvers provider y; Later.Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] := by
  obtain ⟨-, -, -, -, v, -⟩ := KL.Klv.honest_plain (S := setup.kernel) (KL.Final.Proof.planned provider) rfl rfl rfl
  exact Afterwards.seated _ (by exact fun _ => trivial) (le_trans v (by norm_num)) _ r

include formed
theorem provider_good : PlainGood (oneSimulator E provider) :=
  good_adds (fun _ => blindUnder formed _) (.after fun x T => .intro (.begun (Later.alone_good _ (named_seated provider (E.bytes x))))
    (FlashProve.Compiler.Bits.alone (namedProvers provider (E.bytes x)) (fun _ => provider.fewSlots) T) (.begun (.alone _)))

theorem provider_links_good (budget) : LinkGood (oneLinkSimulator E provider budget) :=
  good_linked (fun _ => blindUnder formed _) (.after fun x T => .intro (Afterwards.tabled_good (Afterwards.node (namedProvers provider (E.bytes x)) (namedRenewals provider (E.bytes x)) budget)
    (fun r m => ⟨named_seated provider (E.bytes x) r m, fun _ => named_seated provider (E.bytes x) _ m⟩) T)
    (FlashProve.Compiler.Bits.linked (namedProvers provider (E.bytes x)) _ T budget fun _ => provider.fewSlots) KL.Final.Bits.Proof.fitsTabled)
end

variable {kinds : ℕ → Bool} {rooms : KL.Final.Rooms kinds} (formed : rooms.Formed) (staff : rooms.Staff) (E : Step rooms.Seal)
open KL.Cards.Rooms (sideUnder simulatorUnder)
include formed

theorem staff_good : PlainGood (roomsSimulator E staff) :=
  good_adds (fun _ => blindRoomsUnder formed _) (.after fun x T => .intro (.begun (Later.alone_good (sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesTagged (E.bytes x)))
    fun r (m : staff.tagged.Mode) => Afterwards.seated _ (by exact fun _ => trivial) (Afterwards.slots staff m.1) _ r))
    (FlashProve.Compiler.Bits.alone (sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesTagged (E.bytes x))) (fun m => staff.fewSlots m.1) T) (.begun (.alone _)))

theorem staff_links_good (budget) : LinkGood (roomsLinkSimulator E staff budget) :=
  good_linked (fun _ => blindRoomsUnder formed _) (.after (J := turnsAt staff.tagged.Mode) fun x T => .intro
    (O := KL.Final.Afterwards.under staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (E.bytes x)) T) (Afterwards.under_good (Afterwards.slots staff))
    (FlashProve.Compiler.Bits.linked (sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesTagged (E.bytes x))) _ T budget fun m => staff.fewSlots m.1)
    (by unfold Afterwards.under_good; exact KL.Final.Bits.Proof.fitsTabled))

end Proofs.Framing
