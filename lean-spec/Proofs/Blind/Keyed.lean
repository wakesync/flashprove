-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Recast
import Proofs.Under.Names

/-! The same behind a first step, with the openings of the indices added. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 500000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind.Sharp
open KL KL.Klv KL.Final KL.Paths FlashProve FlashProve.Compiler VerifiableInference Proofs.Prover Proofs.Framing
attribute [local irreducible] ZeroKnowledgeBy Both

/-- The first step, which names the bytes and what is published with the first files. -/
structure Step (S : Type) where
  Y : Type
  (first ruled : RandomizedOracleAlgorithm Y)
  bytes : Y → S
  more : Y → Proofs.Keyed.More
  one : Y

def Step.Short {S : Type} (E : Step S) (n : ℕ) : Prop := Begins E.first E.ruled (n + 2 ^ 44) ∧ ∀ y c l, (E.more y c l).asExperimentStep.QueryBound (2 ^ 49)

section
variable {setup : Setup} (E : Step Seal)
variable (setup) in
abbrev oneAdds (y : E.Y) := adds (setup.sealingUnder (E.bytes y)) (setup.indexingUnder (E.bytes y)) (.refl _) (E.more y)
variable (setup) in
abbrev oneAddsLinked (y : E.Y) := addsLinked (setup.sealingUnder (E.bytes y)) (setup.indexingUnder (E.bytes y)) (.refl _) (E.more y)
abbrev oneSimulator (other : Provider setup) := (eachAdds (.refl _) (setup.sealingUnder <| E.bytes ·) (setup.indexingUnder <| E.bytes ·) E.more E.one).simulator (.after E.first fun y T => (namedProvers other (E.bytes y)).simulator T)
abbrev oneLinkSimulator (other : Provider setup) (budget : LinkBudget) := (eachLinked (.refl _) (setup.sealingUnder <| E.bytes ·) (setup.indexingUnder <| E.bytes ·) E.more E.one).simulator
  (.after E.first fun y T => ((namedProvers other (E.bytes y)).linkingSimulator (namedRenewals other (E.bytes y)) T).within budget)

variable {E} (formed : setup.Formed) (other provider : Provider setup) (same : provider.plans = other.plans) (places : provider.somePlaces = other.somePlaces) {n : ℕ} (short : E.Short n)
include formed

theorem adds_under (y) : (setup.addingUnder y).Asks (2 ^ 53) (5 * 2 ^ 47 + 4) :=
  asks_mono (Sealing.asks ((Keyed.Proof.cheapUnder formed y).1 _) (Keyed.Proof.cheapUnder formed y).2) (by norm_num)

include same places short
theorem provider_after {k : ℕ} (few : k ≤ provider.plans.serves setup.schedules.pair) (q parts x) :
    ZeroKnowledgeBy (I := (shownProofs setup.Places).also E.Y) (oneSimulator E other)
      (.after E.ruled fun y => (((namedProvers provider (E.bytes y)).service x).recast (oneAdds setup E y)).underRule endRule)
      (setup.kernel.tells provider.tables x) ⟨provider.tables.admits, k, q, parts⟩ (keyedBound 0 k (q + n) (tier setup.schedules.pair)) :=
  Both.addsAfter (named := .refl _) (setup.sealingUnder <| E.bytes ·) (setup.indexingUnder <| E.bytes ·) E.more E.one (fun _ _ _ => id) (fun _ _ _ => rfl) short.1 (fun _ => adds_under formed _) short.2
    fun y => (provider_plain formed other provider same places few _ parts x).2 _

theorem provider_links_after {budget : LinkBudget} (linked : honestLinks setup.schedules provider.plans)
    (room : budget.links * Scrolls.reads setup.schedules.pair ≤ provider.plans.spare setup.schedules.pair)
    (few : budget.batches ≤ provider.plans.serves setup.schedules.pair) (k q parts x) :
    ZeroKnowledgeBy (I := (shownTurns setup.Places).also E.Y) (oneLinkSimulator E other budget)
      (.after E.ruled fun y => ((((namedProvers provider (E.bytes y)).linkingService (namedRenewals provider (E.bytes y)) x).within budget).recast (oneAddsLinked setup E y)).underRule endRule)
      (leakWithLinks (setup.kernel.tells provider.tables x))
      (Limits.withLinks ⟨provider.tables.admits, k, q, parts⟩) (keyedBound budget.links k (q + n) (tier setup.schedules.pair)) :=
  Both.linkedAfter (named := .refl _) (setup.sealingUnder <| E.bytes ·) (setup.indexingUnder <| E.bytes ·) E.more E.one (fun _ _ _ => id) (fun _ _ _ => rfl) short.1 (fun _ => adds_under formed _) short.2
    fun y => (provider_links formed other provider same places linked room few k _ parts x).2 _
end

variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (E : Step rooms.Seal)
abbrev roomsAdds (y : E.Y) := adds (rooms.sealingUnder (E.bytes y)) (rooms.indexingUnder (E.bytes y)) rooms.named (E.more y)
abbrev roomsAddsLinked (y : E.Y) := addsLinked (rooms.sealingUnder (E.bytes y)) (rooms.indexingUnder (E.bytes y)) rooms.named (E.more y)
abbrev roomsSimulator (other : rooms.Staff) := (eachAdds rooms.named (rooms.sealingUnder <| E.bytes ·) (rooms.indexingUnder <| E.bytes ·) E.more E.one).simulator
  (.after E.first fun y T => (Cards.Rooms.sideUnder other.tagged other.someTagged other.blank (rooms.namesTagged (E.bytes y))).simulator T)
abbrev roomsLinkSimulator (other : rooms.Staff) (budget : LinkBudget) := (eachLinked rooms.named (rooms.sealingUnder <| E.bytes ·) (rooms.indexingUnder <| E.bytes ·) E.more E.one).simulator
  (.after E.first fun y => Cards.Rooms.simulatorUnder other.tagged other.links other.someTagged other.blank budget (rooms.namesTagged (E.bytes y)))

variable {E} (formed : rooms.Formed) (other staff : rooms.Staff) (same : staff.plans = other.plans) (places : staff.somePlaces = other.somePlaces)
  {most : ℕ} (le : most = 2 ^ 51 ∨ ∀ i, (rooms.files i).schedules.pair.sizes.batch ≤ most) {n : ℕ} (short : E.Short n)
include formed same places le short

theorem staff_after {k : ℕ} (few : k ≤ staff.serves) (q parts x) :
    ZeroKnowledgeBy (I := (shownProofs rooms.Places).also E.Y) (roomsSimulator E other)
      (.after E.ruled fun y => (((Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesTagged (E.bytes y))).service x).recast (roomsAdds E y)).underRule endRule)
      (staff.troupe.best.tells x) ⟨staff.troupe.Fits x, k, q, parts⟩ (keyedBound 0 k (q + n) most) :=
  Both.addsAfter (named := rooms.named) (rooms.sealingUnder <| E.bytes ·) (rooms.indexingUnder <| E.bytes ·) E.more E.one (fun _ _ _ y => (Keyed.Proof.fits formed staff ..).2 y)
    (fun m _ l => Troupe.tells_tagged (C := staff.troupe) _ m.1 m.2 _ l) short.1 (fun _ => Rooms.Keyed.Proof.addsAll _ formed) short.2 fun y => (staff_plain formed other staff same places le few _ parts x).2 _

theorem staff_links_after {budget : LinkBudget}
    (room : budget.links * Scrolls.reads (rooms.files 0).schedules.pair ≤ (staff.plans 0).spare (rooms.files 0).schedules.pair) (few : budget.batches ≤ staff.serves) (k q parts x) :
    ZeroKnowledgeBy (I := (shownTurns rooms.Places).also E.Y) (roomsLinkSimulator E other budget)
      (.after E.ruled fun y => ((Cards.Rooms.unruledUnder staff.tagged staff.links staff.someTagged staff.blank budget (rooms.namesTagged (E.bytes y)) x).recast (roomsAddsLinked E y)).underRule endRule)
      (leakWithLinks (staff.troupe.best.tells x)) (Limits.withLinks ⟨staff.troupe.Fits x, k, q, parts⟩) (keyedBound budget.links k (q + n) most) :=
  Both.linkedAfter (named := rooms.named) (rooms.sealingUnder <| E.bytes ·) (rooms.indexingUnder <| E.bytes ·) E.more E.one (fun _ _ _ y => (Keyed.Proof.fits formed staff ..).2 y)
    (fun m _ l => Troupe.tells_tagged (C := staff.troupe) _ m.1 m.2 _ l) short.1 (fun _ => Rooms.Keyed.Proof.addsAll _ formed) short.2 fun y => (staff_links formed other staff same places le room few k _ parts x).2 _
end Proofs.Blind.Sharp
