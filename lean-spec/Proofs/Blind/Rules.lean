-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Seatings
import Proofs.Blind.Slots
import Proofs.Joint.AheadPicked
import Proofs.Joint.Keys

open scoped Proofs.Conditions

/-! One simulator for all rules with the same public parts. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open KL.Final (Chair HallBy HallsBy FloorBy JoinedBy)
open scoped ENNReal
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared

variable {S : Statements.Searches}

/-- What a rule has beside its named commitments, its usual list and its public parts. -/
structure PrivateRule (R : InstallationRule S) where
  last : ℕ
  each : ∀ x, Private (R.pick x).publicPart
  consistent : ∀ x, (redo _ (each x)).Consistent
  choices : ∀ x, last + 1 = (each x).last + 1

abbrev PrivateRule.rule {R : InstallationRule S} (p : PrivateRule R) : InstallationRule S :=
  { R with last := p.last, pick x := redo _ (p.each x), consistent := p.consistent, choices := p.choices, sized := R.sized }

theorem rule_of {R₀ R : InstallationRule S} [total : ∀ x, (R.pick x).Total] (same : R.publicPart = R₀.publicPart) : ∃ p : PrivateRule R₀, R = p.rule := by
  obtain ⟨n, k, last, named, pick, consistent, choices, symbols, sized, usual⟩ := R
  obtain ⟨e, e', a, b, same⟩ := PublicRule.mk.inj same
  obtain rfl : n = R₀.n := e
  obtain rfl : k = R₀.k := e'
  obtain rfl : named = R₀.named := eq_of_heq a
  obtain rfl : usual = R₀.usual := eq_of_heq b
  choose p e using fun x => have : (pick x).Total := total x; redo_of (V₀ := R₀.pick x) (V := pick x) (congrFun (eq_of_heq same) x)
  obtain rfl : pick = fun x => redo _ (p x) := funext e
  obtain rfl : symbols = R₀.symbols := funext fun j => by
    obtain ⟨i, g, rfl⟩ := (R₀.consistent R₀.usual).2.2.1 j
    exact (sized R₀.usual i g).symm.trans (R₀.sized R₀.usual i g)
  exact ⟨⟨last, p, consistent, choices⟩, rfl⟩

/-- The largest number of copies of an installation of the rule. -/
def mostCopies (R : InstallationRule S) : ℕ := Finset.univ.sup fun x => ∑ i, (((R.pick x).server i).bound.links + 1)

theorem mostCopies_le {R : InstallationRule S} {N} : mostCopies R ≤ N ↔ ∀ x, ∑ i, (((R.pick x).server i).bound.links + 1) ≤ N :=
  Finset.sup_le_iff.trans (forall_congr' fun x => imp_iff_right (Finset.mem_univ x))

attribute [irreducible] mostCopies

/-- What zero knowledge asks of a rule. -/
structure HidableRule (R : InstallationRule S) : Prop where
  named : R.k ≤ 64
  few : S.count ≤ 16
  fit : ∀ x, (R.pick x).Fit .univ
  agree : ∀ x, (R.pick x).publicPart.IndicesAgree S

theorem HidableRule.twin {R R' : InstallationRule S} [∀ x, (R'.pick x).Total] (ok : HidableRule R) (same : R'.publicPart = R.publicPart) : HidableRule R' := by
  obtain ⟨p, rfl⟩ := rule_of same
  exact ⟨ok.named, ok.few, ok.fit, ok.agree⟩

set_option maxHeartbeats 4000000 in
theorem rule_hides {R : InstallationRule S} [∀ x, (R.pick x).Total] (ok : HidableRule R) {standIn : R.Secrets} (quiet : ∀ x, (standIn.each x).coServices.Quiet) : ∃ sim : ServiceSimulator R.interface (List (Option ℕ × ℕ)) (List ℕ),
    Bits.PageSlots sim ∧ ∀ p : PrivateRule R, HidableRule p.rule → ∀ (t : StepCount) (y : p.rule.Secrets) c, ZeroKnowledgeBy (I := p.rule.interface) sim (pickedInner p.rule y c)
      (fun b => (p.rule.pick b.mode.1).leak (y.each _) ⟨b.mode.2, b.members⟩) ⟨pickedAdmits y, t, 2 ^ 64, 2 ^ 64⟩
      (2 * (mostCopies R * t / 2 ^ 154 + t / 2 ^ 157 + t / 2 ^ 167) + 1 / 2 ^ 143 + 1 / 2 ^ 250) := by
  choose Z fill₀ guests using fun x => shared_seating (R.pick x) ((0 : Fin (R.last + 1)).cast (R.choices x)) (R.consistent x) (standIn.each x)
  choose X₀ holds₀ using fun x => (Z x).holds_exists (longest R) (same_leaves Z x) (standIn.each x) (fill₀ x)
  obtain ⟨B⟩ := stocks_exist (standIn.collections R.usual)
  have room {R : InstallationRule S} (ok : HidableRule R) {c : Fin (R.last + 1)} (Z : ∀ x, Seating (R.pick x) (c.cast (R.choices x))) {N}
      (most : ∀ x, ∑ i, (((R.pick x).server i).bound.links + 1) ≤ N) : (halls Z N).HasRoom :=
    ⟨ok.named, fun x => ⟨(Z x).room _ (same_leaves Z x) (ok.fit x) (Finset.le_sup (f := fun x => (R.pick x).cells) (Finset.mem_univ x)),
      ((Z x).copies_eq _ (same_leaves Z x)).trans_le (most x)⟩⟩
  have most := mostCopies_le.1 (le_refl (mostCopies R))
  let sim := HallsBy.aheadSimulator (J := halls Z (mostCopies R)) (fun x => (Z x).indexes S) (fun x => (Z x).marksOf) (fun _ => (· ∘ .inr)) B.shelf X₀
  have few x : (hallAt Z x).n ≤ 16 := (room ok Z most).2 x |>.1.few.1.1
  have fine : Fine (pickedBehind Z) (2 ^ 59) := Fine.behind fun made => byKernel% (picked_fine (pickedUnder Z made) few ok.few fun x => (made x).1 ∘ .inr)
  have slots := simulator_slots (pickedTurns Z) (readChosen Z) fine (sim := sim)
    (byKernel% (HallsBy.aheadSlots (J := halls Z (mostCopies R)) (fun x => (Z x).indexes S) (fun x => (Z x).marksOf) (fun _ => (· ∘ .inr)) B.shelf X₀))
  refine ⟨simulator (pickedTurns Z) (pickedBehind Z) (readChosen Z) sim, byKernel% slots, fun p ok' t y c => ?_⟩
  let := Late.lifetime t
  have fair x := (Z x).fair (ok.agree x) (few x) ok.few
  choose G fill using fun x => guests x (p.each x) (c.cast (p.choices x)) (p.consistent x) (y.each x)
  let Z' : ∀ x, Seating (p.rule.pick x) (c.cast (p.rule.choices x)) := fun x => (G x).seating
  choose X holds using fun x => (Z' x).holds_exists (longest p.rule) (same_leaves Z' x) (y.each x) (fill x)
  have k := HallsBy.picked_ahead (J := halls Z (mostCopies R)) (N := fun x => (Z x).indexes S) (fun x => (Z x).marksOf) (fun _ => (· ∘ .inr)) (asked := 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 2 ^ 59)
    (by have := t.2.2; change _ ≤ _ + t.1 * _ + _; omega) fair (room ok Z most) (B.good₀ ok.few) (fun u => B.good u ok.few) B.ids (standIn := X₀) (fun x => (holds₀ x).quiet (quiet x)) (same_held holds₀)
    (fun x => (G x).other _ (same_leaves Z x)) X (fun x => B.lines (y.collections x)) (room ok' Z' most) (same_held (most := mostCopies R) holds) fun x i j e => same_lines B y _ _ j ⟨i, e⟩
  have z := picked_transfer (Z := Z') (most := mostCopies R) (X := X) holds B few ok.few (fun x => byKernel% (fair x)) (t := t) (ε := 2 * (mostCopies R * t / 2 ^ 154 + t / 2 ^ 157 + t / 2 ^ 167) + 1 / 2 ^ 143) (sim := byKernel% sim) (byKernel% k)
  exact byKernel% z

end Proofs.Joint
