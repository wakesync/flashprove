-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Stated.Enforcing
import Proofs.Bridge.Stated.EnforcingRestricted
import Proofs.Bridge.Stated.Running
import Proofs.Bridge.EnforcingLemmas
import Proofs.Bridge.Checks
import Proofs.Bridge.Middle.EnforcingStated
import Proofs.Bridge.Forms
import Proofs.Stated.PublishedGamesRestricted
import Proofs.Stated.PublishedGamesRunning
import Proofs.Stated.PublishedGamesSlots
import Proofs.Stated.PublishedRunning
import Proofs.Stated.PublishedSlots
/-! The earlier theorems on enforced bounds and opened slots, from their new forms. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL Bridge Surface.New

theorem Back.publishedSlotOpeningIsZeroKnowledge (new : publishedSlotOpeningIsZeroKnowledge) : Stated.publishedSlotOpeningIsZeroKnowledge := fun files n => by
  obtain ⟨n, rfl⟩ := Surface.ProtocolName.old_onto n
  intro P c covers
  have k := Surface.slots_same.2 new files n
  dsimp only at k
  rw [show (Surface.publishedProtocols files n).IsValid = _ from valid_eq _ n.spec_eq] at k
  obtain ⟨S, k⟩ := k c.new (n.covers_iff.2 covers)
  refine ⟨S.pull newKeys, fun x m => ?_⟩
  obtain ⟨complete, hidden⟩ := k _ ⟨x, m, rfl⟩
  let a := slotsAlike P.IsValid x.provers x.join c.new
  refine ⟨fun h keys u t j session view v => ?_, fun s => a.hidesOut new_old generateKeys_eq (hidden.1 s) le_rfl, fun u => a.hidesOut new_old generateKeys_eq (hidden.2 u) le_rfl⟩
  cases (keys_mem generateKeys_eq).1 u
  exact openedPass_iff.1 (complete h _ _ _ ((a.runs ..).superset ⟨t, j, session, rfl, view, v, rfl⟩))

theorem Back.publishedBoundEnforcingProversAreZeroKnowledge (new : publishedBoundEnforcingProversAreZeroKnowledge) : Stated.publishedBoundEnforcingProversAreZeroKnowledge := fun files n => by
  obtain ⟨n, rfl⟩ := Surface.ProtocolName.old_onto n
  intro P c covers
  have k := Surface.enforcing_same.2 new files n
  dsimp only at k
  rw [show (Surface.publishedProtocols files n).IsCorrectlyScored = _ from scored_eq _ n.spec_eq] at k
  obtain ⟨S, same, k⟩ := k c.new (n.covers_iff.2 covers)
  refine ⟨S.pull newKeys, same, fun x m => ?_⟩
  obtain ⟨complete, hidden⟩ := k _ ⟨x, m, rfl⟩
  let a := enforcingAlike P.IsCorrectlyScored x.provers x.join c.new
  refine ⟨fun t => ⟨let q := (a t).bound' (complete t).1; ⟨fun k => q.1 (newKeys k), fun k => q.2 (newKeys k)⟩, fun h keys u y z _ _ r => ?_⟩,
    fun s _ => (a s).hidesOut new_old generateKeys_eq (hidden.1 s) le_top, fun u _ => (a _).hidesOut new_old generateKeys_eq (hidden.2 u) le_top⟩
  cases (keys_mem generateKeys_eq).1 u
  exact instructionsPass_iff.1 ((complete t).2 h _ _ _ _ (((a t).runs h _ (y, z)).superset r))

theorem Back.restrictedBoundEnforcingProversAreZeroKnowledge (new : restrictedBoundEnforcingProversAreZeroKnowledge) : Stated.restrictedBoundEnforcingProversAreZeroKnowledge := fun files n => by
  obtain ⟨n, rfl⟩ := Surface.ProtocolName.old_onto n
  intro r P c covers
  have k := Surface.restricted_same.2 new files n (n.restricted_iff.1 r)
  dsimp only at k
  rw [show (Surface.publishedProtocols files n).IsCorrectlyScored = _ from scored_eq _ n.spec_eq] at k
  obtain ⟨S, same, k⟩ := k c.new (n.covers_iff.2 covers)
  refine ⟨S.pull newKeys, same, fun H Q m => ?_⟩
  obtain ⟨complete, hidden⟩ := k _ ⟨(H, Q), m, rfl⟩
  let a t := restrictedAlike P.IsCorrectlyScored H (fun ρ _ => ρ) c.new t Q
  refine ⟨fun t => ⟨let q := (a t).bound' (complete t).1; ⟨fun k => q.1 (newKeys k), fun k => q.2 (newKeys k)⟩, fun h keys u y z _ _ r => ?_⟩,
    fun s _ => (a s).hidesOut new_old generateKeys_eq (hidden.1 s) le_top, fun u _ => (a _).hidesOut new_old generateKeys_eq (hidden.2 u) le_top⟩
  cases (keys_mem generateKeys_eq).1 u
  exact instructionsPass_iff.1 ((complete t).2 h _ _ _ _ (((a t).runs h _ (y, z)).superset r))

/-- The earlier statement, with any function in the place of the field bitsAt, which the page's IOPs don't have. -/
def Back.Late (files : AuxiliaryFiles) (name : Published)
    (β : let P := ((publishedProtocols files).protocol name).iop; P.BatchLayout → P.Secrets → List (List Token × List Token) → ℕ → ℕ) (chosen : ChosenProofBound) : Prop :=
    let protocol := (publishedProtocols files).protocol name
    let P := protocol.iop
    let Z (x : JoiningProvers P) steps := Bridge.openingWith
      protocol.IsCorrectlyScored x.provers β chosen .univ steps
    (let revealed (block : Dsl.Constraints) := block.reveal.length
    ∀ p w g messages slot, β p (w, g) messages slot <
      2 ^ ((name.claim.spec.blocks.map revealed).sum + 1)) ∧
    (∀ x ∈ protocol.provers, ∀ steps,
      (Z x steps).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash,
      ∀ held named C first proofs, ((C, first), proofs) ∈
          (Z x steps).possibleRuns hash keys (held, named) →
        let instructions := leftEntries proofs
        ((C, first), instructions) ∈ (P.boundEnforcingProver
          protocol.IsCorrectlyScored x.provers chosen .univ
            steps).possibleRuns hash keys (held, named) ∧
        let stringsOf : StepAnswer × Bytes → ProofStrings
          | ((strings, _), _) => strings
        ∀ i p slot bits answer,
          (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ number earlier,
          (leftEntries instructions)[i]? = some (some (p, number), earlier) ∧
          earlier.map stringsOf = answer.map stringsOf ∧
          ∀ a ∈ answer, let ((strings, pairs), _) := a
            ∃ opening read, pairs = [([], opening)] ∧
            (decides (P.checkWithoutMessages C
              first.safeguardCommitment ⟨slot, read, opening⟩
              (p, keys.indexKey p, strings))).evaluate hash ∧
            (∀ r ∈ (named number)[slot]?,
              P.WellFormed (0 :: r.prompt) r.output →
                read = bits ∧ bits = r.bits) ∧
            ∀ r disclosed, (.inr (i, p, slot, r), some disclosed) ∈
                instructions → let ((_, pairs), _) := disclosed
              ∃ slotString, pairs = [(slotString, opening)] ∧
                slotNumber slotString = slot) ∧
    ∃ simulator : StatefulSimulator ..,
      (∀ state p number number',
        let S number := simulator.simulateProof state
          (.inl (.inl (some (p, number))))
        S number = S number') ∧
      ∀ x ∈ protocol.provers,
      let Hidden steps ζ := ∀ instances,
        (Z x steps).IsZeroKnowledge P.generateKeys simulator instances ζ
      HoldsWithBatchErrors Hidden chosen.links
theorem Back.late_is : Stated.publishedLateSlotOpeningIsZeroKnowledge ↔ ∀ files name chosen, name.claim.bound.Covers chosen →
    Back.Late files name (fun p x => ((publishedProtocols files).protocol name).iop.bitsAt p x.weights x.safeguard) chosen := Iff.rfl
theorem Back.publishedLateSlotOpeningIsZeroKnowledge (new : publishedLateSlotOpeningIsZeroKnowledge) :
    Stated.publishedLateSlotOpeningIsZeroKnowledge := Back.late_is.2 fun files name => by
  obtain ⟨n, rfl⟩ := Surface.ProtocolName.old_onto name
  have k := Surface.late_same.2 new files n
  dsimp only at k
  rw [show (Surface.publishedProtocols files n).IsCorrectlyScored = _ from scored_eq _ n.spec_eq] at k
  obtain ⟨few, k⟩ := k
  let β := Surface.publishedSlotBits files n
  intro c covers
  obtain ⟨runs, S, same, hidden⟩ := k c.new (n.covers_iff.2 covers)
  let P := (publishedProtocols files).protocol n.old
  let a (x : JoiningProvers P.iop) t := openingWithAlike P.IsCorrectlyScored x.provers x.join c.new t β
  refine ⟨fun p w g => n.spec_eq ▸ few p (w, g), fun x m t => ?_, S.pull newKeys, same, fun x m => ⟨fun s _ => (a x s).hidesOut new_old generateKeys_eq ((hidden _ ⟨x, m, rfl⟩).1 s) le_top,
    fun u _ => (a x _).hidesOut new_old generateKeys_eq ((hidden _ ⟨x, m, rfl⟩).2 u) le_top⟩⟩
  obtain ⟨bound, runs⟩ := runs _ ⟨x, m, rfl⟩ t
  refine ⟨let q := (a x t).bound' bound; ⟨fun k => q.1 (newKeys k), fun k => q.2 (newKeys k)⟩, fun h keys u y named C first proofs r => ?_⟩
  cases (keys_mem generateKeys_eq).1 u
  obtain ⟨u, v⟩ := runs h _ named C first proofs (((a x t).runs h _ (y, named)).superset r)
  refine ⟨((enforcingAlike P.IsCorrectlyScored x.provers x.join c.new t).runs h _ (y, named)).subset u, ?_⟩
  simp only [Surface.publishedProtocols, checkWithoutMessages_eq] at v
  exact v

theorem Back.idle {K K₀ A X Y : Type} {Z : Surface.StatefulProver K A X Y} {Z₀ : StatefulProver K₀ A X Y} {f : K → K₀} {e : Z₀.Secrets → Z.Secrets} (on : Z.onSecrets e = Z₀.pull f) {i a} (h : Z.WorksAtMost i a) :
    (Z₀.pull f).WorksAtMost i a := on ▸ ⟨h.1, fun _ => h.2 _⟩
theorem Back.slotOpeningNeedsNoQueries (new : disclosingAndOpeningNeedNoQueries) : Stated.slotOpeningNeedsNoQueries := fun P IsValid H b secrets t =>
  let q := Back.idle (Z₀ := P.slotOpeningProver IsValid H b secrets t) (f := oldKeys) (opening_on IsValid H (fun ρ _ => ρ) b.new t secrets fun p x => P.bitsAt p x.weights x.safeguard) (Surface.idle_old new _ _ _ _ _ t).2
  ⟨fun k => q.1 (newKeys k), q.2⟩
theorem Back.disclosureNeedsNoQueries (new : disclosingAndOpeningNeedNoQueries) (later : delayedDisclosurePreservesProofs) : Stated.disclosureNeedsNoQueries := fun t =>
  ⟨fun P IsValid H b secrets => let q := Back.idle (Z₀ := P.boundEnforcingProver IsValid H b secrets t) (f := oldKeys) (enforcing_on IsValid H (fun ρ _ => ρ) b.new t secrets) (Surface.idle_old new _ _ (fun _ _ _ _ => 0) _ _ t).1; ⟨fun k => q.1 (newKeys k), q.2⟩,
    fun Z read split => by have := (later (Z.pull id) read split t).1.2; rw [disclosingLater_pull] at this; exact this⟩

theorem Back.missingProofsAreRejected (new : missingProofsAreRejected) : Stated.missingProofsAreRejected := by
  refine ⟨fun P h r => ⟨fun C C' π o e => ?_, ?_⟩, fun claim P shapes forms IsValid H b secrets x earlier p kept => ?_⟩
  · refine Bool.eq_false_iff.2 fun u => (new.1 P.slim h r).1 C C' (newProof π).new (π.strings.slotString, o) e ?_
    rw [all_new] at u; by_cases v : π.strings.safeguardCommitment = C'
    · simpa [guard, v] using u
    · simp only [guard, v, if_false] at u; cases u
  · rintro p key cm cm' ⟨a, b, _, c, d⟩ ⟨⟩; exact (new.1 P.slim h r).2 p key cm cm' a b (c, d)
  · have := new.2 _ shapes (forms_slim P forms) IsValid H.trim b.new x.1 earlier p kept
    dsimp only at this ⊢
    rw [show (P.iop.slim.batchProver IsValid H.trim b.new).Admits x.1 = _ from batchProver_admits _ H (fun ρ _ => ρ) _ secrets x, admits_eq] at this
    exact this

end Statements
