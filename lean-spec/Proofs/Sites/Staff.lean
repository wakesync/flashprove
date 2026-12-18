-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Long.Partial
import Proofs.Sites.Shared
import Proofs.Sites.Stands

open scoped Proofs.Conditions

/-! The honest provers of a site are the node of a staff. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Sites
open Statements Proofs.Prover HashCore.F128
open Proofs.Witnesses (src requestsOf OfStaff)
open Proofs.Plans (tapesOf)
open FlashProve.Compiler.CodeToy (uniform)

/-- What a sealing adds, with links. -/
def sealAdder {P : HolographicProtocol} {A : FlashProve.Compiler.Star.Node ℕ} {Mode W G V : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G V}
    (X : KL.Paths.Sealing modes) (N) (named : A.T.Mode ≃ Mode × KL.Tag) (μ : P.BatchLayout → Mode) (more : Keyed.More) : Adder A μ ((X.recast N named ℕ).withLinks _) where
  add := Keyed.adding X N named μ more
  more := more
  noted _ _ _ := rfl
  shows _ _ := rfl
  now h c l setup := by
    erw [show ((X.recast N named ℕ).start c l).evaluate (ruledHash h) = (c, firstFiles l, N.run.evaluate (ruledHash h)) from Src.evaluate_bind ..]
    unfold Joint.nowOf
    congr 1
    · exact funext fun | none | some _ => rfl
    · exact funext₂ fun m f => congrArg Prod.fst (file_addedTurn (more := more) ..)

section troupe
open Proofs.Batch Proofs.Serves
variable {P : HolographicProtocol} {HP : HonestProvers P} {secrets : P.Secrets} {I : Type} {C : KL.Troupe p128 I} {x : C.Secrets} {Good : P.BatchLayout → Texts → Prop}
  {Mode W G : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G ℕ} {X : KL.Paths.Sealing modes} {N} {named : C.Mode ≃ Mode × KL.Tag} {μ : P.BatchLayout → Mode}

/-- A troupe with tags, whose batches are those of the provers that hold all indexes. -/
theorem troupe_keyed {L K w b k g ε first blank budget more h} (pasting : Keyed.Pasting P more (ruledHash h)) :
    let keys := P.commitKeys (ruledHash h)
    let D := (HP.direct keys).held
    Keyed.Sealed (P := P.direct keys) X N μ → C.Steady w b k g ε ∧ (C.atLink L K).Steady w b k g ε →
    Agrees (P := (P.direct keys).held) (T := C.dressedTypes) secrets (Keyed.heldModes named μ) (fun m => Good m.1) (C.dressed first blank (fun _ => True) (2 ^ 26))
      (C.later L first blank (fun _ => True) (2 ^ 26)) x (C.right x) (C.Met x) →
    ∀ {a : HP.Tape × Salts} {r : C.S.Both C.H × Salts}, FlashProve.Compiler.Salts.Full a.2 32 → r ∈ ((C.dressed first blank (fun _ => True) (2 ^ 26)).sample.run (ruledHash h)).support →
    (let side := (C.dressed first blank (fun _ => True) (2 ^ 26)).toStrategies;
      Serving (T := C.dressedTypes) D secrets (Keyed.heldModes named μ) (fun m => Good m.1) x side h a.1 none ((D.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h)) r ∧
        Renewing (T := C.dressedTypes) D secrets (Keyed.heldModes named μ) (fun m => Good m.1) x side (C.later L first blank (fun _ => True) (2 ^ 26)) h a.1 a.2 r) →
    Matched HP secrets Good x (sealAdder (A := C.node L first blank (2 ^ 26) budget) X N named μ more) h a r := fun S steady A _ _ full mem held =>
  ⟨_, (Keyed.serving_first pasting S A (troupe_writesFirst L first blank _ _ steady.1 x) full mem held.1).1,
    Keyed.renewing_first pasting S A (troupe_writesAfter L first blank _ _ steady.1 steady.2 x) full mem held.1 held.2⟩
end troupe

section staff
variable {files : ParsedVerifierDescription} [files.Faithful] {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {T : Tables files}
  {Fits : files.iop.Secrets → files.iop.BatchLayout → Texts → Prop} {staff : files.rooms.Staff} (of : OfStaff contents T Fits staff)

abbrev staffNode (staff : files.rooms.Staff) (blank : staff.tagged.best.Secrets) (budget) (b : files.rooms.Seal) :=
  (staff.tagged.best.named (files.rooms.namesTagged b)).node staff.links staff.someTagged blank (2 ^ 26) budget

abbrev roomsAdder (v : Under.Variant files) {A : FlashProve.Compiler.Star.Node ℕ} (named : A.T.Mode ≃ files.rooms.Places × KL.Tag) (b : files.rooms.Seal) (made) :=
  sealAdder (P := v.iop) (A := A) (files.rooms.sealingUnder b) (files.rooms.indexingUnder b) named files.placementEquiv (Under.roomsMore files.rooms v.b made)

include of

theorem staff_matched (admitted : ∀ secrets p texts, Fits secrets p texts → files.iop.Admitted p (requestsOf texts)) (v : Under.Variant files)
    (alone classes secrets blank budget h) {a} {r : staff.troupe.S.Both staff.troupe.H × Salts} (k : Drawn a r) :
    Matched (v.provers (T.provers contents alone classes)) secrets (Fits secrets) (src secrets)
      (roomsAdder v (A := staffNode staff blank budget (v.bytes h)) files.rooms.named (v.bytes h) (v.made h)) h a r :=
  Under.staff_matched v files.full_outputsAgree files.full_verdictsAgree of admitted alone classes secrets blank h a r k.1 k.2.1 (k.salts ▸ k.2.2.1) (k.mem _)

theorem staff_drawn (alone classes blank budget b h) : Coupled (fun a (r : staff.troupe.S.Both staff.troupe.H × Salts) => Drawn a r)
    (salted (T.provers contents alone classes).sampleTape 32 h) ((staffNode staff blank budget b).honest.sample.run (ruledHash h)) := by
  obtain rfl := of.plans
  exact drawn_of (Writer.salted_near (R := fun ρ r => ρ = tapesOf r) (tape' := uniform _)
    (.of_map_left tapesOf ((Plans.run_sampleTape T _ alone classes h).trans (congrArg _ (Plans.run_uniform _ _).symm)) fun _ _ => rfl) le_rfl 32)
end staff

variable (S : CoService) (T : Tables S.verifierDescription)

/-- A staff of the implementation for a site and its tables. -/
structure Staffed where
  staff : S.verifierDescription.rooms.Staff
  of : OfStaff S.proverDescription.contents T S.proverDescription.Fits staff
  first : staff.first = S.proverDescription.isPartial

theorem staffed (witnesses : T.AllWitnesses S.proverDescription.contents S.proverDescription.Fits) (some : Nonempty S.verifierDescription.iop.Weights) : Nonempty (Staffed S T) := by
  obtain ⟨staff, of, first, -⟩ := Witnesses.staff_exists S.verifierDescription.full_outputsAgree S.verifierDescription.full_verdictsAgree some S.proverDescription.accepted witnesses
    S.proverDescription.admitted (Long.fits_nil S.proverDescription) (fun _ => []) (S.verifierDescription.placementEquiv (S.alone default))
  exact ⟨staff, of, first⟩

abbrev proversOf (classes : ClientRequest → List ℕ) : HonestProvers S.verifierDescription.iop := T.provers S.proverDescription.contents S.alone classes

namespace Staffed
variable {S T} (s : Staffed S T) (classes : ClientRequest → List ℕ) (secrets : S.verifierDescription.iop.Secrets)

/-- What the site's node tells without tags. -/
abbrev told := (s.staff.troupe.best.node s.staff.links s.staff.somePlaces s.staff.blank (2 ^ 26) (srcBudget S.bound)).tells (src secrets)

theorem leak : ∃ relation reports, (fun b => PMF.pure (s.told secrets b)) = VerifiableInference.leakWithLinks (tellsOf relation reports) ∧
    ∀ p l, S.proverDescription.Fits secrets p ((proversOf S T classes).scored secrets.1 l) →
      (∀ text ∈ (proversOf S T classes).scored secrets.1 l, relation (S.verifierDescription.placementEquiv p) text.1 text.2 ↔ S.verifierDescription.iop.ValidOutput secrets.1 text.1 text.2) ∧
      reports (S.verifierDescription.placementEquiv p) (classed (proversOf S T classes) secrets.1 l) = (List.range (S.verifierDescription.iop.maxBatchSize p)).map
        (S.verifierDescription.iop.bitsAt p secrets.1 secrets.2 ((proversOf S T classes).scored secrets.1 l)) :=
  have admitted p l (a : S.proverDescription.Fits secrets p ((proversOf S T classes).scored secrets.1 l)) := admitted_of_scored (S.proverDescription.admitted _ _ _ a)
  ⟨_, s.staff.troupe.best.reports (src secrets), (FlashProve.Compiler.Star.Node.leak_eq ..).symm, fun p l a =>
    ⟨(staff_suits S.verifierDescription.full_outputsAgree s.staff admitted (fun _ _ => id) p l a).relation,
      verdicts_at S.verifierDescription.full_verdictsAgree (admitted p l a) (Verdicts.fillerFits_of_rooms s.staff.accepted)⟩⟩

variable (v : Under.Variant S.verifierDescription)

theorem suits (p l) (a : S.proverDescription.Fits secrets p ((proversOf S T classes).scored secrets.1 l)) : let m := S.verifierDescription.placementEquiv p
    Suits (v.provers (proversOf S T classes)) secrets (S.proverDescription.Fits secrets) (s.staff.troupe.best.relation (src secrets).1 m) (s.staff.troupe.best.room m.1).slots p l :=
  have k := staff_suits S.verifierDescription.full_outputsAgree s.staff (H := proversOf S T classes) (secrets := secrets) (Good := S.proverDescription.Fits secrets)
    (fun p l a => admitted_of_scored (S.proverDescription.admitted _ _ _ a)) (fun _ _ => id) p l a
  ⟨k.1, k.2, k.3, k.4, k.5⟩

theorem stands (blank b made) : Stands (v.provers (proversOf S T classes)) S.bound secrets (fun p l => S.proverDescription.Fits secrets p ((proversOf S T classes).scored secrets.1 l))
    (S.proverDescription.Fits secrets) (src secrets) (roomsAdder v (A := staffNode s.staff blank (srcBudget S.bound) b) S.verifierDescription.rooms.named b made) (s.told secrets) :=
  { same := rfl, slot := fun _ _ _ => rfl, masked := masked T _ S.alone classes secrets, widest := widest _
    suits _ _ _ p l a := s.suits classes secrets v p l a
    leak := s.leak classes secrets }

theorem matched (blank h) {a} {r : s.staff.troupe.S.Both s.staff.troupe.H × Salts} (k : Drawn a r) :
    Matched (v.provers (proversOf S T classes)) secrets (S.proverDescription.Fits secrets) (src secrets)
      (roomsAdder v (A := staffNode s.staff blank (srcBudget S.bound) (v.bytes h)) S.verifierDescription.rooms.named (v.bytes h) (v.made h)) h a r :=
  staff_matched s.of S.proverDescription.admitted v _ _ _ _ _ h k

theorem drawn (blank b h) : Coupled (fun a (r : s.staff.troupe.S.Both s.staff.troupe.H × Salts) => Drawn a r)
    (salted (proversOf S T classes).sampleTape 32 h) ((staffNode s.staff blank (srcBudget S.bound) b).honest.sample.run (ruledHash h)) :=
  staff_drawn s.of _ _ _ _ _ h

include s in
theorem serves (budget) {limits : Limits (Option S.verifierDescription.iop.BatchLayout)}
    (good : ∀ p l, limits.admits (some p) l → S.proverDescription.Fits secrets p ((proversOf S T classes).scored secrets.1 l)) :
    let H := v.provers (proversOf S T classes); HoldsInEveryRun (H.renewingService budget secrets) limits (H.ServesTurns budget secrets) :=
  have k := Under.staff_pass v S.verifierDescription.full_outputsAgree S.verifierDescription.full_verdictsAgree s.of S.proverDescription.admitted S.alone classes secrets
  Serves.renewing_holds (H := v.provers (proversOf S T classes)) (Serves.scored S.verifierDescription _) k.1 k.2 good

/-- The committed matrices are the rows that the staff loads. -/
theorem rows (g string) : (bif g then (s.staff.tables.load string (src secrets)).2.1 else (src secrets).1.1) = T.matrix secrets g string := by
  cases g
  exacts [rfl, (s.of.once secrets).rows string]

end Staffed
end Proofs.Sites
