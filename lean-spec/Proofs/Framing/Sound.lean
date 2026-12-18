-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Passes
import Proofs.Picked.Sound

open scoped Proofs.Conditions

set_option maxRecDepth 20000
noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical
namespace Proofs.Framing
open Statements

theorem proof_congr {P P' : HolographicProtocol} {p p'} (a : P.index p = P'.index p') (b : P.weights.index = P'.weights.index) (c : P.safeguard.index = P'.safeguard.index) {M} (m : M) (key f) :
    P.outerProof m (p, key, f) = P'.outerProof m (p', key, f) := by
  simp only [HolographicProtocol.outerProof, HolographicProtocol.packed, a, b, c]

section
variable (files : ParsedVerifierDescription) (j : Fin (files.last + 1)) (F : PickedVerifierDescription) (e : F.verifierDescription.rooms.setup 0 = files.rooms.setup j) (x : DomainSeparators)

def framedAt (p : (files.parameters j).BatchLayout) : (framedSet files j F e).iop.BatchLayout := ⟨0, p⟩

theorem framedSet_checks (same : F.labelling = framingAt x j) (p h C C' prompt output proof evidence) :
    ((files.iopWith x).verify C prompt output (⟨j, p⟩, proof)).evaluate h =
      ((framedSet files j F e).iop.verify C prompt output (framedAt files j F e p, proof)).evaluate h ∧
    ((files.iopWith x).readOpenings (C, C') (⟨j, p⟩, proof) evidence false).evaluate h =
      ((framedSet files j F e).iop.readOpenings (C, C') (framedAt files j F e p, proof) evidence false).evaluate h := by
  let F' := framedSet files j F e
  obtain ⟨_, _, _, _, D, I, _, _⟩ := x
  obtain ⟨rfl, rfl, rfl, rfl, d, i, -, rfl⟩ := DomainSeparators.mk.inj same
  have a := Picked.outers_at files ⟨j, p⟩ (read := F'.read) (a := F.label) (b := F.label') (c := F.proofLabel) (d := F.proofLabel') (f := F.specDigest) (new := F.commitIndexLabels)
    (D := (D ·.1)) (I := I) (congrFun d 0).symm (congrFun i 0).symm
  have b := Picked.outers_at F'.verifierDescription ⟨0, p⟩ (read := F'.read) (a := F.label) (b := F.label') (c := F.proofLabel) (d := F.proofLabel') (f := F.specDigest) (new := F.commitIndexLabels)
    (D := fun _ => F.description) (I := fun _ => F.indexLabel) rfl rfl
  have u := Picked.indices_at files ⟨j, p⟩ (Picked.picked F') rfl (D := (D ·.1)) (I := I) (congrFun i 0).symm
  have v := Picked.indices_at F'.verifierDescription ⟨0, p⟩ (Picked.picked F') rfl (D := fun _ => F.description) (I := fun _ => F.indexLabel) rfl
  have same (key f) := proof_congr (u.1.trans v.1.symm) (u.2.1.trans v.2.1.symm) (u.2.2.trans v.2.2.symm) (Picked.placesIn (Picked.picked F') (files.placeEquiv j p)) key f
  have a₁ := a.verify_eq h C prompt output proof.1 proof.2
  have a₂ := a.evidence_eq h (C, C') proof.1 proof.2 evidence [] false
  erw [same] at a₁ a₂
  exact ⟨byKernel% (a₁.trans (b.verify_eq h C prompt output proof.1 proof.2).symm), byKernel% (a₂.trans (b.evidence_eq h (C, C') proof.1 proof.2 evidence [] false).symm)⟩
end

/-- The weights of the catalog that some picked files give. -/
def sealedWeights (K : Catalog) (C : Commitment) (Q : Trace) : Option K.Weights :=
  if found : ∃ v : K.Weights, ∃ x, arrayOf (v.1 0).1 ∈ Picked.rows x C Q then some found.choose else none

theorem sealedWeights_eq {K : Catalog} {C Q x i} {v : K.Weights} (m : arrayOf (v.1 i).1 ∈ Picked.rows x C Q) : sealedWeights K C Q = some v := by
  have found : ∃ v : K.Weights, ∃ x, arrayOf (v.1 0).1 ∈ Picked.rows x C Q := ⟨v, x, v.2 i ▸ m⟩
  obtain ⟨y, n⟩ := found.choose_spec
  exact (dif_pos found).trans (congrArg some (Catalog.weights_ext ((Picked.rows_agree n m).2.2.trans (v.2 i))))

theorem source_good {K : Catalog} (one : K.HasOneLabel) {i} {p : (K.iop i).BatchLayout} {F : KL.Final.Picked} (e : F.setup = (K.member i).rooms.setup p.1)
    {C Q w} (found : w ∈ F.weights C Q) {x y} (valid : F.files.ValidOutput w x y) :
    ∃ v : K.Weights, sealedWeights K C Q = some v ∧ (K.iop i).ValidOutput (v.1 i) x y ∧
      ∀ C', ∀ g ∈ F.safeguard C' Q, ∃ g' ∈ guardOf (K.member i) C' Q, ∀ n, F.files.IsVerdict w g x y n → n = (K.iop i).bits p (v.1 i) g' x y := by
  obtain ⟨u, -, same, all⟩ := KL.Final.Sets.Proof.picks one.toSource (kit := i) e found
  let v := K.weightsOf u
  replace same : w.1 = arrayOf (v.1 i).1 := same.trans ((K.member i).arrayOf_weightsOf _).symm
  have got := sealedWeights_eq (same ▸ Picked.mem_rows.2 found :)
  have takes : ((K.member i).rooms.setup p.1).WellFormed x y := e ▸ (show F.setup.WellFormed x y from byKernel% valid.1)
  refine ⟨v, got, Catalog.validOutput_of_source ⟨p.1, takes⟩ ((all _ _ valid).2 i · rfl), fun C' g found => ?_⟩
  obtain ⟨g', got, same'⟩ := guardOf_eq e found
  refine ⟨g', got, fun n right => ?_⟩
  have key (S : KL.Final.Setup) (e : S = (K.member i).rooms.setup p.1) (a : S.Weights) (b : S.Safeguard) (same : a.1 = arrayOf (v.1 i).1)
      (same' : b.1 = arrayOf g'.1) : S.IsVerdict a b x y n → n = (K.iop i).bits p (v.1 i) g' x y := by
    subst e
    exact ((K.member i).full_verdictsAgree.isVerdict p (v.1 i) g' a b same same' x y
      (takes.2.2.more (KL.Final.Proof.facts ((K.member i).rooms.setup p.1)).2.2.2.1.2.1) _).1
  obtain ⟨w, rfl⟩ := (Picked.weightsIn F).surjective w
  obtain ⟨g, rfl⟩ := (Picked.safeguardIn F).surjective g
  rw [Picked.verdict_in] at right
  exact key F.setup e w g same same' right

theorem picked_good {K : Catalog} (one : K.HasOneLabel) {i} (p : (K.iop i).BatchLayout) (F : PickedVerifierDescription) (e : F.verifierDescription.rooms.setup 0 = (K.member i).rooms.setup p.1)
    (q C Q) : ∀ w ∈ Picked.strict.weights F C Q, ∀ x y, F.iop.ValidOutput w x y →
    ∃ w' ∈ (sealedWeights K C Q).map (·.1 i), (K.iop i).ValidOutput w' x y ∧
      ∀ C', ∀ g ∈ Picked.extractors.safeguard F C' Q, ∃ g' ∈ guardOf (K.member i) C' Q, F.iop.bits q w g x y = (K.iop i).bits p w' g' x y := by
  intro w found x y valid
  replace found := (Picked.mem_strict F).1 found
  obtain ⟨w, found, rfl⟩ := found
  have own := (Picked.arrayOf_weightsOf F w).symm
  obtain ⟨v, got, valid', rest⟩ := source_good one (p := p) (F := Picked.picked F) e found ((Picked.validOutput_iff F own x y).1 valid)
  refine ⟨v.1 i, Option.map_eq_some_iff.2 ⟨v, got, rfl⟩, valid', fun C' g found => ?_⟩
  replace found := (Picked.mem_safeguard F).1 found
  obtain ⟨g', got, right⟩ := rest C' _ found
  exact ⟨g', got, right _ ((Picked.isVerdict_iff F q own g valid.1 _).2 rfl)⟩

theorem commit_congr {f f' : CommitmentFormat} (e : f = f') (frame proofFrame g) {s s'} (e' : s = s') (w : f'.Secret) (r) :
    ∃ w' : f.Secret, arrayOf w'.1 = arrayOf w.1 ∧
      Iop.commitOf { f with label := frame, proofLabel := proofFrame } g s w' r = Iop.commitOf { f' with label := frame, proofLabel := proofFrame } g s' w r := by
  subst e e'; exact ⟨w, rfl, rfl⟩

section
variable {K : Catalog} {i} (j) (F : PickedVerifierDescription) (e : F.verifierDescription.rooms.setup 0 = (K.member i).rooms.setup j) (x : DomainSeparators)

theorem framedSet_commit (one : K.HasOneLabel) (w r) : let F' := framedSet (K.member i) j F e
    ∃ w' r', (F.label = x.label → F'.iop.commit w' r' = ((K.member i).iopWith x).commit w r) ∧ ∀ C Q, Picked.extractors.weights F' C Q = some w' →
      (sealedWeights K C Q).map (·.1 i) = some w := by
  intro F'
  obtain ⟨w', same, k⟩ := commit_congr ((K.member i).weights_shared j) F.label F.proofLabel false ((K.member i).randomString_shared j) w r
  refine ⟨w', r, fun own => ?_, fun C Q found => ?_⟩
  · obtain ⟨⟩ := x; cases own; exact byKernel% k
  replace found := (Picked.mem_weights F').1 found
  obtain ⟨v, rfl⟩ := one.extends i w
  rw [sealedWeights_eq ((congrArg (· ∈ Picked.rows (Picked.picked F') C Q) same).mp found)]; rfl

theorem framedSet_commitSafeguard (g r) : let F' := framedSet (K.member i) j F e
    ∃ g' r', (F.label' = x.label' → F'.iop.commitSafeguard g' r' = ((K.member i).iopWith x).commitSafeguard g r) ∧ ∀ C Q, Picked.extractors.safeguard F' C Q = some g' →
      guardOf (K.member i) C Q = some g := by
  intro F'
  obtain ⟨g', same, k⟩ := commit_congr ((K.member i).safeguard_shared j) F.label' F.proofLabel' true ((K.member i).randomString_shared j) g r
  refine ⟨g', r, fun own => ?_, fun C Q found => ?_⟩
  · obtain ⟨⟩ := x; cases own; exact byKernel% k
  replace found := (Picked.mem_safeguard F').1 found
  obtain ⟨v, got, eq⟩ := guardOf_eq (files := K.member i) (j := j) (x := Picked.picked F') rfl found
  exact got.trans (congrArg some (Subtype.ext (Setup.arrayOf_injective (eq.symm.trans same))))
end

end Proofs.Framing
