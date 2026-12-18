-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Catalog.Bridge
import Proofs.Existence.Tables
import Proofs.Goals.SiteChecks
import Proofs.Sites.Room

open scoped Proofs.Conditions

/-! Sites of catalogs with one frame have secrets, and quiet ones. -/

noncomputable section
open scoped Classical
namespace Proofs.SiteChecks
open Statements Proofs.Sites KL.Bridge KL.Ends

def Hush (files : ParsedVerifierDescription) (a : List ℕ → Scalar) : Prop :=
  (files.contents 0).layout.lineup.hushed (tensorsOf ((files.contents 0).layout.laid.headD []) a)

theorem carry {K : Catalog} (one : K.HasOneLabel) {f f' : ParsedVerifierDescription} [f.Faithful] [f'.Faithful] (m : f ∈ Set.range K.member) (m' : f' ∈ Set.range K.member) (w : f.iop.Weights) :
    (∃ w' : f'.iop.Weights, arrayOf w'.1 = arrayOf w.1) ∧ (Hush f (arrayOf w.1) → (∃ a, Hush f' a) → Hush f' (arrayOf w.1)) := by
  obtain ⟨j, rfl⟩ := m; obtain ⟨i, rfl⟩ := m'
  obtain ⟨v, e⟩ := one.toSource.format j i ((K.member j).weightsEquiv w)
  refine ⟨?_, fun q ⟨_, q'⟩ => ?_⟩
  · obtain ⟨v, rfl⟩ := (K.member i).weightsEquiv.surjective v; exact ⟨v, e⟩
  have far {U W} (q : Lineup.hushed U W) : U.afar = true := by obtain ⟨_, _, _, _, _, rfl, -⟩ := (Sites.hushed_iff ..).1 q; rfl
  have same := (far q').trans (far q).symm
  replace q := (hushed_set (K.member j) 0 ((K.member j).weightsEquiv w)).2 q
  refine (congrArg (Hush _) e).mp ((hushed_set (K.member i) 0 v).1 ?_)
  obtain ⟨⟨-, -, -, -, o, b⟩, u⟩ := Layout.bytes_apart (one.reading i j)
  simp only [Bool.false_eq_true, if_false] at o b u
  unfold Lineup.hushed at q ⊢
  erw [drawing_core u same, Layout.at, tensors_only o, Layout.branch, b trivial, e]
  exact q

theorem some_secrets (S : CoService) (some : Nonempty S.verifierDescription.iop.Weights) :
    ∃ x : S.verifierDescription.iop.Secrets, ∀ set, S.proverDescription.isPartial set → Hush S.verifierDescription (arrayOf x.1.1) :=
  (Existence.partial_exist S.verifierDescription.full_outputsAgree S.verifierDescription.full_verdictsAgree (.inr some) S.proverDescription.accepted).1.imp
    fun x q set part => (hushed_set S.verifierDescription set (S.verifierDescription.weightsEquiv x.1)).1 (q set part)

theorem same_matrix {S S' : CoService} (e : S = S') {T : Tables S.verifierDescription} {T' : Tables S'.verifierDescription} (same : T ≍ T') {w : S.verifierDescription.iop.Weights} {w' : S'.verifierDescription.iop.Weights}
    (G : ∀ S : CoService, Nonempty S.verifierDescription.iop.Safeguard → S.verifierDescription.iop.Safeguard)
    (equal : arrayOf w.1 = arrayOf w'.1) (g : Nonempty S.verifierDescription.iop.Safeguard) (g' : Nonempty S'.verifierDescription.iop.Safeguard) :
    T.matrix (w, G S g) = T'.matrix (w', G S' g') := by
  subst e; cases same
  cases S.verifierDescription.weightsEquiv.injective (a₁ := w) (a₂ := w') (Subtype.ext equal); rfl

end Proofs.SiteChecks
open Statements Proofs.Sites Proofs.SiteChecks

theorem Proved.coServiceSecretsExist : delta% Statements.Goal.coServiceSecretsExist := by
  intro J some witnesses one equal
  let Fine k (a : List ℕ → Scalar) := ∀ i, J.commitmentOf i false = k → ∃ w : (J.iop i).Weights, arrayOf w.1 = a
  have spread i j (e : J.commitmentOf j false = J.commitmentOf i false) :=
    carry (one i).choose_spec.1 ((one i).choose_spec.2 i rfl) ((one i).choose_spec.2 j e)
  have guards i : Nonempty (J.iop i).Safeguard := ⟨(some_secrets _ (some i)).choose.2⟩
  have build (G : ∀ S : CoService, Nonempty S.verifierDescription.iop.Safeguard → S.verifierDescription.iop.Safeguard) (a : Fin J.commitments → _) (fine : ∀ k, Fine k (a k)) :
      ∃ x : J.Secrets, (∀ i, arrayOf (x.own i).1.1 = a (J.commitmentOf i false)) ∧ ∀ i, (x.own i).2 = G _ (guards i) := by
    choose w e using fun i => fine _ i rfl
    have same {i j} (k : J.commitmentOf i false = J.commitmentOf j false) : arrayOf (w i).1 = arrayOf (w j).1 := by rw [e, e, k]
    refine ⟨⟨fun i => (w i, G _ (guards i)), fun _ _ => [], fun c i j g k => ?_, fun c i => witnesses c i _⟩, e, fun _ => rfl⟩
    cases g
    · exact funext fun _ => same k
    · exact congrFun (same_matrix (equal i j k).2.1 ((equal i j k).2.2 c) G (same (equal i j k).1) _ _) true
  have each k : ∃ a, Fine k a ∧ ∀ i, J.commitmentOf i false = k → ∀ set, (J.member i).proverDescription.isPartial set → Hush (J.member i).verifierDescription a := by
    by_cases part : ∃ i, J.commitmentOf i false = k ∧ ∃ set, (J.member i).proverDescription.isPartial set
    · obtain ⟨i, rfl, set, part⟩ := part
      obtain ⟨x, q⟩ := some_secrets _ (some i)
      exact ⟨_, fun j e => (spread i j e x.1).1, fun j e set' part' => (spread i j e x.1).2 (q set part) ⟨_, (some_secrets _ (some j)).choose_spec set' part'⟩⟩
    refine Exists.imp (fun _ fine => ⟨fine, fun i e set p => absurd ⟨i, e, set, p⟩ part⟩) (?_ : ∃ a, Fine k a)
    by_cases named : ∃ i, J.commitmentOf i false = k
    · obtain ⟨i, rfl⟩ := named
      exact ⟨_, fun j e => (spread i j e (some i).some).1⟩
    exact ⟨0, fun i e => absurd ⟨i, e⟩ named⟩
  choose a fine hush using each
  refine ⟨fun i ⟨w, g⟩ => ?_, (build (fun _ k => k.some) a fine).imp fun x ⟨e, _⟩ => (quiet_each x).2 fun i set part _ _ _ _ _ named => ?_⟩
  · refine (build (fun S k => if h : J.member i = S then h ▸ g else k.some) (Function.update a (J.commitmentOf i false) (arrayOf w.1)) fun k => ?_).imp fun x ⟨e, e'⟩ =>
      Prod.ext ((J.member i).verifierDescription.weightsEquiv.injective (Subtype.ext ((e i).trans (Function.update_self ..)))) ((e' i).trans (dif_pos rfl))
    by_cases e : k = J.commitmentOf i false
    · rw [e, Function.update_self]; exact fun j e => (spread i j e w).1
    · rw [Function.update_of_ne e]; exact fine k
  obtain ⟨_, _, _, _, _, named', k⟩ := (hushed_iff ..).1 (hush _ i rfl set part)
  cases named.symm.trans named'
  rw [e]; exact k
