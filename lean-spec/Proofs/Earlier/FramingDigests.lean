-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.PickedDescriptions
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Labellings that pass the validity check of digests.** A labelling (`DomainSeparators`) that depends on the hash function _passes_ for a verifier description if each length variant is that of some picked verifier description (`PickedVerifierDescription`) that may depend on the value of the labelling, and that has the following property. With every hash function, its strings are those that the labelling gives this length variant, and it passes the validity check of digests (`PickedVerifierDescription.validateDigests`). -/
def LabellingPasses (verifierDescription : ParsedVerifierDescription)
    (x : Hash → DomainSeparators) : Prop :=
  ∀ i : Fin (verifierDescription.last + 1),
    ∃ F : DomainSeparators → PickedVerifierDescription,
    (∀ y, (F y).verifierDescription.variant 0 =
      verifierDescription.variant i) ∧ ∀ h,
      (F (x h)).labelling = { x h with
        batchLabel _ := (x h).batchLabel i
        indexLabel _ := (x h).indexLabel i
        specDigest _ := (x h).specDigest i } ∧
      (F (x h)).validateDigests.evaluate h = true

/-! **Length variants that are read alike.** The length variants of a verifier description are _read alike_ from raw verifier descriptions if each is read from its own (`RawVerifierDescription.ReadAs`), and the items below show no collision: if an item has the same hashes under BLAKE2b (`concreteHash`) in a length variant as in length variant $0$, it is the same in both.
For each secret, the items are the list of named byte strings for its one-time proofs, and the string in which the implementation summarizes these proofs and the label of their index (`hashedBytesFixScripts`).
The other two items are the titles of the parts of the printed class definition (`partTitle`). -/
def ParsedVerifierDescription.VariantsReadAlike
    (verifierDescription : ParsedVerifierDescription)
    (raw : Fin (verifierDescription.last + 1) →
      RawVerifierDescription) : Prop :=
  open KL.Main KL.Bridge in
    ∀ i,
    (raw i).ReadAs (verifierDescription.variant i) ∧
    let Same {α β : Type} (f : α → β)
        (item : Fin (verifierDescription.last + 1) → α) : Prop :=
      f (item i) = f (item 0) → item i = item 0
    let T j := (verifierDescription.contents j).schedules
    (∀ secret < 2,
      Same (List.map (concreteHash ·.toList)) (fun j =>
        ((rolesOf secret).map (raw j).texts).reduceOption) ∧
      Same writtenHash fun j => firstBytes (raw j).texts secret
        (T j).kinds (programsOf (T j) secret) (tapesAt (T j) secret)
        (keyedAt (T j) secret)) ∧
    ∀ ofSafeguard,
      Same (Option.map fun s : String => fingerprint s.toUTF8.toList)
        fun j => (raw j).statement.map
          (partTitle (verifierDescription.contents j) ofSafeguard)

end Statements
