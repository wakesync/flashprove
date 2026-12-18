-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Written by a script: the types of the theorems of Theorems/Surface/CommitKeys.lean. -/
import Statements.Surface.Code.Boxes

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

def New.sharedCommitmentsHaveOneCommitKey : Prop :=
  ∀ (files : AuxiliaryFiles)
    (name name' : ProtocolName) (hash : Hash),
    let P := (publishedProtocols files name).iop
    let P' := (publishedProtocols files name').iop
    let Agree {role Secret Secret'} (S : Encoding role Secret)
        (S' : Encoding role Secret') : Prop :=
      let (A, A') := (P.commitmentScheme S id, P'.commitmentScheme S' id)
      ∀ key first cm proof,
        (A.verify key cm proof).evaluate hash =
          (A'.verify key cm proof).evaluate hash ∧
        (A.links key first cm proof).evaluate hash =
          (A'.links key first cm proof).evaluate hash
    let (keys, keys') :=
      (P.generateKeys.evaluate hash, P'.generateKeys.evaluate hash)
    (name.Shares name' .weights →
      keys.modelKey = keys'.modelKey ∧
      Agree P.weights P'.weights) ∧
    (name.Shares name' .safeguard →
      keys.constraintsKey = keys'.constraintsKey ∧
      Agree P.safeguard P'.safeguard)

def New.commitmentFixesCommitKeyLabel : Prop :=
  ∀ {role role' Secret Secret'}
    (S : Encoding role Secret) (S' : Encoding role' Secret') (hash : Hash)
    (C : Commitment) (head head' : Bytes)
    (passes : ∃ linking string key π,
      (S.checkProof linking string key (C, head) π).Passes hash)
    (passes' : ∃ linking string key π,
      (S'.checkProof linking string key (C, head') π).Passes hash),
    let x := tagged 7 (S.label ++ (head.drop 2).take 32)
    let x' := tagged 7 (S'.label ++ (head'.drop 2).take 32)
    S.label = S'.label ∨
      x ≠ x' ∧ (digestOf x).evaluate hash = (digestOf x').evaluate hash

end Statements.Surface
