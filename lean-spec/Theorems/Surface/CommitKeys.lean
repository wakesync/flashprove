-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.Boxes
import Proofs.Bridge.CommitKeys

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Protocols on one commitment have one commit key and one verifier of commit and link proofs.** Take auxiliary files (`AuxiliaryFiles`), two published protocols ("The published protocols" of STATEMENTS.html) with names $\nu, \nu'$ (`ProtocolName`), and a hash function $H$. Two encodings (`Encoding`) _agree_ if the commit verifiers, and the link verifiers, of their commitment schemes in the two IOPs (`HolographicIOP.commitmentScheme`) decide alike under $H$ on all inputs. Keys are those of the indexers under $H$ (`HolographicIOP.generateKeys`).

If $\nu, \nu'$ share the weights, their commit keys for the model are equal, and their encodings of weights agree.
If they share the safeguard, their commit keys for the constraints are equal, and their encodings of safeguards agree. -/
theorem sharedCommitmentsHaveOneCommitKey (files : AuxiliaryFiles)
    (name name' : ProtocolName) (hash : Hash) :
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
      Agree P.safeguard P'.safeguard) := by
  with_reducible_and_instances
    exact @Bridge.sharedCommitmentsHaveOneCommitKey files name name' hash

/-! **A commitment fixes its commit-key label.** Let $H$ be a hash function (`Hash`) and $C$ a commitment (`Commitment`). For $b \in \{0, 1\}$, let $S_b$ be an encoding in any role (`Encoding`) with commit-key label $\mathsf{lab}_b$, and $\mathsf{hd}_b$ a byte string. Let the check of a commit proof or a link proof in $S_b$ (`Encoding.checkProof`) pass at $H$ (`Check.Passes`) for $(C, \mathsf{hd}_b)$ and some random string, key and proof. Let $\mathsf{hd}_b[2{:}34]$ be the part of $\mathsf{hd}_b$ at $[2, 34)$ (`Bytes`), and $x_b$ the $7$-tagged form (`tagged`) of $\mathsf{lab}_b \,\|\, \mathsf{hd}_b[2{:}34]$. Then
$$\mathsf{lab}_0 = \mathsf{lab}_1 \ \vee\ \bigl(x_0 \ne x_1 \wedge H(x_0) = H(x_1)\bigr).$$ -/
theorem commitmentFixesCommitKeyLabel {role role' Secret Secret'}
    (S : Encoding role Secret) (S' : Encoding role' Secret') (hash : Hash)
    (C : Commitment) (head head' : Bytes)
    (passes : ∃ linking string key π,
      (S.checkProof linking string key (C, head) π).Passes hash)
    (passes' : ∃ linking string key π,
      (S'.checkProof linking string key (C, head') π).Passes hash) :
    let x := tagged 7 (S.label ++ (head.drop 2).take 32)
    let x' := tagged 7 (S'.label ++ (head'.drop 2).take 32)
    S.label = S'.label ∨
      x ≠ x' ∧ (digestOf x).evaluate hash = (digestOf x').evaluate hash := by
  with_reducible_and_instances
    exact @Bridge.commitmentFixesCommitKeyLabel role role' Secret Secret' S S' hash C head head' passes passes'

end Statements.Surface
