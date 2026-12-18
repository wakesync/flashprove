-- Copyright 2026 Anthropic PBC. Cf. VCV-io and Mathlib (Copyright (c) 2018 Mario Carneiro; Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Batches
import Statements.Code.Sites
import Statements.Shared
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **Co-committed batch provers.** One or more _co-committed batch provers_ have parameters (`BatchProverParameters`) whose verifier and prover descriptions, with the chosen numbers of link proofs, pass the shared-commitment check (`ValidityChecker`). They have the same commit-key label for the weights (`Encoding`). -/
structure SharedParameters (K) (T : Translator K) where
  last : ℕ
  member : Fin (last + 1) → BatchProverParameters K T
  passes : K.checkShared (List.ofFn fun i => ((member i).description,
    (member i).proverDescription, (member i).chosen.links))
  oneLabel : ∀ i, (member i).iop.weights.label = (member 0).iop.weights.label

/-! **The indexer of co-committed batch provers.** This indexer runs the indexers of their IOPs in turn (`HolographicProtocol.generateKeys`). -/
def SharedParameters.index (z : SharedParameters K T) :
    DeterministicAlgorithm (Option (∀ i, (z.member i).iop.Keys)) :=
  allIndexers fun i => (z.member i).iop.generateKeys

/-! **The joint provers of co-committed batch provers.** These are the joint provers that the verifier and prover descriptions specify for a set of joint secrets (`Translator`), under the domain separators (`HonestProvers.under`). -/
def SharedParameters.provers (z : SharedParameters K T)
    (secrets : Set (∀ i, (z.member i).iop.Secrets)) :
    Set (JointProvers fun i => (z.member i).iop) :=
  {J | ∃ J₀ ∈ T.jointProvers (fun i => ((z.member i).description,
      (z.member i).proverDescription)) secrets,
    J = { J₀ with provers i := (J₀.provers i).under (z.member i).separators }}

/-! **The joint batch prover on a shared commitment.** This is the joint batch prover (`jointBatchProver`) of the keyed IOPs of co-committed batch provers, each with the valid requests of its model class on tensors (`SpecOnTensors.IsValid`) and its chosen proof bound. -/
abbrev SharedParameters.batchProver (z : SharedParameters K T) :=
  jointBatchProver (z.member · |>.translated) 
    (z.member · |>.onTensors.IsValid) (z.member · |>.chosen)

end Statements
