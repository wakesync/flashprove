-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.Either
import Proofs.Goals.ExtraUnchecked
import Proofs.Pair.Core

/-! Providers and co-committed services hide without the check of labels. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
open scoped ENNReal Proofs.Conditions
namespace Proofs.Core.Hand
open Statements Proofs.Front Proofs.Steps Proofs.Core.At Proofs.Core.Shared Proofs.Blind.Kernel Proofs.Extra

theorem _root_.Proved.proversHideUnderAnySeparators [KL.Final.Intake] : delta% Statements.Goal.proversHideUnderAnySeparators := by
  refine ⟨fun pp => (Hand.indexers_few false pp).bound, ?_⟩
  obtain ⟨S, z⟩ := Pair.hides_of (R := tensorRelation) (fun pp : Pair.Proving => pp) (s := (·.onTensors)) (fun _ => ⟨id, id, id⟩) (fun pp => pure (some pp.separators)) (fun _ => trivial) (fun _ => id) fun _ _ _ _ v => ⟨v, rfl⟩
  exact ⟨S, fun ι pp provider specified => z ι pp provider _ (fun _ => le_rfl) specified⟩

end Proofs.Core.Hand
