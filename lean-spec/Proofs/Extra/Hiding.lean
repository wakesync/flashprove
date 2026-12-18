-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Alike
import Proofs.Core.Spec
import Proofs.Core.Without
import Proofs.Goals.ExtraHiding

/-! Provers look alike, and the hidden model has several architectures. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
open Statements Proofs.Front Proofs.Core

open Proofs.Core.At Proofs.Core.Alike in
theorem Proofs.Extra.lookAlike {P : Type} {Keys K X Pf : P → Type} {index} {Z Z' : ∀ pp, StatefulProver (Keys pp) (K pp) (X pp) (Pf pp)} {S N ζ}
    (hides : StatefulProver.ZeroKnowledge index Z S N ζ) (hides' : StatefulProver.ZeroKnowledge index Z' S N ζ) : StatefulProver.Indistinguishable index Z Z' N (2 * ζ · ·) := by
  intro n₀ n₁ n₂ k _ picker real
  refine le_of_eq_of_le ?_ (Proved.hidingProversLookAlike index Z Z' S N ζ hides hides' n₀ n₁ n₂ k picker)
  refine congrArg₂ statisticalDistance (congrArg Prob ?_) (congrArg Prob ?_) <;> exact bind_congr fun | (none, _) => rfl | (some ⟨_, _, _⟩, _) => rfl

theorem Proved.proversAreIndistinguishable [KL.Final.Intake] : delta% Statements.Goal.proversAreIndistinguishable := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => Proofs.Extra.lookAlike, fun ι pp Z Z' both => ?_⟩
  obtain ⟨S, zk⟩ := Proved.batchProversHideOthers
  have a := zk ι pp Z fun i => (both i).1
  have b := zk ι pp Z' fun i => (both i).2
  exact ⟨fun t => Proofs.Extra.lookAlike (a.1 t) (b.1 t), fun t => Proofs.Extra.lookAlike (a.2 t) (b.2 t)⟩

