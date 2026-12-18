-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedJudgeAny.lean: a served model and its judge under keys, where the prover picks all public files and seals of both. After KL/FinalJudgeAny. -/
import KL.FinalJudgeAny
import KL.FinalKeyedAny
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
namespace Keyed
/-- A judge whose schedule has the form that a key asks. -/
abbrev BringsJudge := {picked : PickedJudge // Guarded.Formed picked.kernel}
namespace Brought
def either : Stool ⊕ BringsJudge → Final.Proof.Chair := Sum.elim chair fun x => Final.Proof.chair (.inr x.1)
theorem either_seated : ∀ i, Seated (either i)
  | .inl i => seated i
  | .inr x => have k := Final.Proof.seated_ok (.inr x.1); have t := x.1.judge.listed.2.1; have f := x.2
    have g : grants x.1.judge.schedules := let ⟨_, h⟩ := Option.isSome_iff_exists.1 x.1.judge.accepted; (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).2
    ⟨k.1, k.2, ⟨k.1.1.passes, g, ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7, f.8⟩, fun _ _ m => by rw [show (either (.inr x)).1.files.schedules.lists = [] from x.1.read.2.2.2] at m; cases m⟩, (tied_few t :), (tied_label t :)⟩
end Brought
end Keyed
end
end KL.Final
