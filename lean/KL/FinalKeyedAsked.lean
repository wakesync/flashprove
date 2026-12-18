-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedAsked.lean: weights behind the tie to a spec, and one safeguard under one ID. -/
import KL.FinalSpecKeyed
import KL.FinalSetsMany
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Final.Proof
open scoped ENNReal Classical
/-- **Files that are tied to a spec fix no part of the weights, or weights exist**. So behind klq's yes there are weights. -/
theorem tiedFiles_haveWeights (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    (setup.Unfixed 0 ∨ Nonempty setup.Weights) ∧ ∀ {plans veil report}, Klp.checks setup.certificates setup.oneTimeNames setup.batchNames plans veil (some text) tokens pin texts = some report → report.yes → Nonempty setup.Weights := by
  have free : setup.Unfixed 0 ∨ Nonempty setup.Weights := by
    rcases m : setup.further with _ | ⟨X, a⟩; · exact .inl fun _ k => nomatch m.symm.trans k
    have s := read.stated; split at s; · cases s.symm.trans m
    obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (s.2.symm.trans m)
    exact .inl fun _ e => by cases m.symm.trans e; rfl
  have k := nothingIsEmpty setup
  exact ⟨free, fun runs yes => free.elim (fun free => let ⟨w, _⟩ := (k.2.2.2.2.2 _ (plansChecker_givesProvider setup read runs yes).1.1).2.1 0 k.2.2.1 free; ⟨w⟩) id⟩
/-- **Kept kits with one frame of the safeguard extract one safeguard** from one ID. A yes under an ID fixes the frame. -/
theorem Sets.oneSafeguard {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (kept : Sets.Kept sets) (kit other)
    (frame : ((sets kit).files 0).schedules.guard.frame = ((sets other).files 0).schedules.guard.frame) (id log) :
    ∀ one ∈ (sets kit).safeguardExtractor id log, ∀ two ∈ (sets other).safeguardExtractor id log, one.1 = two.1 := fun _ a _ b =>
  let ⟨_, _, apart⟩ := kept
  Proof.sameVector (apart ⟨kit, 0, List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))⟩ ⟨other, 0, List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))⟩
    (Bridge.tied_eq (Proof.tie ((sets kit).setup 0)) (Proof.tie ((sets other).setup 0)) true frame)) frame a b
end KL.Final
