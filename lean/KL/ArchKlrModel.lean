-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchKlrModel.lean: what a yes of klr model says. It reads lines that klr room printed, on the caller's word. -/
import KL.ArchRoomsMet
noncomputable section
namespace KL.Arch
open KL.Klv KL.Main KL.Hash KL.Final KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
open KL.Bridge hiding Setup
open Keyed.OneSetup (Pinned)
/-- **After a yes of klr model the setups of these lines have the same commit files for the model**, short of a collision among the digested texts: code, sizes, frame, first bytes, programs with their data, kinds of matrices and format.
So they have one commit key, opening, check and extractor for it (KL/ArchRoomsRuns). -/
theorem klrModel_givesOneCommitKey {J : Type} {setup : J → Setup} {pinned : J → Pinned} (read : ∀ j, let own := pinned j; (setup j).Read own.pin own.texts (some own.statement) own.tokens)
    (noCollision : Set.InjOn hexDigest {x | ∃ j, x ∈ Tie.digested (pinned j).texts (setup j).schedules (setup j).layout}) {plans first line : J → _} (lined : ∀ j, (setup j).Lined (plans j) (first j) (line j))
    {lines : List Klp.Rooms.Line} (among : ∀ j, line j ∈ lines) (yes : oneModel lines) (i j : J) : commitFiles (setup i) none = commitFiles (setup j) none := by
  have same := of_decide_eq_true yes _ (among j) _ (among i)
  have u := (Proof.line (lined i)).1; have v := (Proof.line (lined j)).1
  have copy := u.1.symm.trans (same.1.trans v.1); have frame := u.2.symm.trans ((congrArg (·.1.2.2.2) same.2).trans v.2)
  have half := Proof.oneHalf (read i) (read j) noCollision (fun _ u => ⟨i, u⟩) (fun _ u => ⟨j, u⟩) false (congrArg (·.1) copy) frame
  have one := Proof.oneReading (a := setup i) (b := setup j) noCollision (fun _ u => ⟨i, u⟩) (fun _ u => ⟨j, u⟩) frame
  exact Proof.key_ext false half nofun ⟨fun _ => funext fun w => propext ⟨Proof.format one (.inr (congrArg (·.2) copy)) w, Proof.format one.symm (.inr (congrArg (·.2) copy).symm) w⟩, nofun⟩
end KL.Arch
